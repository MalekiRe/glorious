#!/usr/bin/env python3
"""Structure-aware 4-backend differential fuzzer & adversarial crash fuzzer for Glorious.

Modes:
  diff_fuzz.py diff     [--n 150] [--seed 1] [--workers 8] [--findings-dir /tmp/fuzz-findings]
  diff_fuzz.py crash    [--n 150] [--seed 1] [--workers 8] [--findings-dir /tmp/fuzz-findings]
  diff_fuzz.py campaign [--diff-n 150] [--crash-n 150] [--seed 1] [--workers 8] [--findings-dir /tmp/fuzz-findings]

Backends compared for every valid generated program (exact exit code + stdout):
  1. LLVM native      (`glorious2 native`)
  2. x86-64 direct    (`GLORIOUS_BACKEND=x86 glorious2 native`)
  3. C99              (`glorious2 c` + `clang -O1 -std=c99`)
  4. WebAssembly WASI (`glorious2 wasm` + `node` WASI preview1)

Adversarial crash mode fuzzes `glorious2 check` (with strict 5s timeout) using
syntax/type/borrow/linearity/effect/comptime perturbations and token mutations
derived from real test cases and generated programs.

Every finding is persisted with seed & diagnostics to `--findings-dir` and
automatically delta-reduced via `reduce.py`.
"""

import argparse
import dataclasses
import os
import random
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import reduce as reducer  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BACKENDS = ("llvm", "x86", "c", "wasm")

WASI_RUNNER_JS = """\
import fs from "node:fs";
import { WASI } from "node:wasi";
const wasmPath = process.argv[2];
const wasi = new WASI({
  version: "preview1",
  args: [wasmPath, ...process.argv.slice(3)],
  env: process.env,
  returnOnExit: true,
});
const mod = await WebAssembly.compile(fs.readFileSync(wasmPath));
const inst = await WebAssembly.instantiate(mod, wasi.getImportObject());
const code = wasi.start(inst);
if (code) process.exit(code);
"""

TOKEN_RE = re.compile(r"\s+|[A-Za-z_][A-Za-z_0-9]*|\d+|\"(?:[^\"\\]|\\.)*\"|.")


def _no_core_preexec():
    try:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    except Exception:
        pass


def _run_cmd(cmd, cwd, env, timeout):
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout,
            env=env,
            preexec_fn=_no_core_preexec,
        )
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        err = e.stderr.decode("utf-8", "replace") if isinstance(e.stderr, bytes) else (e.stderr or "")
        return "timeout", out, err


def _norm(text):
    return "\n".join(line.rstrip() for line in text.replace("\r\n", "\n").splitlines())


@dataclasses.dataclass
class BackendResult:
    backend: str
    stage: str  # "ok", "compile_fail", "compile_timeout", "run_timeout", "run_crash"
    exit_code: object  # int or "timeout" or None
    stdout: str
    stderr: str

    def summary(self):
        return f"[{self.backend}] stage={self.stage} rc={self.exit_code}\nSTDOUT:\n{self.stdout}\nSTDERR:\n{self.stderr}"


@dataclasses.dataclass
class DiffResult:
    agreed: bool
    failure_kind: str  # "", "check_fail", "check_crash", "backend_fail:<b...>", "mismatch:<details>"
    check_rc: object
    check_err: str
    results: dict  # backend -> BackendResult


class RuntimeEnv:
    """Shared temporary runtime environment for fast 4-backend execution.

    Prebuilds libglorious_rt.a (if absent), C99 runtime objects, WASI runner,
    and a warm compiler module cache copied per worker thread. Never writes into
    `compiler/` or `library/`.
    """

    def __init__(self, compiler, library, timeout=15, cc="clang", node="node"):
        self.compiler = compiler
        self.library = library
        self.timeout = timeout
        self.cc = cc
        self.node = node
        self._tmp = None
        self.rt_a = None
        self.c_rt_objs = []
        self.wasi_js = None
        self.warm_cache = None
        self._tls = threading.local()
        self._cache_idx = 0
        self._cache_lock = threading.Lock()

    def __enter__(self):
        self._tmp = tempfile.mkdtemp(prefix="glorious-diff-fuzz.")
        self._prepare()
        return self

    def __exit__(self, exc_type, exc, tb):
        if self._tmp and os.path.isdir(self._tmp):
            shutil.rmtree(self._tmp, ignore_errors=True)
        self._tmp = None

    def _base_env(self, cache_dir):
        env = dict(os.environ)
        env["XDG_CACHE_HOME"] = cache_dir
        env["GLORIOUS_CACHE_DIR"] = cache_dir
        env["GLORIOUS_LIBRARY"] = self.library
        if self.rt_a:
            env["GLORIOUS_RT"] = self.rt_a
        return env

    def _prepare(self):
        prep_cache = os.path.join(self._tmp, "prep_cache")
        os.makedirs(prep_cache, exist_ok=True)

        # 1. Native runtime archive (use existing or build into temp dir)
        env_rt = os.environ.get("GLORIOUS_RT")
        repo_rt = os.path.join(ROOT, "compiler/runtime/libglorious_rt.a")
        if env_rt and os.path.isfile(env_rt):
            self.rt_a = env_rt
        elif os.path.isfile(repo_rt):
            self.rt_a = repo_rt
        else:
            out_rt = os.path.join(self._tmp, "libglorious_rt.a")
            build_sh = os.path.join(ROOT, "compiler/runtime/build.sh")
            env = self._base_env(prep_cache)
            env["GLORIOUSC"] = self.compiler
            rc, out, err = _run_cmd(["sh", build_sh, out_rt], self._tmp, env, timeout=max(self.timeout, 30))
            if rc != 0 or not os.path.isfile(out_rt):
                raise RuntimeError(f"failed to build temp libglorious_rt.a (rc={rc}): {out}\n{err}")
            self.rt_a = out_rt

        # 2. C99 runtime objects (built once)
        c_rt_dir = os.path.join(self._tmp, "c_rt")
        os.makedirs(c_rt_dir, exist_ok=True)
        rt_gl = os.path.join(ROOT, "compiler/runtime/rt.glorious")
        rt_c = os.path.join(c_rt_dir, "rt.c")
        env = self._base_env(prep_cache)
        rc, out, err = _run_cmd(
            [self.compiler, "c", "--raw-rt", rt_gl, "--library", self.library],
            c_rt_dir,
            env,
            timeout=max(self.timeout, 30),
        )
        if rc != 0:
            raise RuntimeError(f"failed to emit C99 runtime (rc={rc}): {err}")
        with open(rt_c, "w") as f:
            f.write(out)

        rt_o = os.path.join(c_rt_dir, "rt.o")
        sw_o = os.path.join(c_rt_dir, "switch.o")
        intr_o = os.path.join(c_rt_dir, "intrinsics.o")
        abi_o = os.path.join(c_rt_dir, "abi_shims.o")

        cc_jobs = [
            ([self.cc, "-O1", "-std=c99", "-w", "-c", rt_c, "-o", rt_o], "rt.o"),
            ([self.cc, "-c", os.path.join(ROOT, "compiler/runtime/switch.S"), "-o", sw_o], "switch.o"),
            ([self.cc, "-O1", "-w", "-c", os.path.join(ROOT, "compiler/runtime/intrinsics.c"), "-o", intr_o], "intrinsics.o"),
            ([self.cc, "-O1", "-w", "-c", os.path.join(ROOT, "compiler/runtime/abi_shims.c"), "-o", abi_o], "abi_shims.o"),
        ]
        for cmd, label in cc_jobs:
            rc, out, err = _run_cmd(cmd, c_rt_dir, env, timeout=max(self.timeout, 30))
            if rc != 0:
                raise RuntimeError(f"failed to compile C99 runtime object {label} (rc={rc}): {out}\n{err}")
        self.c_rt_objs = [rt_o, sw_o, intr_o, abi_o]

        # 3. WASI preview1 runner script
        self.wasi_js = os.path.join(self._tmp, "wasi_run.mjs")
        with open(self.wasi_js, "w") as f:
            f.write(WASI_RUNNER_JS)

        # 4. Warm module cache (prelude + std::vec + std::comptime + std::host)
        self.warm_cache = os.path.join(self._tmp, "warm_cache")
        os.makedirs(self.warm_cache, exist_ok=True)
        warm_src = os.path.join(self._tmp, "warm.glorious")
        with open(warm_src, "w") as f:
            f.write(
                "use std::vec::{Vec};\n"
                "use std::comptime::{field_count, size_of};\n"
                "use std::host::{run_host, exit};\n"
                "fn main() { run_host({ println(0); exit(0i32) }) }\n"
            )
        _run_cmd(
            [self.compiler, "check", warm_src, "--library", self.library],
            self._tmp,
            self._base_env(self.warm_cache),
            timeout=max(self.timeout, 30),
        )

    def _worker_cache(self):
        cdir = getattr(self._tls, "cache_dir", None)
        if cdir and os.path.isdir(cdir):
            return cdir
        with self._cache_lock:
            self._cache_idx += 1
            idx = self._cache_idx
        cdir = os.path.join(self._tmp, f"worker_cache_{idx}")
        shutil.copytree(self.warm_cache, cdir)
        self._tls.cache_dir = cdir
        return cdir

    def eval_check_only(self, src, timeout=5):
        cache_dir = self._worker_cache()
        with tempfile.TemporaryDirectory(prefix="chk.", dir=self._tmp) as d:
            p = os.path.join(d, "p.glorious")
            with open(p, "w") as f:
                f.write(src)
            env = self._base_env(cache_dir)
            return _run_cmd([self.compiler, "check", p, "--library", self.library], d, env, timeout=timeout)

    def eval_all_backends(self, src):
        cache_dir = self._worker_cache()
        with tempfile.TemporaryDirectory(prefix="diff.", dir=self._tmp) as d:
            src_path = os.path.join(d, "p.glorious")
            with open(src_path, "w") as f:
                f.write(src)
            env = self._base_env(cache_dir)

            # 0. Check phase
            rc, out, err = _run_cmd([self.compiler, "check", src_path, "--library", self.library], d, env, self.timeout)
            bad, reason = reducer.is_crash_or_defect(rc, out, err)
            if bad:
                return DiffResult(False, f"check_crash:{reason}", rc, (out + "\n" + err).strip(), {})
            if rc != 0:
                return DiffResult(False, "check_fail", rc, (out + "\n" + err).strip(), {})

            results = {}

            # 1. LLVM native
            llvm_bin = os.path.join(d, "p.llvm")
            rc, out, err = _run_cmd(
                [self.compiler, "native", src_path, "-o", llvm_bin, "--library", self.library],
                d,
                env,
                self.timeout,
            )
            if rc == "timeout":
                results["llvm"] = BackendResult("llvm", "compile_timeout", "timeout", out, err)
            elif rc != 0:
                results["llvm"] = BackendResult("llvm", "compile_fail", rc, out, err)
            else:
                rrc, rout, rerr = _run_cmd([llvm_bin], d, env, self.timeout)
                stage = "run_timeout" if rrc == "timeout" else ("run_crash" if isinstance(rrc, int) and rrc < 0 else "ok")
                results["llvm"] = BackendResult("llvm", stage, rrc, _norm(rout), rerr.strip())

            # 2. x86-64 direct ELF
            x86_bin = os.path.join(d, "p.x86")
            x86_env = dict(env, GLORIOUS_BACKEND="x86")
            rc, out, err = _run_cmd(
                [self.compiler, "native", src_path, "-o", x86_bin, "--library", self.library],
                d,
                x86_env,
                self.timeout,
            )
            if rc == "timeout":
                results["x86"] = BackendResult("x86", "compile_timeout", "timeout", out, err)
            elif rc != 0:
                results["x86"] = BackendResult("x86", "compile_fail", rc, out, err)
            else:
                rrc, rout, rerr = _run_cmd([x86_bin], d, env, self.timeout)
                stage = "run_timeout" if rrc == "timeout" else ("run_crash" if isinstance(rrc, int) and rrc < 0 else "ok")
                results["x86"] = BackendResult("x86", stage, rrc, _norm(rout), rerr.strip())

            # 3. C99 backend + clang
            c_path = os.path.join(d, "p.c")
            c_bin = os.path.join(d, "p.cbin")
            rc, out, err = _run_cmd(
                [self.compiler, "c", src_path, "--library", self.library],
                d,
                env,
                self.timeout,
            )
            if rc == "timeout":
                results["c"] = BackendResult("c", "compile_timeout", "timeout", "", err)
            elif rc != 0:
                results["c"] = BackendResult("c", "compile_fail", rc, "", err)
            else:
                with open(c_path, "w") as f:
                    f.write(out)
                cc_cmd = [
                    self.cc,
                    "-O1",
                    "-std=c99",
                    "-w",
                    "-fuse-ld=lld",
                    c_path,
                    *self.c_rt_objs,
                    "-lpthread",
                    "-ldl",
                    "-lm",
                    "-o",
                    c_bin,
                ]
                crc, cout, cerr = _run_cmd(cc_cmd, d, env, self.timeout)
                if crc == "timeout":
                    results["c"] = BackendResult("c", "compile_timeout", "timeout", cout, cerr)
                elif crc != 0:
                    results["c"] = BackendResult("c", "compile_fail", crc, cout, cerr)
                else:
                    rrc, rout, rerr = _run_cmd([c_bin], d, env, self.timeout)
                    stage = "run_timeout" if rrc == "timeout" else ("run_crash" if isinstance(rrc, int) and rrc < 0 else "ok")
                    results["c"] = BackendResult("c", stage, rrc, _norm(rout), rerr.strip())

            # 4. WebAssembly WASI + node
            wasm_path = os.path.join(d, "p.wasm")
            rc, out, err = _run_cmd(
                [self.compiler, "wasm", src_path, "-o", wasm_path, "--library", self.library],
                d,
                env,
                self.timeout,
            )
            if rc == "timeout":
                results["wasm"] = BackendResult("wasm", "compile_timeout", "timeout", out, err)
            elif rc != 0:
                results["wasm"] = BackendResult("wasm", "compile_fail", rc, out, err)
            else:
                rrc, rout, rerr = _run_cmd([self.node, "--no-warnings", self.wasi_js, wasm_path], d, env, self.timeout)
                stage = "run_timeout" if rrc == "timeout" else ("run_crash" if (isinstance(rrc, int) and rrc < 0) or ("RuntimeError:" in rerr) else "ok")
                results["wasm"] = BackendResult("wasm", stage, rrc, _norm(rout), rerr.strip())

            # Compare all 4 backends
            bad_backends = [b for b in BACKENDS if results[b].stage != "ok"]
            if bad_backends:
                tag = ",".join(f"{b}={results[b].stage}" for b in bad_backends)
                return DiffResult(False, f"backend_fail:{tag}", 0, "", results)

            ref = results["llvm"]
            diffs = []
            for b in BACKENDS[1:]:
                cur = results[b]
                if cur.exit_code != ref.exit_code:
                    diffs.append(f"{b}_rc({cur.exit_code}!={ref.exit_code})")
                elif cur.stdout != ref.stdout:
                    diffs.append(f"{b}_stdout")
            if diffs:
                return DiffResult(False, "mismatch:" + ",".join(diffs), 0, "", results)

            return DiffResult(True, "", 0, "", results)


# ---------------------------------------------------------------------------
# Structure-aware valid Glorious program generator
# ---------------------------------------------------------------------------

class StructureAwareGen:
    """Deterministic generator producing valid, terminating Glorious programs
    exercising all core CPU/WASM language subsystems without legacy effect syntax."""

    def __init__(self, seed, idx):
        self.seed = seed
        self.idx = idx
        self.r = random.Random(seed * 1000003 + idx * 9176 + 17)
        self.fresh = 0
        self.helpers = []  # (name, arity, performs_ask)

    def name(self, base):
        self.fresh += 1
        return f"{base}{self.fresh}"

    def small_int(self):
        return str(self.r.choice([0, 1, 2, 3, 5, 7, 11, 13, 19, 29, 42, -1, -3, -7, -11]))

    def gen_int_expr(self, env, depth, performs=False):
        r = self.r
        ints = env["int"]
        if depth <= 0:
            choices = ["lit", "var"] + (["ask"] if performs else [])
        else:
            choices = [
                "lit", "var", "bin", "bin", "bit", "wrap", "if",
                "opt_match", "res_match", "call", "closure", "loop_expr",
            ]
            if env["vec"]:
                choices += ["vec_len", "vec_idx"]
            if performs:
                choices += ["ask", "ask"]
        c = r.choice(choices)

        if c == "var" and ints:
            return r.choice(ints)
        if c == "bin":
            op = r.choice(["+", "-", "*", "/", "%"])
            a = self.gen_int_expr(env, depth - 1, performs)
            b = self.gen_int_expr(env, depth - 1, performs)
            if op in ("+", "-", "*"):
                return f"((({a}) % 500) {op} (({b}) % 500))"
            d = r.choice([2, 3, 5, 7, 11, -3, -5])
            return f"(({a}) {op} {d})"
        if c == "bit":
            op = r.choice(["int_and", "int_or", "int_xor", "int_shl", "int_shr"])
            a = self.gen_int_expr(env, depth - 1, performs)
            if op == "int_shl":
                return f"int_shl(({a}) % 1024, {r.randint(1, 5)})"
            if op == "int_shr":
                return f"int_shr(({a}), {r.randint(1, 4)})"
            b = self.gen_int_expr(env, depth - 1, performs)
            return f"{op}(({a}) % 4096, ({b}) % 4096)"
        if c == "wrap":
            kind = r.choice(["u8_add", "u8_mul", "u32_add", "i64_mul"])
            if kind == "u8_add":
                return f"(int_wrapping_add({r.randint(150, 255)}u8, {r.randint(50, 255)}u8) as i64)"
            if kind == "u8_mul":
                return f"(int_wrapping_mul({r.randint(15, 255)}u8, {r.randint(15, 255)}u8) as i64)"
            if kind == "u32_add":
                return f"(int_wrapping_add({r.randint(4294967200, 4294967295)}u32, {r.randint(10, 200)}u32) as i64)"
            return f"(int_wrapping_mul({r.randint(10000, 99999)}i64, {r.randint(10000, 99999)}i64) % 1000000)"
        if c == "if":
            cond = self.gen_bool_expr(env, depth - 1, performs)
            t = self.gen_int_expr(env, depth - 1, performs)
            e = self.gen_int_expr(env, depth - 1, performs)
            return f"(if({cond}) {{ {t} }} else {{ {e} }})"
        if c == "opt_match" and env["opt"]:
            o = r.choice(env["opt"])
            v = self.name("ov")
            inner = dict(env, int=ints + [v])
            return (
                f"match({o}) {{ Some({v}) => {self.gen_int_expr(inner, depth - 1, performs)}, "
                f"None => {self.gen_int_expr(env, depth - 1, performs)} }}"
            )
        if c == "res_match":
            v = self.name("rv")
            inner = dict(env, int=ints + [v])
            cond = self.gen_bool_expr(env, depth - 1, performs)
            arg = self.gen_int_expr(env, depth - 1, performs)
            return (
                f"match(mk_res({cond}, {arg})) {{ Ok({v}) => {self.gen_int_expr(inner, depth - 1, performs)}, "
                f"Err({v}) => {self.gen_int_expr(inner, depth - 1, performs)} }}"
            )
        if c == "vec_len" and env["vec"]:
            return f"({r.choice(env['vec'])}.len() as i64)"
        if c == "vec_idx" and env["vec"]:
            v = r.choice(env["vec"])
            i = self.gen_int_expr(env, depth - 1, performs)
            return f"{v}[(iabs({i}) % ({v}.len() as i64)) as usize]"
        if c == "call":
            cands = [f for f in self.helpers if performs or not f[2]]
            if cands:
                fname, arity, _ = r.choice(cands)
                args = ", ".join(self.gen_int_expr(env, depth - 1, performs) for _ in range(arity))
                return f"{fname}({args})"
        if c == "closure":
            x = self.name("cx")
            body = self.gen_int_expr(dict(env, int=ints + [x]), depth - 1, False)
            arg = self.gen_int_expr(env, depth - 1, performs)
            return f"apply1(fn({x}: i64) -> i64 {{ {body} }}, {arg})"
        if c == "loop_expr":
            j = self.name("lj")
            s = self.name("ls")
            lim = r.randint(2, 6)
            return (
                f"({{ let mut {j} = 0; let mut {s} = 0; loop {{ {j} = {j} + 1; "
                f"if({j} > {lim}) {{ break({s}) }}; "
                f"if({j} % 2 == 0) {{ continue() }}; "
                f"{s} = {s} + {j} * 3 }} }}())"
            )
        if c == "ask" and performs:
            arg = self.gen_int_expr(env, depth - 1, False) if depth > 0 else self.small_int()
            return f"ask(({arg}) % 200)"
        return self.small_int()

    def gen_bool_expr(self, env, depth, performs=False):
        r = self.r
        choices = ["cmp", "cmp", "and", "or", "not", "lit"] if depth > 0 else ["cmp", "lit"]
        c = r.choice(choices)
        if c == "cmp":
            op = r.choice(["<", "<=", "==", "!=", ">", ">="])
            return f"({self.gen_int_expr(env, depth - 1, performs)} {op} {self.gen_int_expr(env, depth - 1, performs)})"
        if c == "and":
            return f"({self.gen_bool_expr(env, depth - 1, performs)} and {{ {self.gen_bool_expr(env, depth - 1, performs)} }})"
        if c == "or":
            return f"({self.gen_bool_expr(env, depth - 1, performs)} or {{ {self.gen_bool_expr(env, depth - 1, performs)} }})"
        if c == "not":
            return f"not({self.gen_bool_expr(env, depth - 1, performs)})"
        return r.choice(["true", "false"])

    def gen_stmts(self, env, n, depth, performs=False):
        r = self.r
        out = []
        env = dict(env)
        for _ in range(n):
            c = r.choice(["let", "let", "opt", "vec", "mut_ref", "while", "for_n", "when_mut"])
            if c == "let":
                x = self.name("v")
                out.append(f"let {x} = {self.gen_int_expr(env, depth, performs)};")
                env["int"] = env["int"] + [x]
            elif c == "opt":
                o = self.name("o")
                val = f"Some({self.gen_int_expr(env, depth - 1, performs)})" if r.random() < 0.7 else "None"
                out.append(f"let {o}: Option<i64> = {val};")
                env["opt"] = env["opt"] + [o]
            elif c == "vec":
                v = self.name("vec")
                items = ", ".join(self.gen_int_expr(env, depth - 1, performs) for _ in range(r.randint(1, 4)))
                out.append(f"let mut {v} = Vec::from_array([{items}]);")
                if r.random() < 0.6:
                    out.append(f"Vec::push(&mut {v}, {self.gen_int_expr(env, depth - 1, performs)});")
                env["vec"] = env["vec"] + [v]
            elif c == "mut_ref":
                x = self.name("mr")
                out.append(f"let mut {x} = {self.gen_int_expr(env, depth - 1, performs)};")
                out.append(f"bump_ref(&mut {x}, ({self.gen_int_expr(env, depth - 1, performs)}) % 200);")
                env["int"] = env["int"] + [x]
            elif c == "while":
                i = self.name("wi")
                acc = self.name("wa")
                lim = r.randint(1, 5)
                b_env = dict(env, int=env["int"] + [i, acc])
                out.append(
                    f"let mut {i} = 0; let mut {acc} = 0; "
                    f"while({{ {i} < {lim} }}) {{ {acc} = ({acc} + ({self.gen_int_expr(b_env, depth - 1, False)}) % 200) % 10000; {i} = {i} + 1 }};"
                )
                env["int"] = env["int"] + [acc]
            elif c == "for_n":
                acc = self.name("fa")
                fi = self.name("fi")
                lim = r.randint(1, 5)
                out.append(
                    f"let mut {acc} = 0; "
                    f"for(0..{lim}) {{ {fi} => {acc} = {acc} + ({fi} as i64) * {r.randint(2, 7)} }};"
                )
                env["int"] = env["int"] + [acc]
            elif c == "when_mut":
                x = self.name("wm")
                out.append(f"let mut {x} = {self.gen_int_expr(env, depth - 1, performs)};")
                out.append(f"if({self.gen_bool_expr(env, depth - 1, performs)}) {{ {x} = ({x} % 500) + {r.randint(1, 17)} }};")
                env["int"] = env["int"] + [x]
        return out, env

    def gen_helper_fn(self, performs):
        fname = self.name("hf")
        arity = self.r.randint(1, 3)
        params = [self.name("p") for _ in range(arity)]
        env = {"int": params, "opt": [], "vec": []}
        stmts, env = self.gen_stmts(env, self.r.randint(1, 3), 2, performs)
        # Optionally add an early labeled return using @fname
        early = ""
        if self.r.random() < 0.45:
            thresh = self.r.randint(30, 90)
            early = f"if(iabs({params[0]}) > {thresh}) {{ return(({params[0]} % 100) + 7, @{fname}) }}; "
        ret = self.gen_int_expr(env, 2, performs)
        eff = " / Ask" if performs else ""
        sig = ", ".join(f"{p}: i64" for p in params)
        self.helpers.append((fname, arity, performs))
        return f"fn {fname}({sig}) -> i64{eff} {{ {early}{' '.join(stmts)} {ret} }}"

    def program(self):
        r = self.r
        k1 = r.randint(2, 19)
        k2 = r.randint(3, 23)
        k3 = r.randint(5, 31)
        ct_n = r.randint(4, 10)
        eff_lim = r.randint(3, 8)
        eff_stop = r.randint(1, eff_lim + 2)
        exit_code = r.choice([0, 0, 0, 0, 1, 5, 11, 23])
        use_drop = r.random() < 0.75
        use_float = r.random() < 0.85
        use_spread = r.random() < 0.85
        use_comptime = r.random() < 0.90
        use_slices = r.random() < 0.85
        use_linear = r.random() < 0.80

        lines = [
            f"// Structure-aware differential fuzz program (seed={self.seed}, idx={self.idx})",
            "use std::intrinsics::*;",
            "use std::vec::{Vec};",
            "use std::comptime::{field_count, size_of};",
            "use std::host::{run_host, println, exit};",
            "",
            "fn iabs(x: i64) -> i64 { if(x < 0) { 0 - x } else { x } }",
            "fn bump_ref(p: &mut i64, k: i64) { *p = (*p % 10000) + k }",
            "fn apply1<F>(f: F, x: i64) -> i64 where F: Fn<(i64,), Output = i64> { f(x) }",
            "fn fold_n<F>(n: i64, init: i64, f: F) -> i64 where F: Fn<(i64, i64), Output = i64> {",
            "    let mut acc = init; let mut i = 0;",
            "    while({ i < n }) { acc = f(acc, i); i = i + 1 };",
            "    acc",
            "}",
            "fn mk_res(b: Bool, x: i64) -> Result<i64, i64> { if(b) { Ok(x) } else { Err(0 - x) } }",
            "",
            "// Generics & nested structs (including mixed-alignment layout)",
            "struct Pair<T> { a: T, b: T }",
            "impl<T> Use<[0, *]> for Pair<T> {}",
            "fn swap_pair<T>(p: Pair<T>) -> Pair<T> { Pair { a: p.b, b: p.a } }",
            "fn pick_second<A, B>(_x: A, y: B) -> B { y }",
            "struct Packed { tag: u8, big: i64, flag: Bool, mid: u32, tail: u8 }",
            "impl Use<[0, *]> for Packed {}",
            "fn packed_hash(p: &Packed) -> i64 { (p.tag as i64) * 31 + (p.big % 1000) + (if(p.flag) { 17 } else { 3 }) + (p.mid as i64) + (p.tail as i64) }",
            "struct Inner { p: i64, q: i64 }",
            "impl Use<[0, *]> for Inner {}",
            "struct Outer { a: Inner, b: Inner, tag: i64 }",
            "impl Use<[0, *]> for Outer {}",
            "fn outer_score(o: &Outer) -> i64 { (o.a.p % 500) * 3 + (o.b.q % 500) + o.tag }",
            "fn mutate_outer(o: &mut Outer, d: i64) { o.a.p = (o.a.p % 500) + d; o.b.q = int_xor(o.b.q, d * 5); o.tag = o.tag + 1 }",
            "",
            "// Enums & pattern matching (including integer switch & mixed-align payload)",
            "enum Expr { Num(i64), Sum(i64, i64), Boxed(Inner, i64), Pack(Packed), Zero }",
            "impl Use<[0, *]> for Expr {}",
            "fn eval_expr(e: Expr) -> i64 {",
            "    match(e) {",
            "        Expr::Num(n) => n,",
            "        Expr::Sum(x, y) => (x % 500) + (y % 500),",
            "        Expr::Boxed(inn, z) => (inn.p % 500) - (inn.q % 500) + z,",
            "        Expr::Pack(pk) => packed_hash(&pk),",
            "        Expr::Zero => 0",
            "    }",
            "}",
            "fn switch_int(n: i64) -> i64 {",
            "    match(n) { -2 => 101, -1 => 202, 0 => 303, 1 => 404, 2 => 505, 3 => 606, _ => (n % 50) * 7 }",
            "}",
            "",
            "// Algebraic effects (strictly `/ E` and `/ A + E` syntax)",
            "effect Ask { ask(i64) -> i64 }",
            "effect Tell { tell(i64) -> () }",
            "effect Stop { [0, 0] bail(i64) -> ! }",
            "fn multi_eff(lim: i64, stop_at: i64) -> i64 / Ask + Stop {",
            "    let mut i = 0; let mut acc = 0;",
            "    while({ i < lim }) {",
            f"        if(i == stop_at) {{ bail(acc + i * {k1}) }};",
            f"        acc = (acc + ask(i * {k2} + 1)) % 10000;",
            "        i = i + 1",
            "    };",
            "    acc",
            "}",
            "fn tell_ask(x: i64) -> i64 / Ask + Tell { tell(x); ask(x + 2) * 3 }",
            "",
            "// Labeled early return + recursion",
            "fn find_sq(target: i64) -> i64 {",
            "    let mut i = 1;",
            "    loop {",
            "        if(i * i >= target) { return(i, @find_sq) };",
            "        i = i + 1;",
            "        if(i > 50) { break(50) };",
            "    }",
            "}",
            "fn is_even_r(n: i64) -> Bool { if(n <= 0) { true } else { is_odd_r(n - 1) } }",
            "fn is_odd_r(n: i64) -> Bool { if(n <= 0) { false } else { is_even_r(n - 1) } }",
            "",
        ]

        if use_drop:
            lines += [
                "struct DropWatch { id: i64 }",
                "impl Drop for DropWatch { fn drop(d: &mut DropWatch) { d.id = 0 } }",
                "",
            ]

        if use_linear:
            lines += [
                "struct LinTok { v: i64 }",
                "impl Use<[1, 1]> for LinTok {}",
                "fn consume_lin(t: LinTok, m: i64) -> i64 { let LinTok { v } = t; (v % 500) * m + 1 }",
                "struct AffTok { v: i64 }",
                "impl Use<[0, 1]> for AffTok {}",
                "fn maybe_aff(a: AffTok, flag: Bool) -> i64 { if(flag) { let AffTok { v } = a; v + 9 } else { 0 } }",
                "",
            ]

        if use_slices:
            lines += [
                "fn slice_sum(s: &[i64]) -> i64 { let mut acc = 0; for(0..s.len()) { i => acc = acc + s[i] }; acc }",
                "fn slice_bump(s: &mut [i64], k: i64) { let mut s = s; for(0..s.len()) { i => s[i] = (s[i] % 500) + k } }",
                "",
            ]

        if use_spread:
            lines += [
                "trait IntoI64 { fn to_i64(self: Self) -> i64 }",
                "impl IntoI64 for i64 { fn to_i64(self: i64) -> i64 { self } }",
                "impl IntoI64 for u8 { fn to_i64(self: u8) -> i64 { self as i64 } }",
                "impl IntoI64 for u32 { fn to_i64(self: u32) -> i64 { self as i64 } }",
                "trait TupleSum { fn tsum(self: Self) -> i64 }",
                "impl TupleSum for () { fn tsum(self: ()) -> i64 { 0 } }",
                "impl<H, ..R> TupleSum for (H, ..R) where H: IntoI64, (..R): TupleSum {",
                "    fn tsum(self: (H, ..R)) -> i64 { let (h, ..r) = self; (h.to_i64() % 1000) + (..r).tsum() }",
                "}",
                "",
            ]

        if use_float:
            # Exact dyadic fractions => deterministic IEEE-754 across all 4 CPU/WASM backends
            f_a = r.choice(["0.5", "1.25", "2.5", "-1.5", "3.75"])
            f_b = r.choice(["0.25", "0.125", "-0.5", "1.5", "2.25"])
            f_n = r.randint(3, 8)
            lines += [
                "fn float_work(n: i64) -> i64 {",
                f"    let mut acc: f64 = {f_a};",
                "    let mut i = 1;",
                "    while({ i <= n }) {",
                f"        acc = acc + (i as f64) * 0.5 - ({f_b});",
                "        i = i + 1",
                "    };",
                f"    let f32a: f32 = narrow({f_a});",
                f"    let f32b: f32 = narrow({f_b});",
                "    let f32sum: f64 = widen(f32a + f32b * narrow(2.0));",
                f"    let bonus = if(acc > f32sum) {{ {k1} }} else {{ {k2} }};",
                f"    ((acc + f32sum) * 8.0) as i64 + bonus + {f_n}",
                "}",
                "",
            ]

        if use_comptime:
            lines += [
                "struct CtRec { x: i64, y: i64, z: i64 }",
                "fn ct_fact(n: i64) -> i64 { if(n <= 1) { 1 } else { n * ct_fact(n - 1) } }",
                "const CT_SUM: i64 = comptime {",
                "    let mut s = 0;",
                f"    for(0..{ct_n}) {{ i => s = s + ((i as i64) + 1) * {k1} }};",
                f"    s + ct_fact({r.randint(4, 7)})",
                "};",
                f"const CT_ARR: [i64; 4] = comptime {{ [{k1}, {k2}, {k3}, {k1 + k2}] }};",
                "",
            ]

        # Random helper functions (pure and effectful)
        n_helpers = r.randint(2, 4)
        for hi in range(n_helpers):
            lines.append(self.gen_helper_fn(performs=(hi == 0 or r.random() < 0.35)))
        lines.append("")

        # Build main()
        body = []
        env = {"int": [], "opt": [], "vec": []}
        s_lines, env = self.gen_stmts(env, r.randint(2, 5), 2, performs=False)
        body.extend(s_lines)

        # Struct + mutation + enum match + generics + mixed-alignment Packed + switch
        body.append(
            f"let mut out_s = Outer {{ a: Inner {{ p: {k1}, q: {k2} }}, b: Inner {{ p: {k3}, q: -{k1} }}, tag: {self.idx} }};"
        )
        body.append(f"mutate_outer(&mut out_s, {r.randint(-5, 9)});")
        body.append("let os_val = outer_score(&out_s);")
        body.append(
            f"let pk = Packed {{ tag: {r.randint(1, 200)}u8, big: -{r.randint(10, 500)}, "
            f"flag: ({self.idx} % 2) == 0, mid: {r.randint(1, 5000)}u32, tail: {r.randint(1, 100)}u8 }};"
        )
        body.append(f"let p_sw = swap_pair(Pair {{ a: {k1}, b: {k2} }});")
        body.append(
            f"let neg_math = (-{r.randint(17, 99)} / {r.choice([3, 5, -3, -7])}) + "
            f"(-{r.randint(17, 99)} % {r.choice([3, 5, 7])}) + int_shr(-{r.randint(16, 255)}, {r.randint(1, 3)});"
        )
        body.append(
            f"let g_val = pick_second(p_sw.a, p_sw.b) + eval_expr(Expr::Boxed(out_s.a, {k3})) "
            f"+ eval_expr(Expr::Pack(pk)) + switch_int((os_val % 7) - 3) + neg_math;"
        )
        env["int"] = env["int"] + ["os_val", "g_val"]

        # Labeled return + mutual recursion
        body.append(
            f"let ctl_val = find_sq({r.randint(10, 120)}) + (if(is_even_r({r.randint(4, 15)})) {{ {k1} }} else {{ {k2} }});"
        )
        env["int"] = env["int"] + ["ctl_val"]

        # Closure with multi-variable capture + HOF fold
        body.append(f"let cap_k = {k1} + (os_val % 13);")
        body.append(f"let cap_u: u8 = {r.randint(1, 50)}u8;")
        body.append(f"let cap_b: Bool = ({self.idx} % 3) == 0;")
        body.append(
            f"let hof_val = fold_n({r.randint(4, 9)}, {k2}, fn(a: i64, b: i64) -> i64 {{ "
            f"int_xor((a % 1000) + cap_k + (cap_u as i64), b * {k3} + (if(cap_b) {{ 3 }} else {{ 1 }})) }});"
        )
        env["int"] = env["int"] + ["hof_val"]

        # Algebraic effects (handle all effectful helpers + multi_eff + tell_ask)
        for fname, arity, performs in self.helpers:
            if performs:
                args = ", ".join(self.small_int() for _ in range(arity))
                h = self.name("he")
                arm = r.choice([
                    "ask(x, k) => k(x + 1)",
                    "ask(x) => x + 7",
                    "r => r + 50, ask(x, k) => k(x * 2)",
                ])
                body.append(f"let {h} = handle {fname}({args}) {{ {arm} }};")
                env["int"] = env["int"] + [h]
        body.append("let mut eff_state = 0;")
        body.append(
            f"let eff_v1 = handle (handle multi_eff({eff_lim}, {eff_stop}) {{ bail(c) => c + 200 }}) "
            f"{{ r => r + eff_state, ask(v, k) => eff_state = eff_state + (v % 100); k(eff_state) }};"
        )
        inner_t = r.choice(["tell(v, k) => k(())", "tell(v) => ()"])
        outer_a = r.choice(["ask(x, k) => k(x * 2)", "ask(x) => x + 11", "r => r + 5, ask(x, k) => k(x - 1)"])
        body.append(f"let eff_v2 = handle (handle tell_ask({k1}) {{ {inner_t} }}) {{ {outer_a} }};")
        env["int"] = env["int"] + ["eff_v1", "eff_v2"]

        # Slices, Vec, String
        if use_slices:
            arr_lits = ", ".join(str(r.randint(-20, 40)) for _ in range(4))
            body.append(f"let mut s_arr = [{arr_lits}];")
            body.append(f"slice_bump(s_arr.as_mut_slice(), {r.randint(1, 7)});")
            body.append("let mut s_vec = Vec::from_array([3i64, 6i64, 9i64]);")
            body.append(f"Vec::push(&mut s_vec, slice_sum(&s_arr));")
            body.append(f"slice_bump(Vec::as_mut_slice(&mut s_vec), {r.randint(2, 5)});")
            body.append("let popped = match(Vec::pop(&mut s_vec)) { Some(x) => x, None => 0 };")
            body.append(f'let mut s_str = String::from("k{k1}");')
            body.append(f's_str.push_str("_v{k2}");')
            body.append("let sv_val = slice_sum(&s_arr) + popped + (s_str.len() as i64) + (s_vec.len() as i64);")
            env["int"] = env["int"] + ["sv_val"]
        else:
            body.append("let sv_val = 0;")

        # Tuples & Spread
        if use_spread:
            arity = r.randint(1, 5)
            elems = []
            for _ in range(arity):
                ty = r.choice(["i64", "u8", "u32"])
                if ty == "i64":
                    elems.append(f"{r.randint(-40, 80)}i64")
                elif ty == "u8":
                    elems.append(f"{r.randint(1, 200)}u8")
                else:
                    elems.append(f"{r.randint(1, 500)}u32")
            tup_lit = f"({elems[0]},)" if arity == 1 else f"({', '.join(elems)})"
            body.append(f"let tup_v = {tup_lit};")
            body.append("let tup_c = clone(&tup_v);")
            body.append("let tup_eq = if(eq(&tup_v, &tup_c)) { 1 } else { 0 };")
            body.append("let sp_val = tup_v.tsum() + tup_eq;")
            env["int"] = env["int"] + ["sp_val"]
        else:
            body.append("let sp_val = 0;")

        # Float
        if use_float:
            body.append(f"let fl_val = float_work({r.randint(3, 8)});")
            env["int"] = env["int"] + ["fl_val"]
        else:
            body.append("let fl_val = 0;")

        # Linear/affine
        if use_linear:
            body.append(f"let ltok = LinTok {{ v: {k1} + (os_val % 50) }};")
            body.append("let lin_val = if(ctl_val % 2 == 0) { consume_lin(ltok, 3) } else { consume_lin(ltok, 5) };")
            body.append(f"let aff_val = maybe_aff(AffTok {{ v: {k3} }}, ({self.idx} % 2) == 0);")
            env["int"] = env["int"] + ["lin_val", "aff_val"]
        else:
            body.append("let lin_val = 0; let aff_val = 0;")

        # Comptime
        if use_comptime:
            body.append(f"let ct_inline = comptime {{ {k1} * {k2} + {k3} }};")
            body.append("let ct_meta = comptime { (field_count<CtRec>() as i64) + (size_of<CtRec>() as i64) };")
            body.append("let ct_arr = CT_ARR;")
            body.append("let ct_val = CT_SUM + ct_inline + ct_meta + ct_arr[0] + ct_arr[3];")
            env["int"] = env["int"] + ["ct_val"]
        else:
            body.append("let ct_val = 0;")

        # Drop watch inside inner block so drop happens deterministically before exit()
        if use_drop:
            body.append(f"{{ let _dw1 = DropWatch {{ id: {k1} }}; let _dw2 = DropWatch {{ id: {k2} }}; () }};")

        # Final computed checksum expression
        final_expr = self.gen_int_expr(env, 2, performs=False)
        body.append(f"let fin_val = {final_expr};")
        body.append(
            'println((String::from("a=") + os_val + "|" + g_val + "|" + ctl_val + "|" + hof_val + "|" + eff_v1 + "|" + eff_v2).as_str());'
        )
        body.append(
            'println((String::from("b=") + sv_val + "|" + sp_val + "|" + fl_val + "|" + lin_val + "|" + aff_val + "|" + ct_val + "|" + fin_val).as_str());'
        )
        body.append(f"exit({exit_code}i32)")

        lines.append("fn main() {")
        lines.append("    run_host({")
        for b in body:
            lines.append(f"        {b}")
        lines.append("    })")
        lines.append("}")
        return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Adversarial / mutated crash fuzzer generator
# ---------------------------------------------------------------------------

def _load_test_pool():
    pool = []
    tests_dir = os.path.join(ROOT, "tests")
    for sub in ("", "conformance"):
        d = os.path.join(tests_dir, sub) if sub else tests_dir
        if not os.path.isdir(d):
            continue
        for name in sorted(os.listdir(d)):
            if not name.endswith(".cases"):
                continue
            try:
                text = open(os.path.join(d, name), errors="replace").read()
            except OSError:
                continue
            for block in text.split("#### case")[1:]:
                src = block.split("#### expect")[0]
                ls = [l for l in src.splitlines()[1:] if not l.startswith("####")]
                if ls and len(ls) <= 45:
                    # Skip any legacy `{|` effect row cases in mutation pool
                    joined = "\n".join(ls) + "\n"
                    if "{|" not in joined:
                        pool.append(joined)
    return pool


ADVERSARIAL_TEMPLATES = [
    # 1. Borrow checker torture: dangling ref, double &mut, immutable slice write, borrow across move
    "fn bad_dangle() -> &i64 { let x = 42; &x }\nfn main() { let _ = bad_dangle(); }\n",
    "fn alias(a: &mut i64, b: &mut i64) { *a = *b + 1 }\nfn main() { let mut x = 1; alias(&mut x, &mut x) }\n",
    "fn mut_imm(s: &[i64]) { let mut s = s; s[0] = 9 }\nfn main() { let a = [1, 2]; mut_imm(&a) }\n",
    "fn use_after_move() { let s = String::from(\"hi\"); let t = s; say(s.len() + t.len()) }\nfn main() { use_after_move() }\n",
    "fn borrow_and_mutate() { let mut x = 5; let r = &x; x = 10; say(*r) }\nfn main() { borrow_and_mutate() }\n",
    # 2. Linearity & affinity torture
    "struct Lin { x: i64 }\nimpl Use<[1, 1]> for Lin {}\nfn main() { let _l = Lin { x: 1 }; }\n",
    "struct Lin { x: i64 }\nimpl Use<[1, 1]> for Lin {}\nfn eat(l: Lin) -> i64 { let Lin { x } = l; x }\nfn main() { let l = Lin { x: 1 }; say(eat(l) + eat(l)) }\n",
    "struct Lin { x: i64 }\nimpl Use<[1, 1]> for Lin {}\nfn eat(l: Lin) -> i64 { let Lin { x } = l; x }\nfn main() { let l = Lin { x: 1 }; if(true) { eat(l) } else { 0 }; }\n",
    "struct Aff { x: i64 }\nimpl Use<[0, 1]> for Aff {}\nfn eat(a: Aff) -> i64 { let Aff { x } = a; x }\nfn main() { let a = Aff { x: 1 }; say(eat(a) + eat(a)) }\n",
    "struct Lin { x: i64 }\nimpl Use<[1, 1]> for Lin {}\nfn eat(l: Lin) -> i64 { let Lin { x } = l; x }\nfn main() { let l = Lin { x: 1 }; let mut i = 0; while({ i < 3 }) { let _ = eat(l); i = i + 1 } }\n",
    # 3. Effect row & handler torture (modern `/ E` syntax only)
    "effect E { op(i64) -> i64 }\nfn f() -> i64 { op(1) }\nfn main() { say(f()) }\n",
    "effect E { op(i64) -> i64 }\nfn f() -> i64 / E { op(1) }\nfn main() { let _ = handle f() { op(x, k) => k(true) }; }\n",
    "effect E { [0, 0] die(i64) -> ! }\nfn f() -> i64 / E { die(1) }\nfn main() { let _ = handle f() { die(x, k) => k(x) }; }\n",
    "effect A { a() -> i64 }\neffect B { b() -> i64 }\nfn f() -> i64 / A + B { a() + b() }\nfn main() { let _ = handle f() { a() => 1 }; }\n",
    # 4. Labels / break / return torture
    "fn f(x: i64) -> i64 { return(true, @f) }\nfn main() { say(f(1)) }\n",
    "fn f(x: i64) -> i64 { return(x, @nonexistent) }\nfn main() { say(f(1)) }\n",
    "fn main() { break(42) }\n",
    "fn main() { continue() }\n",
    "fn f() -> i64 { let c = fn() -> i64 { return(1, @f) }; c() }\nfn main() { say(f()) }\n",
    # 5. Generics / traits / Spread / recursive type torture
    "struct Inf { next: Inf }\nfn main() {}\n",
    "struct Pair<T> { a: T, b: T }\nfn main() { let _: Pair<i64, i64> = Pair { a: 1, b: 2 }; }\n",
    "trait T { fn m(self: Self) -> i64 }\nimpl<H, ..R> T for (H, ..R) { fn m(self: (H, ..R)) -> i64 { 0 } }\nfn main() { let x = (1, 2); say(x.m()) }\n",
    "fn main() { let x = (..1); say(x) }\n",
    "trait A: B {}\ntrait B: A {}\nfn main() {}\n",
    # 6. Comptime torture (infinite loop / runtime effect in comptime / type mismatch)
    "const BAD: i64 = comptime { let mut i = 0; while({ true }) { i = i + 1 }; i };\nfn main() { say(BAD) }\n",
    "effect E { ask() -> i64 }\nconst BAD: i64 = comptime { ask() };\nfn main() { say(BAD) }\n",
    "const BAD: i64 = comptime { true };\nfn main() { say(BAD) }\n",
    "const BAD: i64 = comptime { 1 / 0 };\nfn main() { say(BAD) }\n",
    # 7. Type / pattern / match / closure torture
    "enum E { A(i64), B(Bool) }\nfn f(e: E) -> i64 { match(e) { E::A(x) => x } }\nfn main() { say(f(E::B(true))) }\n",
    "fn main() { let f = fn(x: i64) -> Bool { x + 1 }; say(f(true)) }\n",
    # 8. Extra linearity-with-effects, duplicate decls, infinite generic recursion, partial moves
    "struct Lin { x: i64 }\nimpl Use<[1, 1]> for Lin {}\neffect Stop { [0, 0] bail() -> ! }\nfn f() -> i64 / Stop { let l = Lin { x: 1 }; bail(); let Lin { x } = l; x }\nfn main() { let _ = handle f() { bail() => 0 }; }\n",
    "struct Dup { a: i64, a: i64 }\nfn main() { let d = Dup { a: 1 }; say(d.a) }\n",
    "enum DupE { X, X(i64) }\nfn main() {}\n",
    "struct Box<T> { v: T }\nfn inf<T>(x: T) -> i64 { inf(Box { v: x }) }\nfn main() { say(inf(1i64)) }\n",
    "struct S { a: String, b: String }\nfn main() { let s = S { a: String::from(\"a\"), b: String::from(\"b\") }; let x = s.a; let y = s; say(x.len() + y.b.len()) }\n",
    "fn mut_imm_struct(s: &Inner) { s.p = 1 }\nstruct Inner { p: i64 }\nfn main() { let x = Inner { p: 0 }; mut_imm_struct(&x) }\n",
    "const OOB: i64 = comptime { let a = [1, 2, 3]; a[99] };\nfn main() { say(OOB) }\n",
    "fn main() { let mut x = 1; let r = &mut x; let c = fn() -> i64 { x }; *r = 2; say(c()) }\n",
]


def _mutate_tokens(src, rng, edits=2):
    toks = TOKEN_RE.findall(src)
    idx = [i for i, t in enumerate(toks) if not t.isspace()]
    if not idx:
        return src
    mut_toks = [
        "(", ")", "{", "}", "[", "]", "<", ">", ";", ",", ":", "::", "->", "=>", "/", "+", "-", "*",
        "&", "&mut", "mut", "let", "fn", "struct", "enum", "trait", "impl", "where", "match",
        "handle", "effect", "comptime", "const", "loop", "while", "if", "else", "when", "break",
        "return", "continue", "@main", "..r", "Use<[1, 1]>", "Use<[0, 1]>", "0", "-1",
        "99999999999999999999999999", "true", "false", "None", "Some", "Ok", "Err", "i64", "u8",
        "f64", "String", "Vec", "x", "'a", "\"unterminated",
    ]
    for _ in range(edits):
        idx = [i for i, t in enumerate(toks) if not t.isspace()]
        if not idx:
            break
        i = rng.choice(idx)
        op = rng.choice(["drop", "dup", "swap", "replace", "insert", "delete_span"])
        if op == "drop":
            toks[i] = ""
        elif op == "dup":
            toks[i] = toks[i] + " " + toks[i]
        elif op == "swap":
            j = rng.choice(idx)
            toks[i], toks[j] = toks[j], toks[i]
        elif op == "replace":
            toks[i] = rng.choice(mut_toks)
        elif op == "insert":
            toks.insert(i, rng.choice(mut_toks) + " ")
        elif op == "delete_span":
            span = rng.randint(1, min(6, len(toks) - i))
            for k in range(i, i + span):
                toks[k] = ""
    res = "".join(toks)
    # Never synthesize legacy `{|` effect row syntax
    return res.replace("{|", "/ ")


def _gen_parser_stress(rng):
    kind = rng.choice([
        "deep_parens", "deep_generics", "deep_blocks", "weird_lits",
        "bad_effects", "bad_match", "garbage_tokens", "empty_comments",
    ])
    if kind == "deep_parens":
        d = rng.randint(15, 60)
        return f"fn main() {{ let x = {'(' * d}1{')' * d}; say(x) }}\n"
    if kind == "deep_generics":
        d = rng.randint(10, 35)
        return f"struct W<T> {{ v: T }}\nfn main() {{ let _: {'W<' * d}i64{'>' * d}; }}\n"
    if kind == "deep_blocks":
        d = rng.randint(15, 50)
        return f"fn main() {{ {'{ ' * d}1{' }' * d} }}\n"
    if kind == "weird_lits":
        lit = rng.choice([
            "99999999999999999999999999999999999999",
            "0xFFFFFFFFFFFFFFFFFFFF",
            "1e999999",
            "1.2.3.4",
            "0b222",
            "\"hello\\xZZ\\u{999999}\"",
            "\"unterminated string",
            "''",
            "'abc'",
        ])
        return f"fn main() {{ let x = {lit}; say(x) }}\n"
    if kind == "bad_effects":
        row = rng.choice(["/ ", "/ A +", "/ + A", "/ A + B +", "/ 123", "/ A / B"])
        return f"effect A {{ a() -> i64 }}\nfn f() -> i64 {row} {{ 1 }}\nfn main() {{ say(f()) }}\n"
    if kind == "bad_match":
        arms = ", ".join(f"{i} => {i}" for i in range(rng.randint(10, 30)))
        return f"fn main() {{ let x = match(1) {{ {arms}, => }}; say(x) }}\n"
    if kind == "garbage_tokens":
        bag = ["fn", "let", "mut", "struct", "enum", "handle", "effect", "comptime", "=>", "->",
               "(", ")", "{", "}", "[", "]", ";", ",", "/", "+", "&", "..", "@f", "1", "x"]
        return " ".join(rng.choice(bag) for _ in range(rng.randint(10, 60))) + "\n"
    return rng.choice(["", "   \n\n", "// only comment\n", "/* unterminated comment\nfn main() {}\n"])


def generate_adversarial(seed, idx, pool):
    rng = random.Random(seed * 999983 + idx * 6151 + 31)
    # Cover every adversarial category systematically
    bucket = idx % 5
    if bucket == 0:
        # Targeted semantic/borrow/linearity/effect/comptime torture (possibly lightly mutated)
        base = ADVERSARIAL_TEMPLATES[idx // 5 % len(ADVERSARIAL_TEMPLATES)]
        if rng.random() < 0.5:
            return "targeted", base
        return "targeted_mut", _mutate_tokens(base, rng, edits=rng.randint(1, 2))
    if bucket == 1:
        # Mutate a real conformance/test case
        if pool:
            base = rng.choice(pool)
            return "case_mut", _mutate_tokens(base, rng, edits=rng.randint(1, 4))
    if bucket == 2:
        # Mutate a freshly generated valid structure-aware program
        base = StructureAwareGen(seed + 777, idx).program()
        return "gen_mut", _mutate_tokens(base, rng, edits=rng.randint(1, 4))
    if bucket == 3:
        # Parser & lexer stress
        return "parser_stress", _gen_parser_stress(rng)
    # Bucket 4: splice two programs + mutate
    if len(pool) >= 2:
        a = rng.choice(pool).splitlines()
        b = rng.choice(pool).splitlines()
        mid_a = rng.randint(0, len(a))
        mid_b = rng.randint(0, len(b))
        spliced = "\n".join(a[:mid_a] + b[mid_b:]) + "\n"
        return "splice_mut", _mutate_tokens(spliced, rng, edits=rng.randint(1, 3))
    return "parser_stress", _gen_parser_stress(rng)


# ---------------------------------------------------------------------------
# Finding persistence + automatic reduction
# ---------------------------------------------------------------------------

def save_finding(findings_dir, category, seed, idx, src, report_text, reduced_src=None):
    os.makedirs(findings_dir, exist_ok=True)
    safe_cat = re.sub(r"[^A-Za-z0-9_.-]+", "_", category)[:48]
    entry_dir = os.path.join(findings_dir, f"{safe_cat}_seed{seed}_idx{idx}")
    os.makedirs(entry_dir, exist_ok=True)
    orig_path = os.path.join(entry_dir, "original.glorious")
    with open(orig_path, "w") as f:
        f.write(src)
    with open(os.path.join(entry_dir, "report.txt"), "w") as f:
        f.write(report_text)
    red_path = None
    if reduced_src is not None:
        red_path = os.path.join(entry_dir, "reduced.glorious")
        with open(red_path, "w") as f:
            f.write(reduced_src)
    return entry_dir, orig_path, red_path


# ---------------------------------------------------------------------------
# Campaigns
# ---------------------------------------------------------------------------

def run_diff_campaign(rt, n, seed, workers, findings_dir, do_reduce=True, max_reduce=8):
    t0 = time.monotonic()
    srcs = [StructureAwareGen(seed, i).program() for i in range(n)]
    counts = {
        "total": n,
        "agreed": 0,
        "refused": 0,
        "check_crash": 0,
        "backend_fail": 0,
        "mismatch": 0,
    }
    findings = []

    def one(i):
        src = srcs[i]
        res = rt.eval_all_backends(src)
        return i, src, res

    with ThreadPoolExecutor(max_workers=workers) as ex:
        for i, src, res in ex.map(one, range(n)):
            if res.agreed:
                counts["agreed"] += 1
                continue
            fk = res.failure_kind
            if fk.startswith("check_crash"):
                counts["check_crash"] += 1
            elif fk == "check_fail":
                counts["refused"] += 1
            elif fk.startswith("backend_fail"):
                counts["backend_fail"] += 1
            else:
                counts["mismatch"] += 1
            findings.append((i, src, res))

    # Persist and optionally reduce findings (sequentially to avoid nested oversubscription)
    saved = []
    reduced_count = 0
    seen_kinds = {}
    for i, src, res in findings:
        report_lines = [
            f"seed={seed} idx={i} failure_kind={res.failure_kind}",
            f"check_rc={res.check_rc}",
        ]
        if res.check_err:
            report_lines.append("CHECK_ERR:\n" + res.check_err)
        for b in BACKENDS:
            if b in res.results:
                report_lines.append("\n" + res.results[b].summary())
        report_text = "\n".join(report_lines) + "\n"

        red_src = None
        seen_kinds[res.failure_kind] = seen_kinds.get(res.failure_kind, 0) + 1
        if do_reduce and reduced_count < max_reduce and seen_kinds[res.failure_kind] <= 2:
            reduced_count += 1
            target_kind = res.failure_kind

            def pred(cand):
                r2 = rt.eval_all_backends(cand)
                return (not r2.agreed) and (r2.failure_kind == target_kind)

            red_src = reducer.delta_reduce(
                src,
                pred,
                max_workers=min(workers, 4),
                require_main=True,
                max_line_evals=60,
                max_token_evals=50,
            )

        entry_dir, orig_p, red_p = save_finding(
            findings_dir, f"diff_{res.failure_kind}", seed, i, src, report_text, red_src
        )
        saved.append((i, res.failure_kind, entry_dir, orig_p, red_p))
        print(f"  [DIFF FINDING] idx={i} kind={res.failure_kind} saved={entry_dir}", flush=True)

    elapsed = time.monotonic() - t0
    counts["elapsed_s"] = round(elapsed, 2)
    counts["findings"] = saved
    print(
        f"[DIFF] {counts['agreed']}/{n} agreed across all 4 backends (LLVM/x86/C99/WASM) "
        f"| mismatch={counts['mismatch']} backend_fail={counts['backend_fail']} "
        f"refused={counts['refused']} check_crash={counts['check_crash']} "
        f"| seed={seed} elapsed={counts['elapsed_s']}s",
        flush=True,
    )
    return counts


def run_crash_campaign(rt, n, seed, workers, crash_timeout, findings_dir, do_reduce=True, max_reduce=8):
    t0 = time.monotonic()
    pool = _load_test_pool()
    inputs = [generate_adversarial(seed, i, pool) for i in range(n)]
    counts = {
        "total": n,
        "accepted": 0,
        "rejected": 0,
        "crash": 0,
        "hang": 0,
        "panic": 0,
    }
    findings = []

    def one(i):
        kind, src = inputs[i]
        rc, out, err = rt.eval_check_only(src, timeout=crash_timeout)
        bad, reason = reducer.is_crash_or_defect(rc, out, err)
        return i, kind, src, rc, out, err, bad, reason

    with ThreadPoolExecutor(max_workers=workers) as ex:
        for i, kind, src, rc, out, err, bad, reason in ex.map(one, range(n)):
            if not bad:
                if rc == 0:
                    counts["accepted"] += 1
                else:
                    counts["rejected"] += 1
                continue
            if reason == "timeout":
                counts["hang"] += 1
            elif reason.startswith("marker:"):
                counts["panic"] += 1
            else:
                counts["crash"] += 1
            findings.append((i, kind, src, rc, out, err, reason))

    saved = []
    reduced_count = 0
    seen_reasons = {}
    for i, kind, src, rc, out, err, reason in findings:
        report_text = (
            f"seed={seed} idx={i} generator={kind} reason={reason} rc={rc}\n"
            f"STDOUT:\n{out}\nSTDERR:\n{err}\n"
        )
        red_src = None
        seen_reasons[reason] = seen_reasons.get(reason, 0) + 1
        if do_reduce and reduced_count < max_reduce and seen_reasons[reason] <= 2:
            reduced_count += 1
            target_reason = reason

            def pred(cand):
                r2, o2, e2 = rt.eval_check_only(cand, timeout=crash_timeout)
                b2, rs2 = reducer.is_crash_or_defect(r2, o2, e2)
                return b2 and rs2 == target_reason

            red_src = reducer.delta_reduce(
                src,
                pred,
                max_workers=min(workers, 4),
                require_main=False,
                max_line_evals=60,
                max_token_evals=50,
            )

        entry_dir, orig_p, red_p = save_finding(
            findings_dir, f"crash_{reason}", seed, i, src, report_text, red_src
        )
        saved.append((i, kind, reason, entry_dir, orig_p, red_p))
        print(f"  [CRASH FINDING] idx={i} gen={kind} reason={reason} saved={entry_dir}", flush=True)

    elapsed = time.monotonic() - t0
    counts["elapsed_s"] = round(elapsed, 2)
    counts["findings"] = saved
    print(
        f"[CRASH] {counts['accepted'] + counts['rejected']}/{n} clean "
        f"(accepted={counts['accepted']}, rejected={counts['rejected']}) "
        f"| crash={counts['crash']} hang={counts['hang']} panic={counts['panic']} "
        f"| seed={seed} elapsed={counts['elapsed_s']}s",
        flush=True,
    )
    return counts


def main():
    ap = argparse.ArgumentParser(description="Glorious 4-backend differential & adversarial crash fuzzer.")
    sub = ap.add_subparsers(dest="mode", required=True)

    def add_common(p):
        p.add_argument("--seed", type=int, default=42, help="Deterministic RNG seed")
        p.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4), help="Parallel worker threads")
        p.add_argument("--compiler", default=None, help="Path to glorious2 compiler binary")
        p.add_argument("--library", default=os.environ.get("GLORIOUS_LIBRARY", os.path.join(ROOT, "library")))
        p.add_argument("--findings-dir", default="/tmp/fuzz-findings", help="Directory to save findings & reproducers")
        p.add_argument("--no-reduce", action="store_true", help="Disable automatic delta reduction of findings")
        p.add_argument("--max-reduce", type=int, default=8, help="Maximum findings to auto-reduce per campaign")

    p_diff = sub.add_parser("diff", help="Run 4-backend differential campaign on valid generated programs")
    add_common(p_diff)
    p_diff.add_argument("--n", type=int, default=150, help="Number of valid programs")
    p_diff.add_argument("--timeout", type=int, default=15, help="Per-invocation timeout in seconds")

    p_crash = sub.add_parser("crash", help="Run adversarial/mutated crash-fuzz campaign on `glorious2 check`")
    add_common(p_crash)
    p_crash.add_argument("--n", type=int, default=150, help="Number of adversarial inputs")
    p_crash.add_argument("--timeout", type=int, default=5, help="Per-check timeout in seconds")

    p_camp = sub.add_parser("campaign", help="Run both differential and adversarial crash campaigns")
    add_common(p_camp)
    p_camp.add_argument("--diff-n", type=int, default=150, help="Number of valid differential programs")
    p_camp.add_argument("--crash-n", type=int, default=150, help="Number of adversarial crash inputs")
    p_camp.add_argument("--diff-timeout", type=int, default=15, help="Per-backend timeout in seconds")
    p_camp.add_argument("--crash-timeout", type=int, default=5, help="Per-check crash timeout in seconds")

    args = ap.parse_args()
    compiler = reducer.find_glorious(args.compiler)
    if not os.access(compiler, os.X_OK):
        sys.stderr.write(f"error: compiler binary not executable: {compiler}\n")
        return 2

    diff_timeout = getattr(args, "diff_timeout", getattr(args, "timeout", 15))
    crash_timeout = getattr(args, "crash_timeout", getattr(args, "timeout", 5))
    do_reduce = not args.no_reduce

    print(f"Glorious Diff/Crash Fuzzer | compiler={compiler} | library={args.library} | workers={args.workers}", flush=True)

    failed = False
    with RuntimeEnv(compiler, args.library, timeout=diff_timeout) as rt:
        if args.mode in ("diff", "campaign"):
            n = args.n if args.mode == "diff" else args.diff_n
            dc = run_diff_campaign(rt, n, args.seed, args.workers, args.findings_dir, do_reduce, args.max_reduce)
            if dc["agreed"] != n:
                failed = True
        if args.mode in ("crash", "campaign"):
            n = args.n if args.mode == "crash" else args.crash_n
            cc = run_crash_campaign(rt, n, args.seed, args.workers, crash_timeout, args.findings_dir, do_reduce, args.max_reduce)
            if (cc["crash"] + cc["hang"] + cc["panic"]) > 0:
                failed = True

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
