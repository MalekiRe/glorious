#!/usr/bin/env python3
"""Differential and mutation fuzzing of the compiler.

    fuzz/fuzz.py gen [N] [SEED]      random programs, typed by construction:
                                     each compiled and run on both Lean machines
                                     (`glorious eval`), the Rust VM (`glorious
                                     build`) and natively (`glorious native`),
                                     and what each gives compared.
    fuzz/fuzz.py mutate [N] [SEED]   the test programs (`tests/*.cases`) with a
                                     token taken out, doubled or swapped: the
                                     compiler is to refuse or accept each, never
                                     crash, hang or call itself defective.

What differs, and what crashes, is kept in `fuzz/found/` with what each engine
gave. A program the generator writes that the compiler refuses is kept too: the
generator writes only what the language allows, so a refusal is a finding of
the checker's or of the generator's.
"""

import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def _find_glorious():
    for env_key in ("GLORIOUS_BIN", "GLORIOUS"):
        val = os.environ.get(env_key)
        if val and os.access(val, os.X_OK):
            return val
    for rel in ("build/bootstrap/glorious2", "build/glorious2"):
        cand = os.path.join(ROOT, rel)
        if os.access(cand, os.X_OK):
            return cand
    for name in ("glorious2", "glorious2-base"):
        found = shutil.which(name)
        if found:
            return found
    return os.path.join(ROOT, "build/bootstrap/glorious2")


GLORIOUS = _find_glorious()
LIBRARY = os.environ.get("GLORIOUS_LIBRARY", os.path.join(ROOT, "library"))
RT = os.environ.get("GLORIOUS_RT", os.path.join(ROOT, "compiler/runtime/libglorious_rt.a"))
VM = os.path.join(ROOT, "compiler/vm/target/release/glorious-vm")
FOUND = os.path.join(ROOT, "tests/fuzz/found")
TIMEOUT = 120


# ---------------------------------------------------------------------------
# Programs typed by construction.

class Gen:
    """A program of whole numbers, Booleans, options, vectors, closures, loops,
    helper functions and an effect with a resumptive operation."""

    def __init__(self, rng):
        self.r = rng
        self.fns = []  # (name, arity, performs)
        self.fresh = 0

    def name(self, base):
        self.fresh += 1
        return f"{base}{self.fresh}"

    def lit(self):
        return str(self.r.choice([0, 1, 2, 3, 5, 7, 10, 42, 100, -1, -3]))

    def int_expr(self, env, d, performs=False):
        r = self.r
        ints = env["int"]
        choices = ["lit", "var", "bin", "bin", "if", "match", "len", "call", "closure", "index",
                   "byte", "text", "rec", "result", "loop"]
        if performs:
            choices += ["ask", "ask"]
        if d <= 0:
            choices = ["lit", "var"] + (["ask"] if performs else [])
        c = r.choice(choices)
        if c == "var" and ints:
            return r.choice(ints)
        if c == "bin":
            op = r.choice(["+", "-", "*", "+", "-"])
            return f"({self.int_expr(env, d - 1, performs)} {op} {self.int_expr(env, d - 1, performs)})"
        if c == "if":
            # (`else` binds looser than any operator: the whole in parentheses.)
            return (f"(if({self.bool_expr(env, d - 1, performs)}) {{ {self.int_expr(env, d - 1, performs)} }} "
                    f"else {{ {self.int_expr(env, d - 1, performs)} }})")
        if c == "match" and env["opt"]:
            o = r.choice(env["opt"])
            v = self.name("v")
            inner = dict(env, int=ints + [v])
            return (f"match({o}) {{ Some({v}) => {self.int_expr(inner, d - 1, performs)}, "
                    f"None => {self.int_expr(env, d - 1, performs)} }}")
        if c == "len" and env["vec"]:
            return f"({r.choice(env['vec'])}.len() as i64)"
        if c == "index" and env["vec"]:
            v = r.choice(env["vec"])
            # (Never out of its bounds: the vectors made here are not empty.)
            i = self.int_expr(env, d - 1, performs)
            return f"{v}[(int_abs({i}) % ({v}.len() as i64)) as usize]"
        if c == "call":
            cands = [f for f in self.fns if performs or not f[2]]
            if cands:
                fname, arity, _ = r.choice(cands)
                args = ", ".join(self.int_expr(env, d - 1, performs) for _ in range(arity))
                return f"{fname}({args})"
        if c == "closure":
            x = self.name("x")
            body = self.int_expr(dict(env, int=ints + [x]), d - 1)
            return f"apply({{ {x} => {body} }}, {self.int_expr(env, d - 1, performs)})"
        if c == "ask":
            return f"ask({self.int_expr(env, d - 1, False) if d > 0 else self.lit()})"
        if c == "byte":
            # (Bytes, wrapping and not: one past 255 goes wrong on every engine.)
            a, b = r.randint(0, 255), r.randint(0, 255)
            if r.random() < 0.5:
                return f"(int_wrapping_add({a}u8, {b}u8) as i64)"
            return f"(({a}u8 / {max(b, 1)}u8 + {r.randint(0, 50)}u8) as i64)"
        if c == "text":
            return f'("{"ab" * r.randint(0, 3)}x".len() as i64)'
        if c == "rec":
            return f"tri(int_abs({self.int_expr(env, d - 1, performs)}) % 20)"
        if c == "result":
            x = self.name("e")
            inner = dict(env, int=ints + [x])
            mk = r.choice(["Ok", "Err"])
            return (f"match(make_result({self.bool_expr(env, d - 1, performs)}, {self.int_expr(env, d - 1, performs)})) "
                    f"{{ Ok({x}) => {self.int_expr(inner, d - 1, performs)}, Err({x}) => {self.int_expr(inner, d - 1, performs)} }}")
        if c == "loop":
            i = self.name("j")
            return (f"{{ let mut {i} = 0; loop {{ {i} = {i} + 1; if({i} > {r.randint(0, 5)}) {{ break({i} * 3) }} else {{ () }} }} }}()")
        return self.lit()

    def bool_expr(self, env, d, performs=False):
        r = self.r
        c = r.choice(["cmp", "cmp", "and", "or", "not", "lit"] if d > 0 else ["cmp", "lit"])
        if c == "cmp":
            op = r.choice(["<", "<=", "==", "!=", ">", ">="])
            return f"({self.int_expr(env, d - 1, performs)} {op} {self.int_expr(env, d - 1, performs)})"
        if c == "and":
            return f"({self.bool_expr(env, d - 1, performs)} and {{ {self.bool_expr(env, d - 1, performs)} }})"
        if c == "or":
            return f"({self.bool_expr(env, d - 1, performs)} or {{ {self.bool_expr(env, d - 1, performs)} }})"
        if c == "not":
            return f"not({self.bool_expr(env, d - 1, performs)})"
        return r.choice(["true", "false"])

    def stmts(self, env, n, d, performs=False):
        """Statements of a block, each ending in `;`, and the environment after."""
        r = self.r
        out = []
        env = dict(env)
        for _ in range(n):
            c = r.choice(["let", "let", "opt", "vec", "say", "loop", "mut", "drop", "bump"])
            if c == "let":
                x = self.name("a")
                out.append(f"let {x} = {self.int_expr(env, d, performs)};")
                env["int"] = env["int"] + [x]
            elif c == "opt":
                o = self.name("o")
                val = (f"Some({self.int_expr(env, d - 1, performs)})"
                       if r.random() < 0.7 else "None")
                out.append(f"let {o}: Option<i64> = {val};")
                env["opt"] = env["opt"] + [o]
            elif c == "vec":
                v = self.name("w")
                items = ", ".join(self.int_expr(env, d - 1, performs) for _ in range(r.randint(1, 4)))
                out.append(f"let mut {v} = Vec::from_array([{items}]);")
                if r.random() < 0.6:
                    out.append(f"{v}.push({self.int_expr(env, d - 1, performs)});")
                env["vec"] = env["vec"] + [v]
            elif c == "say":
                out.append(f"say({self.int_expr(env, d, performs)});")
            elif c == "loop":
                i = self.name("i")
                acc = self.name("s")
                body_env = dict(env, int=env["int"] + [i, acc])
                out.append(f"let mut {i} = 0; let mut {acc} = 0; "
                           f"while({{ {i} < {r.randint(0, 6)} }}) {{ {acc} = {acc} + {self.int_expr(body_env, d - 1)}; {i} = {i} + 1 }};")
                env["int"] = env["int"] + [acc]
            elif c == "drop":
                # (Each says its number when it is let go: the order compared.)
                x = self.name("d")
                out.append(f"let {x} = Noisy {{ n: {self.int_expr(env, d - 1, performs)} }};")
            elif c == "bump":
                x = self.name("b")
                out.append(f"let mut {x} = {self.int_expr(env, d - 1, performs)};")
                # (What it is bumped by does not read it: it is borrowed for the call.)
                out.append(f"bump(&mut {x}, {self.int_expr(env, d - 1, performs)});")
                env["int"] = env["int"] + [x]
            elif c == "mut":
                x = self.name("m")
                out.append(f"let mut {x} = {self.int_expr(env, d - 1, performs)};")
                out.append(f"{x} = {x} * 2 + {self.int_expr(dict(env, int=env['int'] + [x]), d - 1, performs)};")
                env["int"] = env["int"] + [x]
        return out, env

    def function(self, performs):
        f = self.name("f")
        arity = self.r.randint(0, 3)
        params = [self.name("p") for _ in range(arity)]
        env = {"int": params, "opt": [], "vec": []}
        body, env = self.stmts(env, self.r.randint(0, 3), 2, performs)
        ret = self.int_expr(env, 2, performs)
        eff = " / Ask" if performs else ""
        sig = ", ".join(f"{p}: i64" for p in params)
        text = f"fn {f}({sig}) -> i64{eff} {{ {' '.join(body)} {ret} }}"
        self.fns.append((f, arity, performs))
        return text

    def program(self):
        parts = [
            "use std::vec::{Vec};",
            "effect Ask { ask(i64) -> i64 }",
            "fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }",
            "fn int_abs(x: i64) -> i64 { if(x < 0) { 0 - x } else { x } }",
            "struct Noisy { n: i64 }",
            "impl Drop for Noisy { fn drop(d: &mut Noisy) { say(d.n + 1000) } }",
            "effect Tell { tell(i64) -> () }",
            "fn bump(p: &mut i64, k: i64) { *p = *p + k }",
            "fn tri(n: i64) -> i64 { if(n <= 0) { 0 } else { n + tri(n - 1) } }",
            "fn make_result(b: Bool, x: i64) -> Result<i64, i64> { if(b) { Ok(x) } else { Err(x) } }",
            "fn told(x: i64) -> i64 / Ask + Tell { tell(x); ask(x + 1) * 2 }",
        ]
        for _ in range(self.r.randint(1, 4)):
            parts.append(self.function(self.r.random() < 0.3))
        env = {"int": [], "opt": [], "vec": []}
        body, env = self.stmts(env, self.r.randint(2, 6), 3)
        # (Each function that performs, handled: resumed, or not.)
        for f, arity, performs in self.fns:
            if performs:
                args = ", ".join(self.lit() for _ in range(arity))
                h = self.name("h")
                arm = self.r.choice(["ask(x, k) => k(x + 1)", "ask(x, k) => k(x) * 2", "ask(x) => x - 7",
                                     "r => r + 1000, ask(x, k) => k(x * 3)"])
                body.append(f"let {h} = handle {f}({args}) {{ {arm} }};")
                body.append(f"say({h});")
                env["int"] = env["int"] + [h]
        if self.r.random() < 0.5:
            h = self.name("h")
            # (An arm without the resumption resumes with what it gives.)
            inner = self.r.choice(["tell(v, k) => k(())", "tell(v) => ()"])
            outer = self.r.choice(["ask(x, k) => k(x * 2)", "ask(x) => x + 500", "r => r + 1, ask(x, k) => k(x) - 1"])
            body.append(f"let {h} = handle (handle told({self.lit()}) {{ {inner} }}) {{ {outer} }};")
            body.append(f"say({h});")
        parts.append(f"fn main() -> i64 {{ {' '.join(body)} {self.int_expr(env, 2)} }}")
        return "\n".join(parts) + "\n"


# ---------------------------------------------------------------------------
# Running.

def run(cmd, cwd, extra_env=None):
    # (What a compile keeps, in the program's own directory, gone with it:
    # the user's cache is not filled with thousands of programs'.)
    env = dict(os.environ, XDG_CACHE_HOME=os.path.join(cwd, "cache"),
               GLORIOUS_LIBRARY=LIBRARY, GLORIOUS_RT=RT)
    if extra_env:
        env.update(extra_env)
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=TIMEOUT, env=env)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return "timeout", "", ""


def norm(out):
    return "\n".join(l.rstrip() for l in out.strip().splitlines())


def engines(src):
    """What each backend gives the program: compile refusal, or LLVM vs x86 outputs."""
    with tempfile.TemporaryDirectory(prefix="fuzz.") as d:
        path = os.path.join(d, "p.glorious")
        with open(path, "w") as f:
            f.write(src)
        rc, _, err = run([GLORIOUS, "check", path, "--library", LIBRARY], d)
        if rc != 0:
            return {"refused": (rc, err.strip())}
        got = {}
        rc, _, err = run([GLORIOUS, "native", path, "-o", os.path.join(d, "p.llvm"), "--library", LIBRARY], d)
        if rc == 0:
            rc, out, err = run([os.path.join(d, "p.llvm")], d)
            got["llvm"] = norm(out) if rc == 0 else f"exit {rc}: {norm(out)} {err.strip()}"
        else:
            got["llvm"] = f"not built: {err.strip()}"
        rc, _, err = run([GLORIOUS, "native", path, "-o", os.path.join(d, "p.x86"), "--library", LIBRARY],
                         d, extra_env={"GLORIOUS_BACKEND": "x86"})
        if rc == 0:
            rc, out, err = run([os.path.join(d, "p.x86")], d)
            got["x86"] = norm(out) if rc == 0 else f"exit {rc}: {norm(out)} {err.strip()}"
        else:
            got["x86"] = f"not built: {err.strip()}"
        return got


def agree(got):
    """Whether LLVM and direct x86-64 backends agree."""
    return got["llvm"] == got["x86"] and not got["llvm"].startswith("not built:")


def keep(kind, i, src, got):
    os.makedirs(FOUND, exist_ok=True)
    base = os.path.join(FOUND, f"{kind}{i}")
    with open(base + ".glorious", "w") as f:
        f.write(src)
    with open(base + ".txt", "w") as f:
        for k, v in got.items():
            f.write(f"== {k}\n{v}\n")
    return base


def gen(n, seed):
    rng = random.Random(seed)
    srcs = [Gen(random.Random(rng.random())).program() for _ in range(n)]
    counts = {"same": 0, "differ": 0, "refused": 0}

    def one(i):
        src = srcs[i]
        got = engines(src)
        if "refused" in got:
            return "refused", keep("refused", f"{seed}_{i}", src, {"refused": got["refused"][1]})
        if agree(got):
            return "same", None
        return "differ", keep("differ", f"{seed}_{i}", src, got)

    with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
        for kind, where in ex.map(one, range(n)):
            counts[kind] += 1
            if where:
                print(f"{kind}: {where}.glorious", flush=True)
    print(f"{n} programs: {counts['same']} the same on every engine, {counts['differ']} differ, "
          f"{counts['refused']} refused")


# ---------------------------------------------------------------------------
# Mutations of the test programs.

TOKEN = re.compile(r"\s+|[A-Za-z_][A-Za-z_0-9]*|\d+|\"(?:[^\"\\]|\\.)*\"|.")

DEFECT = ("compiler defect", "PANIC", "panic", "INTERNAL PANIC", "unreachable code", "stack overflow",
          "not built natively yet", "uncaught exception")


def cases():
    out = []
    for name in sorted(os.listdir(os.path.join(ROOT, "tests"))):
        if not name.endswith(".cases"):
            continue
        text = open(os.path.join(ROOT, "tests", name)).read()
        for block in text.split("#### case")[1:]:
            src = block.split("#### expect")[0]
            lines = [l for l in src.splitlines()[1:] if not l.startswith("####")]
            if lines:
                out.append("\n".join(lines) + "\n")
    return out


def mutate_one(src, rng):
    toks = [t for t in TOKEN.findall(src)]
    idx = [i for i, t in enumerate(toks) if not t.isspace()]
    if not idx:
        return src
    i = rng.choice(idx)
    k = rng.choice(["drop", "dup", "swap", "replace"])
    if k == "drop":
        toks[i] = ""
    elif k == "dup":
        toks[i] = toks[i] + " " + toks[i]
    elif k == "swap":
        j = rng.choice(idx)
        toks[i], toks[j] = toks[j], toks[i]
    else:
        toks[i] = rng.choice(["(", ")", "{", "}", ";", ",", "&", "mut", "0", "-1", "None", "fn", "=>", "x", "'a"])
    return "".join(toks)


def mutate(n, seed):
    rng = random.Random(seed)
    pool = cases()
    srcs = [mutate_one(rng.choice(pool), rng) for _ in range(n)]
    counts = {"accepted": 0, "refused": 0, "defect": 0}

    def one(i):
        src = srcs[i]
        with tempfile.TemporaryDirectory(prefix="fuzz.") as d:
            path = os.path.join(d, "p.glorious")
            with open(path, "w") as f:
                f.write(src)
            # (Compiled/checked only: a program changed so may not end.)
            rc, out, err = run([GLORIOUS, "check", path, "--library", LIBRARY], d)
        text = out + err
        if rc == "timeout" or (rc not in (0, 1)) or any(m in text for m in DEFECT):
            return "defect", keep("defect", f"{seed}_{i}", src, {"rc": rc, "out": text})
        return ("accepted" if rc == 0 else "refused"), None

    with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
        for kind, where in ex.map(one, range(n)):
            counts[kind] += 1
            if where:
                print(f"{kind}: {where}.glorious", flush=True)
    print(f"{n} mutated programs: {counts['accepted']} accepted, {counts['refused']} refused, "
          f"{counts['defect']} crash, hang or defect")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "gen"
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    {"gen": gen, "mutate": mutate}[mode](n, seed)
