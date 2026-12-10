#!/usr/bin/env python3
"""Automatic delta-debugging reproducer reducer for Glorious compiler fuzzing.

Supports three modes:
  1. Legacy text mode (default):
       reduce.py FILE TEXT
     Shrinks FILE while `glorious2 check` still mentions TEXT.

  2. Crash / panic / hang mode:
       reduce.py --crash FILE [--timeout 5] [--compiler PATH]
     Shrinks FILE while `glorious2 check` still crashes (signal / rc not in {0,1}),
     hangs (exceeds timeout), or prints an internal compiler panic/defect marker.

  3. Cross-backend differential mode:
       reduce.py --diff FILE [--timeout 15] [--compiler PATH]
     Shrinks FILE while the 4-backend differential harness (LLVM vs x86-64 vs C99 vs WASM)
     still disagrees or fails on a backend.

Also exposes `delta_reduce(src, predicate)` and `is_crash_or_defect(...)` for direct
import by `tests/fuzz/diff_fuzz.py`.
"""

import argparse
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TOKEN = re.compile(r"\s+|[A-Za-z_][A-Za-z_0-9]*|\d+|\"(?:[^\"\\]|\\.)*\"|.")

DEFECT_MARKERS = (
    "compiler defect",
    "INTERNAL PANIC",
    "PANIC",
    "panic:",
    "panicked at",
    "unreachable code",
    "stack overflow",
    "not built natively yet",
    "uncaught exception",
    "Assertion failed",
    "Segmentation fault",
    "segmentation fault",
    "Abort trap",
    "AddressSanitizer",
    "UndefinedBehaviorSanitizer",
)


def _no_core_preexec():
    try:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    except Exception:
        pass


def find_glorious(explicit=None):
    if explicit and os.access(explicit, os.X_OK):
        return explicit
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
    home_base = os.path.expanduser("~/.local/bin/glorious2-base")
    if os.access(home_base, os.X_OK):
        return home_base
    return os.path.join(ROOT, "build/bootstrap/glorious2")


def is_crash_or_defect(rc, out, err):
    """Return (is_defect: bool, reason: str)."""
    if rc == "timeout":
        return True, "timeout"
    if isinstance(rc, int) and rc not in (0, 1):
        return True, f"exit_code_{rc}"
    text = (out or "") + "\n" + (err or "")
    for marker in DEFECT_MARKERS:
        if marker in text:
            return True, f"marker:{marker}"
    return False, ""


def run_check(src, compiler, library, timeout=5, cache_dir=None):
    with tempfile.TemporaryDirectory(prefix="reduce.") as d:
        path = os.path.join(d, "p.glorious")
        with open(path, "w") as f:
            f.write(src)
        cdir = cache_dir if cache_dir else os.path.join(d, "cache")
        env = dict(
            os.environ,
            XDG_CACHE_HOME=cdir,
            GLORIOUS_CACHE_DIR=cdir,
            GLORIOUS_LIBRARY=library,
        )
        try:
            p = subprocess.run(
                [compiler, "check", path, "--library", library],
                cwd=d,
                capture_output=True,
                text=True,
                timeout=timeout,
                env=env,
                preexec_fn=_no_core_preexec,
            )
            return p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired:
            return "timeout", "", ""


def _ddmin(items, joiner, predicate, max_workers=4, max_evals=120):
    """Parallel ddmin over an arbitrary sequence of items (lines or tokens)."""
    evals = 0
    n = 2
    cur = list(items)
    while len(cur) >= 2 and evals < max_evals:
        size = max(1, len(cur) // n)
        tries = [cur[:start] + cur[start + size :] for start in range(0, len(cur), size)]
        # Deduplicate while preserving order
        seen = set()
        uniq = []
        for t in tries:
            s = joiner.join(t)
            if s not in seen:
                seen.add(s)
                uniq.append((t, s))
        if not uniq:
            break
        batch = uniq[: max(1, max_evals - evals)]
        evals += len(batch)
        if max_workers > 1 and len(batch) > 1:
            with ThreadPoolExecutor(max_workers=min(max_workers, len(batch))) as ex:
                results = list(ex.map(lambda pair: predicate(pair[1]), batch))
        else:
            results = [predicate(pair[1]) for pair in batch]
        if True in results:
            cur = batch[results.index(True)][0]
            n = max(n - 1, 2)
        else:
            if size == 1:
                break
            n = min(n * 2, len(cur))
    return joiner.join(cur)


def delta_reduce(src, predicate, max_workers=4, require_main=False, max_line_evals=120, max_token_evals=120):
    """Two-phase delta reduction: line-level ddmin followed by token-level ddmin."""
    def checked(cand):
        if not cand.strip():
            return False
        if require_main and "fn main(" not in cand:
            return False
        return predicate(cand)

    if not checked(src):
        return src

    # Phase 1: line-level reduction (fast removal of unused helpers & statements)
    lines = src.splitlines(keepends=True)
    if len(lines) >= 2:
        src = _ddmin(lines, "", checked, max_workers=max_workers, max_evals=max_line_evals)

    # Phase 2: token-level reduction (fine-grained shrinking)
    toks = TOKEN.findall(src)
    if len(toks) >= 2 and len(toks) <= 800:
        src = _ddmin(toks, "", checked, max_workers=max_workers, max_evals=max_token_evals)

    return src


def says(src, text, compiler=None, library=None, timeout=15):
    if "fn main(" not in src:
        return False
    comp = compiler or find_glorious()
    lib = library or os.environ.get("GLORIOUS_LIBRARY", os.path.join(ROOT, "library"))
    rc, out, err = run_check(src, comp, lib, timeout=timeout)
    if rc == "timeout":
        return text == "timeout"
    return text in (out + err)


def reduce_text(src, text, compiler=None, library=None, timeout=15, max_workers=4):
    comp = compiler or find_glorious()
    lib = library or os.environ.get("GLORIOUS_LIBRARY", os.path.join(ROOT, "library"))
    assert says(src, text, comp, lib, timeout), "the program does not reproduce the target text"
    return delta_reduce(
        src,
        lambda cand: says(cand, text, comp, lib, timeout),
        max_workers=max_workers,
        require_main=True,
    )


def reduce_crash(src, compiler=None, library=None, timeout=5, expected_reason=None, max_workers=4):
    comp = compiler or find_glorious()
    lib = library or os.environ.get("GLORIOUS_LIBRARY", os.path.join(ROOT, "library"))

    def pred(cand):
        rc, out, err = run_check(cand, comp, lib, timeout=timeout)
        bad, reason = is_crash_or_defect(rc, out, err)
        if not bad:
            return False
        if expected_reason and reason != expected_reason:
            return False
        return True

    if not pred(src):
        return src
    return delta_reduce(src, pred, max_workers=max_workers, require_main=False, max_line_evals=80, max_token_evals=80)


def reduce(src, text):
    """Legacy API preserved for backwards compatibility."""
    return reduce_text(src, text)


def main():
    # Support legacy invocation: reduce.py FILE TEXT
    if len(sys.argv) == 3 and not sys.argv[1].startswith("-"):
        src = open(sys.argv[1]).read()
        print(reduce_text(src, sys.argv[2]), end="")
        return 0

    ap = argparse.ArgumentParser(description="Delta-debug reproducer reducer for Glorious.")
    ap.add_argument("file", help="Path to failing .glorious source file")
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--text", help="Shrink while `glorious2 check` output contains TEXT")
    mode.add_argument("--crash", action="store_true", help="Shrink while `glorious2 check` crashes/hangs/panics")
    mode.add_argument("--diff", action="store_true", help="Shrink while 4-backend differential check fails")
    ap.add_argument("--compiler", default=None, help="Path to glorious2 binary")
    ap.add_argument("--library", default=os.environ.get("GLORIOUS_LIBRARY", os.path.join(ROOT, "library")))
    ap.add_argument("--timeout", type=int, default=None, help="Per-invocation timeout in seconds")
    ap.add_argument("--workers", type=int, default=4, help="Parallel reduction workers")
    ap.add_argument("-o", "--output", default=None, help="Write reduced source to file (default: stdout)")
    args = ap.parse_args()

    src = open(args.file).read()
    comp = find_glorious(args.compiler)

    if args.text is not None:
        reduced = reduce_text(src, args.text, comp, args.library, timeout=args.timeout or 15, max_workers=args.workers)
    elif args.crash:
        t = args.timeout or 5
        rc, out, err = run_check(src, comp, args.library, timeout=t)
        bad, reason = is_crash_or_defect(rc, out, err)
        if not bad:
            sys.stderr.write("reduce.py: input does not reproduce a crash/hang/defect\n")
            return 2
        reduced = reduce_crash(src, comp, args.library, timeout=t, expected_reason=reason, max_workers=args.workers)
    else:
        # Import diff_fuzz lazily to share RuntimeEnv
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import diff_fuzz

        t = args.timeout or 15
        with diff_fuzz.RuntimeEnv(comp, args.library, timeout=t) as rt:
            orig = rt.eval_all_backends(src)
            if orig.agreed:
                sys.stderr.write("reduce.py: input agrees across all 4 backends\n")
                return 2
            orig_kind = orig.failure_kind

            def diff_pred(cand):
                res = rt.eval_all_backends(cand)
                return (not res.agreed) and (res.failure_kind == orig_kind)

            reduced = delta_reduce(
                src,
                diff_pred,
                max_workers=min(args.workers, 4),
                require_main=True,
                max_line_evals=80,
                max_token_evals=60,
            )

    if args.output:
        with open(args.output, "w") as f:
            f.write(reduced)
    else:
        sys.stdout.write(reduced)
    return 0


if __name__ == "__main__":
    sys.exit(main())
