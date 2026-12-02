#!/usr/bin/env python3
"""Shrink a program while the compiler still says what it says of it.

    fuzz/reduce.py FILE TEXT      the smallest program found, by taking out
                                  runs of tokens, of which compiling it still
                                  says TEXT, and that still has its `main`; on
                                  standard output.
"""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GLORIOUS = os.path.join(ROOT, ".lake/build/bin/glorious")
TOKEN = re.compile(r"\s+|[A-Za-z_][A-Za-z_0-9]*|\d+|\"(?:[^\"\\]|\\.)*\"|.")


def says(src, text):
    if "fn main()" not in src:
        return False
    with tempfile.TemporaryDirectory(prefix="reduce.") as d:
        path = os.path.join(d, "p.glorious")
        with open(path, "w") as f:
            f.write(src)
        try:
            p = subprocess.run([GLORIOUS, "build", path, os.path.join(d, "p.gbc")], capture_output=True,
                               text=True, timeout=20, env=dict(os.environ, XDG_CACHE_HOME=os.path.join(d, "cache")))
        except subprocess.TimeoutExpired:
            return text == "timeout"
        return text in p.stdout + p.stderr


def reduce(src, text):
    toks = TOKEN.findall(src)
    assert says(src, text), "the program does not say it"
    n = 2
    while len(toks) >= 2:
        size = max(1, len(toks) // n)
        cut = False
        # (Every run of this size taken out, tried side by side; the first
        # that still says it kept.)
        tries = [toks[:start] + toks[start + size:] for start in range(0, len(toks), size)]
        with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
            found = list(ex.map(lambda t: says("".join(t), text), tries))
        if True in found:
            toks = tries[found.index(True)]
            n = max(n - 1, 2)
            cut = True
        if not cut:
            if size == 1:
                break
            n = min(n * 2, len(toks))
    return "".join(toks)


if __name__ == "__main__":
    print(reduce(open(sys.argv[1]).read(), sys.argv[2]))
