#!/bin/sh
# The formatter (`tools/fmt`) on the files given, or else on the tests
# (`TESTS`, a directory of programs: /tmp/nat37 by default), `examples`,
# `packages/covey` and `library`: of each file, whether formatting keeps its tokens
# (comments too), whether formatting again changes nothing, its lines over
# 100 characters, and whether it was formatted already
# (`tools/fmt/fmtcheck.glorious`); then, of a sample of the programs with a
# `main` and no module files (`SAMPLE` of them, 300 by default), whether
# `glorious run` prints the same of the formatted program as of the
# original, and exits the same.
#
# The formatted files are written to `$OUT/formatted` (`OUT` a new
# directory by default; the checker, the formatter's program `fmtcheck`
# built by glorious-build (`tools/build/tool.sh`) there, is used again if it
# is there), the repository's own left as they are.
set -e
root=$(cd "$(dirname "$0")/../../.." && pwd)
G="$root/.lake/build/bin/glorious"

# (One program of the sample, run twice: `fmtcheck.sh --one OUT FILE`.)
if [ "$1" = "--one" ]; then
  out=$2; f=$3
  flat=$(printf '%s' "$f" | tr / %)
  a="$out/runs/$flat.a"; b="$out/runs/$flat.b"
  cd "$(dirname "$f")"
  { timeout 120 "$G" run "$f" 2>/dev/null && echo "exit 0" || echo "exit $?"; } > "$a"
  { timeout 120 "$G" run "$out/formatted/$flat" 2>/dev/null && echo "exit 0" || echo "exit $?"; } > "$b"
  if cmp -s "$a" "$b"; then echo "same $f"; else echo "DIFFERENT $f"; fi
  exit 0
fi

out=${OUT:-$(mktemp -d)}
sample=${SAMPLE:-300}
tests=${TESTS:-/tmp/nat37}
mkdir -p "$out/formatted" "$out/runs"
if [ ! -x "$out/fmtcheck" ]; then
  GLORIOUS=$G sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/fmt" fmtcheck "$out/fmtcheck" > /dev/null
fi
if [ $# -gt 0 ]; then
  # (Absolute, so that each program runs from its own directory.)
  for a in "$@"; do echo "$(cd "$(dirname "$a")" && pwd)/$(basename "$a")"; done > "$out/files"
else
  { ls "$tests"/*.glorious 2>/dev/null || true; find "$root/examples" "$root/packages/covey" "$root/library" -name '*.glorious' | sort; } > "$out/files"
fi
xargs "$out/fmtcheck" --out "$out/formatted" < "$out/files" > "$out/check.txt"
grep -v '^files ' "$out/check.txt" | grep -v 'same tokens, idempotent' || true
grep '^files ' "$out/check.txt"

# The sample: programs with `fn main` and no `mod name;` (a module in a file
# of its own would not be found beside the formatted copy); those of the
# repository first, then tests spread evenly over all of them.
xargs grep -l '^\(pub \)\?fn main' < "$out/files" | xargs grep -L '^ *\(pub \)\?mod [a-z_0-9]*;' > "$out/programs" || true
mine=$(grep -vc "^$tests/" "$out/programs" || true)
theirs=$(grep -c "^$tests/" "$out/programs" || true)
{ grep -v "^$tests/" "$out/programs" || true
  grep "^$tests/" "$out/programs" | awk -v n=$((sample - mine)) -v all="$theirs" 'n > 0 && int(NR * n / all) != int((NR - 1) * n / all)'
} | head -n "$sample" > "$out/sample"
xargs -P 4 -n 1 nice sh "$0" --one "$out" < "$out/sample" > "$out/runs.txt"
grep DIFFERENT "$out/runs.txt" || true
echo "runs: $(grep -c '^same' "$out/runs.txt" || true) the same, $(grep -c '^DIFFERENT' "$out/runs.txt" || true) different, of $(wc -l < "$out/sample"); outputs in $out"
