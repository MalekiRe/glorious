#!/usr/bin/env bash
# CI Gate: Prelude Purity, Visibility-Leak Prevention & Legacy Removal Hygiene
#
# Verifies:
#   1. All removed prelude relics (`when`, `for_n`, `for_range`, `for_n_rev`,
#      `for_n_break`, `str_cat`, `say`, `say_debug`, `try`, `ensure`, `opt_both`,
#      `loop_state`, `repeat_n`, `break_at`, `with_len`, `with_push`, `some_if`,
#      `option`, `print_parts`, `println_parts`, `eprintln_parts`, `fmt_cap`)
#      fail to compile.
#   2. Previously leaked internal prelude helpers (`dd_two_sum`, `bu_shl`,
#      `vec_quicksort`, `str_two_way`, `panic_push_bytes`, `whole_lt`,
#      `c_shape_rounded`, `VecParts`, `Dd`) and raw intrinsics (`mem_alloc`,
#      `mem_free`, `int_and`, `f64_add`, `ptr_read`, `atomic_load`, `futex_wait`,
#      `par_join`) fail to compile in user code (both bare and via `prelude::`).
#   3. Zero occurrences of `when(`, `for_n(`, `for_range(`, `for_n_rev(`,
#      `for_n_break(`, `str_cat(`, `say(`, `say_debug(` across `compiler/`,
#      `library/`, `packages/`, and `docs/site/`.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
G="${GLORIOUS:-${GLORIOUS2:-$ROOT/build/bootstrap/glorious2}}"
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/glorious-prelude-hygiene-XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

PASS=0
FAIL=0

expect_reject() {
    local name="$1"
    local code="$2"
    local f="$WORK/${name}.glorious"
    printf '%s\n' "$code" > "$f"
    local err
    if err=$(timeout 30s "$G" check "$f" --library "$LIB" 2>&1); then
        echo "FAIL [should reject]: $name (unexpectedly compiled!)" >&2
        FAIL=$((FAIL + 1))
    else
        PASS=$((PASS + 1))
    fi
}

echo "=== [1] Removed prelude relics must fail to compile ==="
expect_reject "removed_when"          'fn main() { when(true) { () } }'
expect_reject "removed_for_n"         'fn main() { for_n(3) { _ => () } }'
expect_reject "removed_for_range"     'fn main() { for_range(0, 3) { _ => () } }'
expect_reject "removed_for_n_rev"     'fn main() { for_n_rev(3) { _ => () } }'
expect_reject "removed_for_n_break"   'fn main() { for_n_break(3) { _ => break(()) } }'
expect_reject "removed_str_cat"       'fn main() { let _ = str_cat(("a", "b")); }'
expect_reject "removed_say"           'fn main() / Console { say("hi") }'
expect_reject "removed_say_debug"     'fn main() / Console { say_debug(1) }'
expect_reject "removed_try"           'fn f() -> Result<i64, i64> { let r: Result<i64, i64> = Ok(1); Ok(try(r, @f)) }'
expect_reject "removed_ensure"        'fn f() -> Result<i64, i64> { ensure(true, @f, fn() { 0 }); Ok(1) }'
expect_reject "removed_opt_both"      'fn main() { let _ = opt_both(Some(1), Some(2)); }'
expect_reject "removed_loop_state"    'fn main() { let _ = loop_state(0, fn(x: i64) { x }); }'
expect_reject "removed_repeat_n"      'fn main() { repeat_n(3, fn() { () }) }'
expect_reject "removed_break_at"      'fn main() -> i64 { break_at(1, @main) }'
expect_reject "removed_with_len"      'fn main() { let mut v: Vec<i64> = Vec::new(); with_len(&mut v) { _ => () } }'
expect_reject "removed_with_push"     'fn main() { let mut v: Vec<i64> = Vec::new(); with_push(&mut v, 1) { _ => () } }'
expect_reject "removed_some_if"       'fn main() { let _ = some_if(true, 1); }'
expect_reject "removed_option"        'fn main() { let r: Result<i64, i64> = Ok(1); let _ = option(r); }'
expect_reject "removed_print_parts"   'fn main() / Console { print_parts(("a", 1)) }'
expect_reject "removed_println_parts" 'fn main() / Console { println_parts(("a", 1)) }'
expect_reject "removed_eprintln_parts" 'fn main() / Console { eprintln_parts(("a", 1)) }'
expect_reject "removed_fmt_cap"       'fn main() { let _ = fmt_cap(16, ("a", 1)); }'
echo "  Passed $PASS relic-rejection checks"

echo "=== [2] Private prelude helpers & raw intrinsics must NOT leak globally ==="
BEFORE=$PASS
expect_reject "hidden_dd_two_sum"        'fn main() { let _ = dd_two_sum(1.0, 2.0); }'
expect_reject "hidden_bu_shl"            'fn main() { let mut v: Vec<u32> = Vec::new(); bu_shl(&mut v, 1usize); }'
expect_reject "hidden_vec_quicksort"     'fn main() { let mut v: Vec<i64> = Vec::new(); vec_quicksort(&mut v, 0usize, 0usize); }'
expect_reject "hidden_str_two_way"       'fn main() { let _ = str_two_way("a", "b", 0usize, 1usize, false); }'
expect_reject "hidden_panic_push_bytes"  'fn main() { let mut b = [0u8; 8]; let mut n = 0usize; panic_push_bytes(&mut b, &mut n, "hi"); }'
expect_reject "hidden_whole_lt"          'fn main() { let _ = whole_lt(1, 2); }'
expect_reject "hidden_c_shape_rounded"   'fn main() { let _ = c_shape_rounded(8, 8); }'
expect_reject "hidden_vec_parts_type"    'fn main() { let _: Option<VecParts<i64>> = None; }'
expect_reject "hidden_dd_type"           'fn main() { let _: Option<Dd> = None; }'
expect_reject "hidden_mem_alloc"         'fn main() { unsafe { let _ = mem_alloc(8usize, 8usize); } }'
expect_reject "hidden_mem_free"          'fn main() { unsafe { mem_free(0usize) } }'
expect_reject "hidden_int_and"           'fn main() { let _ = int_and(1, 2); }'
expect_reject "hidden_f64_add"           'fn main() { let _ = f64_add(0, 0); }'
expect_reject "hidden_ptr_read"          'fn main() { unsafe { let _: u8 = ptr_read(0usize, -8); } }'
expect_reject "hidden_atomic_load"       'fn main() { unsafe { let p: *const u64 = Ptr::from_addr(0usize); let _ = atomic_load(p, 0); } }'
expect_reject "hidden_futex_wait"        'fn main() { unsafe { let p: *const u32 = Ptr::from_addr(0usize); let _ = futex_wait(p, 0u32, 0); } }'
expect_reject "hidden_par_join"          'fn main() { unsafe { par_join(fn() -> i64 { 0 }, fn() -> i64 { 0 }) } }'
expect_reject "hidden_prelude_qual"      'use prelude::dd_two_sum; fn main() { let _ = dd_two_sum(1.0, 2.0); }'
expect_reject "hidden_prelude_internal"  'use prelude::__lib::mk_str_at; fn main() { unsafe { let _ = mk_str_at(0usize, 0usize); } }'
echo "  Passed $((PASS - BEFORE)) visibility-leak rejection checks"

echo "=== [3] Static hygiene scan across compiler/, library/, packages/, docs/site/ ==="
python3 - "$ROOT" << 'PYEOF'
import os, re, sys
root = sys.argv[1]
bad = []
pat = re.compile(r"(?<![.\w:])(when|for_n|for_range|for_n_rev|for_n_break|str_cat|say|say_debug)\s*\(")
for sub in ["compiler", "library", "packages", "docs/site"]:
    d = os.path.join(root, sub)
    if not os.path.isdir(d):
        continue
    for dp, dirs, files in os.walk(d):
        dirs[:] = [x for x in dirs if x not in (".git", "build", "target", "node_modules")]
        for fn in sorted(files):
            if not fn.endswith((".glorious", ".js", ".mjs", ".html")):
                continue
            p = os.path.join(dp, fn)
            rel = os.path.relpath(p, root)
            txt = open(p, errors="ignore").read()
            # Strip comments and string literals
            cleaned = re.sub(r"//.*", "", txt)
            cleaned = re.sub(r'"(?:\\.|[^"\\])*"', '""', cleaned)
            for m in pat.finditer(cleaned):
                # Ignore `fn when(` method declarations (e.g., ECS History::when)
                before = cleaned[max(0, m.start() - 12):m.start()].rstrip()
                if before.endswith("fn") or before.endswith("pub fn"):
                    continue
                line = cleaned.count("\n", 0, m.start()) + 1
                bad.append(f"{rel}:{line}: {m.group(1)}(")

if bad:
    print(f"FAIL: found {len(bad)} forbidden legacy calls:", file=sys.stderr)
    for b in bad[:30]:
        print("  ", b, file=sys.stderr)
    sys.exit(1)
print("  Static scan clean: 0 occurrences across compiler/, library/, packages/, docs/site/")
PYEOF

if [ "$FAIL" -ne 0 ]; then
    echo "PRELUDE HYGIENE FAILED ($FAIL failures, $PASS passed)" >&2
    exit 1
fi
echo "=== PRELUDE HYGIENE OK ($PASS compile-fail checks + static scan clean) ==="
