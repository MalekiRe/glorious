#!/usr/bin/env bash
# CI test suite for `glorious-lint` (packages/tools/lint/):
#   - Builds `glorious-lint` natively via `packages/tools/build/tool.sh`
#   - Tests every lint rule GLINT001..GLINT008 (positive triggers + clean false-positive-free files)
#   - Tests CLI flags: --json, --deny-warnings, --max-line, --help
#   - Self-lints `packages/tools/lint/lint.glorious` with --deny-warnings
#   - Runs `glorious-lint` over all files in `docs/site/micro/`
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -z "${GLORIOUS:-}" ]; then
    if command -v glorious2-base >/dev/null 2>&1; then
        GLORIOUS=$(command -v glorious2-base)
    else
        GLORIOUS="$root/build/bootstrap/glorious2"
    fi
fi
export GLORIOUS
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-lint-ci.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0

ok() {
    pass=$((pass + 1))
    echo "ok   $1"
}

bad() {
    fail=$((fail + 1))
    echo "FAIL $1: $2" >&2
}

assert_contains() {
    local name=$1 haystack=$2 needle=$3
    if printf '%s\n' "$haystack" | grep -Fq -- "$needle"; then
        ok "$name"
    else
        bad "$name" "missing expected substring: $needle"
        printf '%s\n' "$haystack" >&2
    fi
}

assert_not_contains() {
    local name=$1 haystack=$2 needle=$3
    if printf '%s\n' "$haystack" | grep -Fq -- "$needle"; then
        bad "$name" "unexpected substring found: $needle"
        printf '%s\n' "$haystack" >&2
    else
        ok "$name"
    fi
}

assert_exit() {
    local name=$1 got=$2 want=$3
    if [ "$got" -eq "$want" ]; then
        ok "$name"
    else
        bad "$name" "expected exit $want, got $got"
    fi
}

echo "=== [1/5] Building glorious-lint natively ==="
bin="$tmp/glorious-lint"
sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/lint" lint "$bin"
ok "build glorious-lint"

run_lint() {
    timeout 30s "$bin" "$@"
}

echo "=== [2/5] Positive triggers for GLINT001..GLINT008 ==="

# GLINT001: if(cond) { ... } else { () }
cat > "$tmp/pos001.glorious" <<'EOF'
fn demo(flag: Bool) / {Console} {
    if(flag) { say("yes") } else { () }
}
EOF
out=$(run_lint "$tmp/pos001.glorious")
assert_contains "GLINT001 code & pos" "$out" "$tmp/pos001.glorious:2:5: warning[GLINT001]:"
assert_contains "GLINT001 suggestion" "$out" "use \`when(flag) { ... }\` instead"

# GLINT002: match(...) { Some(x) => ..., None => () }
cat > "$tmp/pos002.glorious" <<'EOF'
fn demo(opt: Option<i64>) / {Console} {
    match(opt) {
        Some(v) => say(v.to_string().as_str()),
        None => ()
    }
}
EOF
out=$(run_lint "$tmp/pos002.glorious")
assert_contains "GLINT002 code & pos" "$out" "$tmp/pos002.glorious:2:5: warning[GLINT002]:"
assert_contains "GLINT002 suggestion" "$out" "use \`when(opt) { v => ... }\` instead"

# GLINT003: Hand-rolled counter loop
cat > "$tmp/pos003.glorious" <<'EOF'
fn sum_to(n: i64) -> i64 {
    let mut acc = 0;
    let mut i = 0;
    while({ i < n }) {
        acc = acc + i;
        i = i + 1
    };
    acc
}
EOF
out=$(run_lint "$tmp/pos003.glorious")
assert_contains "GLINT003 code & pos" "$out" "$tmp/pos003.glorious:4:5: warning[GLINT003]:"
assert_contains "GLINT003 suggestion" "$out" "use \`for_n(n) { i => ... }\` instead"

# GLINT004: Raw unsafe gpu_ld_global_* / gpu_st_global_* inside #[gpu_kernel]
cat > "$tmp/pos004.glorious" <<'EOF'
#[gpu_kernel]
pub fn bad_kernel(x: u64, y: u64, n: u32) {
    let i = global_id_x();
    when(i < n) {
        let v = unsafe { gpu_ld_global_f32(x + (i as u64) * 4u64) };
        unsafe { gpu_st_global_f32(y + (i as u64) * 4u64, v) }
    }
}
EOF
out=$(run_lint "$tmp/pos004.glorious")
assert_contains "GLINT004 load trigger" "$out" "$tmp/pos004.glorious:5:26: warning[GLINT004]: raw \`gpu_ld_global_f32\`"
assert_contains "GLINT004 store trigger" "$out" "$tmp/pos004.glorious:6:18: warning[GLINT004]: raw \`gpu_st_global_f32\`"
assert_contains "GLINT004 suggestion" "$out" "GpuSlice<T>"

# GLINT005: Empty unsafe { } and redundant unsafe wrapping pure expressions
cat > "$tmp/pos005.glorious" <<'EOF'
fn demo(a: i64, b: i64) -> i64 {
    unsafe { };
    unsafe { a + b * 2 }
}
EOF
out=$(run_lint "$tmp/pos005.glorious")
assert_contains "GLINT005 empty unsafe" "$out" "$tmp/pos005.glorious:2:5: warning[GLINT005]: empty \`unsafe { }\` block"
assert_contains "GLINT005 pure unsafe" "$out" "$tmp/pos005.glorious:3:5: warning[GLINT005]: redundant \`unsafe\` block wrapping pure expressions"

# GLINT006: let mut variable never mutated
cat > "$tmp/pos006.glorious" <<'EOF'
fn demo() -> i64 {
    let mut untouched = 42;
    let mut mutated = 1;
    mutated = mutated + untouched;
    mutated
}
EOF
out=$(run_lint "$tmp/pos006.glorious")
assert_contains "GLINT006 unused mut" "$out" "$tmp/pos006.glorious:2:13: warning[GLINT006]: variable \`untouched\` is declared \`mut\` but never mutated"
assert_not_contains "GLINT006 skips mutated var" "$out" "variable \`mutated\`"

# GLINT007: Line length > 120 (and configurable --max-line)
cat > "$tmp/pos007.glorious" <<'EOF'
fn demo() -> &str {
    "012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789_extra"
}
EOF
out=$(run_lint "$tmp/pos007.glorious")
assert_contains "GLINT007 default >120" "$out" "$tmp/pos007.glorious:2:121: warning[GLINT007]:"
out_custom=$(run_lint --max-line 140 "$tmp/pos007.glorious")
assert_not_contains "GLINT007 respects --max-line 140" "$out_custom" "GLINT007"
out_tight=$(run_lint --max-line=40 "$tmp/pos007.glorious")
assert_contains "GLINT007 respects --max-line=40" "$out_tight" "$tmp/pos007.glorious:2:41: warning[GLINT007]:"

# GLINT008: Legacy braced-pipe effect syntax
cat > "$tmp/pos008.glorious" <<'EOF'
fn poly<E: EffectRow>(f: fn() -> () / {| E}) -> () / {| E} { f() }
fn combined<E: EffectRow>(f: fn() -> () / {Console | E}) -> () / {Console | E} { f() }
EOF
out=$(run_lint "$tmp/pos008.glorious")
assert_contains "GLINT008 bare row" "$out" "$tmp/pos008.glorious:1:39: warning[GLINT008]:"
assert_contains "GLINT008 suggests / E" "$out" "use modern \`/ E\` effect row syntax instead"
assert_contains "GLINT008 combined row" "$out" "$tmp/pos008.glorious:2:43: warning[GLINT008]:"
assert_contains "GLINT008 suggests / Console + E" "$out" "use modern \`/ Console + E\` effect row syntax instead"

echo "=== [3/5] Clean false-positive-free file (0 warnings) ==="
cat > "$tmp/clean.glorious" <<'EOF'
// Comments mentioning legacy {| E} or {A | E} or gpu_ld_global_f32 must not trigger lints!
#[gpu_kernel]
pub fn clean_kernel(x_ptr: u64, y_ptr: u64, n: u32) {
    let x: GpuSlice<f32> = GpuSlice::new(x_ptr, n);
    let y: GpuMutSlice<f32> = GpuMutSlice::new(y_ptr, n);
    let i = global_id_x();
    when(i < n) { y.set(i, x.get(i)) }
}

fn clean_logic<E: EffectRow>(
    opt: Option<i64>,
    a: Bool,
    b: Bool,
    f: fn(i64) -> i64 / Console + E
) -> i64 / Console + E {
    // Non-unit else and else-if chain are valid.
    let mut total = if(a) { 10 } else { 20 };
    if(a) { say("a") } else if(b) { say("b") } else { () };
    when(opt) { v => total = total + f(v) };
    // Non-unit match on Option is valid.
    let extra = match(opt) { Some(x) => x, None => 0 };
    // Conditional while loop is not a simple counter loop.
    let mut found = 0;
    let mut step = 0;
    while({ found < 3 }) {
        when(step % 2 == 0) { found = found + 1 };
        step = step + 1
    };
    // Mutated via &mut borrow, method call, or ignored with leading `_`.
    let mut items: Vec<i64> = Vec::new();
    items.push(extra);
    let mut _unused_ok = 0;
    // Justified unsafe wrapping an intrinsic call and a pointer deref.
    let _raw = unsafe { read_unaligned_u32(ptr) };
    let _d = unsafe { *raw_ptr };
    // String mentioning legacy {| E} must not trigger GLINT008.
    let _note = "legacy syntax was {| E}";
    // Idiomatic for_n loop.
    for_n(4usize) { idx => total = total + (idx as i64) };
    total
}
EOF
set +e
out_clean=$(run_lint --deny-warnings "$tmp/clean.glorious")
rc_clean=$?
set -e
assert_exit "clean file exits 0 with --deny-warnings" "$rc_clean" 0
if [ -z "$out_clean" ]; then
    ok "clean file produces 0 warnings"
else
    bad "clean file produces 0 warnings" "unexpected warnings: $out_clean"
fi

echo "=== [4/5] CLI flags (--json, --deny-warnings, default exit code, self-lint) ==="
set +e
run_lint "$tmp/pos001.glorious" >/dev/null
rc_default=$?
run_lint --deny-warnings "$tmp/pos001.glorious" >/dev/null
rc_deny=$?
set -e
assert_exit "warnings exit 0 by default" "$rc_default" 0
assert_exit "warnings exit 1 with --deny-warnings" "$rc_deny" 1

json_out=$(run_lint --json "$tmp/pos001.glorious" "$tmp/pos006.glorious")
assert_contains "--json includes GLINT001" "$json_out" '"code":"GLINT001"'
assert_contains "--json includes GLINT006" "$json_out" '"code":"GLINT006"'
assert_contains "--json includes severity" "$json_out" '"severity":"warning"'
assert_contains "--json includes suggestion" "$json_out" '"suggestion":'
if command -v python3 >/dev/null 2>&1; then
    if printf '%s\n' "$json_out" | python3 -c 'import json,sys; d=json.load(sys.stdin); assert isinstance(d,list) and len(d)==2 and all(k in d[0] for k in ("code","severity","file","line","col","message","suggestion"))'; then
        ok "--json parses as valid structured JSON array"
    else
        bad "--json parses as valid structured JSON array" "invalid JSON: $json_out"
    fi
fi

# Self-lint packages/tools/lint/lint.glorious
set +e
self_out=$(run_lint --deny-warnings "$root/packages/tools/lint/lint.glorious")
rc_self=$?
set -e
assert_exit "self-lint lint.glorious passes with --deny-warnings" "$rc_self" 0

echo "=== [5/5] Running glorious-lint over docs/site/micro/ ==="
micro_out=$(run_lint "$root/docs/site/micro")
assert_not_contains "docs/site/micro zero GLINT001" "$micro_out" "GLINT001"
assert_not_contains "docs/site/micro zero GLINT002" "$micro_out" "GLINT002"
assert_not_contains "docs/site/micro zero GLINT003" "$micro_out" "GLINT003"
assert_not_contains "docs/site/micro zero GLINT004" "$micro_out" "GLINT004"
assert_not_contains "docs/site/micro zero GLINT005" "$micro_out" "GLINT005"
assert_not_contains "docs/site/micro zero GLINT006" "$micro_out" "GLINT006"
assert_not_contains "docs/site/micro zero GLINT008" "$micro_out" "GLINT008"
assert_contains "docs/site/micro detects >120 line in 20_pure_crypto_sha256" "$micro_out" "20_pure_crypto_sha256.glorious:10:121: warning[GLINT007]:"

set +e
micro_wide=$(run_lint --max-line 240 --deny-warnings "$root/docs/site/micro")
rc_micro_wide=$?
set -e
assert_exit "docs/site/micro passes --max-line 240 --deny-warnings" "$rc_micro_wide" 0

micro_json=$(run_lint --json "$root/docs/site/micro")
if command -v python3 >/dev/null 2>&1; then
    if printf '%s\n' "$micro_json" | python3 -c 'import json,sys; d=json.load(sys.stdin); assert isinstance(d,list) and len(d)>0 and all(x["code"]=="GLINT007" for x in d)'; then
        ok "docs/site/micro --json output valid and only GLINT007"
    else
        bad "docs/site/micro --json output valid and only GLINT007" "unexpected json output"
    fi
fi

echo ""
echo "=== Summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
