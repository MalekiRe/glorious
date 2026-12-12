#!/usr/bin/env bash
# CI test suite for `glorious-lint` (packages/tools/lint/):
#   - Builds `glorious-lint` natively via `packages/tools/build/tool.sh`
#   - Tests every lint rule GLINT001..GLINT014 (positive triggers + clean false-positive-free files)
#   - Tests CLI flags: --json, --deny-warnings, --max-line, --allow, --help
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

echo "=== [2/5] Positive triggers for GLINT001..GLINT014 ==="

# GLINT001: if(cond) { ... } else { () }
cat > "$tmp/pos001.glorious" <<'EOF'
fn demo(flag: Bool) / {Console} {
    if(flag) { println("yes") } else { () }
}
EOF
out=$(run_lint "$tmp/pos001.glorious")
assert_contains "GLINT001 code & pos" "$out" "$tmp/pos001.glorious:2:5: warning[GLINT001]:"
assert_contains "GLINT001 suggestion" "$out" "use \`if(flag) { ... };\` instead"

# GLINT002: match(...) { Some(x) => ..., None => () }
cat > "$tmp/pos002.glorious" <<'EOF'
fn demo(opt: Option<i64>) / {Console} {
    match(opt) {
        Some(v) => println(v.to_string().as_str()),
        None => ()
    }
}
EOF
out=$(run_lint "$tmp/pos002.glorious")
assert_contains "GLINT002 code & pos" "$out" "$tmp/pos002.glorious:2:5: warning[GLINT002]:"
assert_contains "GLINT002 suggestion" "$out" "use \`if(opt) { v => ... };\` instead"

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
assert_contains "GLINT003 suggestion" "$out" "use \`for(0..n) { i => ... }\` instead"

# GLINT003 also detects compound-assignment counter loops (`i += 1`)
cat > "$tmp/pos003_plus_eq.glorious" <<'EOF'
fn sum_to_pe(n: i64) -> i64 {
    let mut acc = 0;
    let mut i = 0;
    while({ i < n }) {
        acc += i;
        i += 1
    };
    acc
}
EOF
out_pe=$(run_lint "$tmp/pos003_plus_eq.glorious")
assert_contains "GLINT003 compound-assign += 1" "$out_pe" "$tmp/pos003_plus_eq.glorious:4:5: warning[GLINT003]:"
assert_contains "GLINT003 compound-assign suggestion" "$out_pe" "use \`for(0..n) { i => ... }\` instead"

# GLINT004: Raw unsafe gpu_ld_global_* / gpu_st_global_* inside #[gpu_kernel]
cat > "$tmp/pos004.glorious" <<'EOF'
#[gpu_kernel]
pub fn bad_kernel(x: u64, y: u64, n: u32) {
    let i = global_id_x();
    if(i < n) {
        let v = unsafe { gpu_ld_global_f32(x + (i as u64) * 4u64) };
        unsafe { gpu_st_global_f32(y + (i as u64) * 4u64, v) }
    };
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

# GLINT007: Line length > 120 (and configurable --max-line; indivisible single string literals exempt)
cat > "$tmp/pos007.glorious" <<'EOF'
fn demo(a: i64) -> i64 {
    let long_expr_result = a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a + a;
    long_expr_result
}
EOF
out=$(run_lint "$tmp/pos007.glorious")
assert_contains "GLINT007 default >120" "$out" "$tmp/pos007.glorious:2:121: warning[GLINT007]:"
out_custom=$(run_lint --max-line 140 "$tmp/pos007.glorious")
assert_not_contains "GLINT007 respects --max-line 140" "$out_custom" "GLINT007"
out_tight=$(run_lint --max-line=40 "$tmp/pos007.glorious")
assert_contains "GLINT007 respects --max-line=40" "$out_tight" "$tmp/pos007.glorious:2:41: warning[GLINT007]:"
cat > "$tmp/pos007_str.glorious" <<'EOF'
fn demo() -> &str {
    "012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789_extra"
}
EOF
out_str=$(run_lint "$tmp/pos007_str.glorious")
assert_not_contains "GLINT007 exempts single indivisible string literal" "$out_str" "GLINT007"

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

# GLINT009: while({ true }) { ... } -> loop { ... }
cat > "$tmp/pos009.glorious" <<'EOF'
fn spin() {
    while({ true }) {
        break(())
    }
}
EOF
out=$(run_lint "$tmp/pos009.glorious")
assert_contains "GLINT009 trigger" "$out" "$tmp/pos009.glorious:2:5: warning[GLINT009]:"
assert_contains "GLINT009 suggestion" "$out" "use \`loop { ... }\` instead"

# GLINT010: Flag-guarded search loop (bool false & int 0)
cat > "$tmp/pos010.glorious" <<'EOF'
fn search_bool(xs: &[i64], target: i64) -> Bool {
    let mut found = false;
    let mut i = 0usize;
    while({ not(found) and { i < xs.len() } }) {
        if(xs[i] == target) { found = true };
        i = i + 1
    };
    found
}

fn search_int(xs: &[i64], target: i64) -> i64 {
    let mut hit = 0;
    let mut i = 0usize;
    while({ hit == 0 and { i < xs.len() } }) {
        if(xs[i] == target) { hit = 1 };
        i = i + 1
    };
    hit
}
EOF
out=$(run_lint "$tmp/pos010.glorious")
assert_contains "GLINT010 bool flag trigger" "$out" "$tmp/pos010.glorious:4:5: warning[GLINT010]:"
assert_contains "GLINT010 bool suggestion" "$out" "@search_bool"
assert_contains "GLINT010 int flag trigger" "$out" "$tmp/pos010.glorious:14:5: warning[GLINT010]:"
assert_contains "GLINT010 int suggestion" "$out" "@search_int"
assert_contains "GLINT010 suggests find_idx/any_of" "$out" "find_idx"

# GLINT011: Verbose unwrap match with identity arm
cat > "$tmp/pos011.glorious" <<'EOF'
fn unwrap_res(r: Result<i64, String>) -> Result<i64, String> {
    let x = match(r) {
        Ok(v) => v,
        Err(e) => return(Err(e), @unwrap_res)
    };
    Ok(x + 1)
}

fn unwrap_opt(opt: Option<i64>) -> i64 {
    match(opt) {
        Some(v) => v,
        None => 42
    }
}
EOF
out=$(run_lint "$tmp/pos011.glorious")
assert_contains "GLINT011 Result trigger" "$out" "$tmp/pos011.glorious:2:13: warning[GLINT011]:"
assert_contains "GLINT011 Result suggestion" "$out" "use \`r else { ... }\` instead"
assert_contains "GLINT011 Option trigger" "$out" "$tmp/pos011.glorious:10:5: warning[GLINT011]:"
assert_contains "GLINT011 Option suggestion" "$out" "use \`opt else { ... }\` instead"

# GLINT012: Raw os_thread_spawn / os_thread_join outside library/std/
cat > "$tmp/pos012.glorious" <<'EOF'
fn raw_threads(entry: u64, arg: u64) {
    let h = os_thread_spawn(entry, arg);
    os_thread_join(h)
}
EOF
out=$(run_lint "$tmp/pos012.glorious")
assert_contains "GLINT012 spawn trigger" "$out" "$tmp/pos012.glorious:2:13: warning[GLINT012]: raw \`os_thread_spawn\`"
assert_contains "GLINT012 join trigger" "$out" "$tmp/pos012.glorious:3:5: warning[GLINT012]: raw \`os_thread_join\`"
assert_contains "GLINT012 suggestion" "$out" "std::thread::spawn"

mkdir -p "$tmp/library/std"
cp "$tmp/pos012.glorious" "$tmp/library/std/thread.glorious"
out_std=$(run_lint "$tmp/library/std/thread.glorious")
assert_not_contains "GLINT012 allows library/std/" "$out_std" "GLINT012"

# GLINT013: Legacy str_cat, redundant format(&...) in +, and String::from("") / String::new() + ...
cat > "$tmp/pos013.glorious" <<'EOF'
fn fmt_bad(n: i64, path: &str) -> String {
    let a = "n=" + format(&n) + " sum=" + format(&(2 + 2));
    let b = str_cat((path, ": error"));
    let c = String::from("") + path + ": details";
    "" + a + " / " + b + " / " + c
}
EOF
out=$(run_lint "$tmp/pos013.glorious")
assert_contains "GLINT013 format(&n) trigger" "$out" "$tmp/pos013.glorious:2:20: warning[GLINT013]:"
assert_contains "GLINT013 format(&(2 + 2)) trigger" "$out" "$tmp/pos013.glorious:2:43: warning[GLINT013]:"
assert_contains "GLINT013 legacy str_cat trigger" "$out" "$tmp/pos013.glorious:3:13: warning[GLINT013]:"
assert_contains "GLINT013 redundant String::from(\"\") trigger" "$out" "$tmp/pos013.glorious:4:13: warning[GLINT013]:"
assert_contains "GLINT013 suggests + concatenation" "$out" "use \`+\` string concatenation instead"

# GLINT014: unsafe { ... } missing // SAFETY: comment (skips unsafe fn)
cat > "$tmp/pos014.glorious" <<'EOF'
unsafe fn raw_decl() -> i64 {
    42
}

fn bad_unsafe(ptr: *const u32) -> u32 {
    unsafe { read_unaligned_u32(ptr) }
}
EOF
out=$(run_lint "$tmp/pos014.glorious")
assert_contains "GLINT014 unsafe block trigger" "$out" "$tmp/pos014.glorious:6:5: warning[GLINT014]:"
assert_contains "GLINT014 suggestion" "$out" "// SAFETY:"
assert_not_contains "GLINT014 skips unsafe fn" "$out" "$tmp/pos014.glorious:1:"

cat > "$tmp/clean014.glorious" <<'EOF'
unsafe fn raw_decl() -> i64 {
    42
}

fn ok_unsafe(ptr: *const u32) -> u32 {
    // SAFETY: caller guarantees ptr points to 4 readable bytes.
    let a = unsafe { read_unaligned_u32(ptr) };
    let b = unsafe { read_unaligned_u32(ptr) }; // SAFETY: same validated pointer
    a + b
}
EOF
out_clean14=$(run_lint --deny-warnings "$tmp/clean014.glorious")
assert_not_contains "GLINT014 accepts preceding/same-line SAFETY and unsafe fn" "$out_clean14" "GLINT014"

echo "=== [3/5] Clean false-positive-free file (0 warnings) ==="
cat > "$tmp/clean.glorious" <<'EOF'
// Comments mentioning legacy {| E}, {A | E}, gpu_ld_global_f32, os_thread_spawn, while({ true }) are ignored.
#[gpu_kernel]
pub fn clean_kernel(x_ptr: u64, y_ptr: u64, n: u32) {
    // SAFETY: kernel arguments point to valid device buffers of length `n`.
    let x: GpuSlice<f32> = unsafe { GpuSlice::new(x_ptr, n) };
    // SAFETY: kernel arguments point to valid device buffers of length `n`.
    let y: GpuMutSlice<f32> = unsafe { GpuMutSlice::new(y_ptr, n) };
    let i = global_id_x();
    if(i < n) { y.set(i, x.get(i)) };
}

unsafe fn allowed_unsafe_fn_decl(x: i64) -> i64 { x + 1 }

fn clean_logic<E: EffectRow>(
    opt: Option<i64>,
    res: Result<i64, i64>,
    a: Bool,
    b: Bool,
    f: fn(i64) -> i64 / Console + E
) -> i64 / Console + E {
    // Non-unit else and else-if chain are valid.
    let mut total = if(a) { 10 } else { 20 };
    if(a) { println("a") } else if(b) { println("b") } else { () };
    if(opt) { v => total = total + f(v) };
    // Idiomatic else unwrap and non-identity match are valid.
    let extra = opt else { 0 };
    let mapped = match(opt) { Some(x) => x + 1, None => 0 };
    let mapped_res = match(res) { Ok(v) => v * 2, Err(e) => e };
    // Idiomatic loop and non-flag while loop are valid.
    loop { break(()) };
    let mut found = 0;
    let mut step = 0;
    while({ found < 3 }) {
        if(step % 2 == 0) { found = found + 1 };
        step = step + 1
    };
    // Mutated via &mut borrow, method call, or ignored with leading `_`.
    let mut items: Vec<i64> = Vec::new();
    items.push(extra + mapped + mapped_res);
    let mut _unused_ok = 0;
    // SAFETY: pointer is aligned and valid for the read.
    let _raw = unsafe { read_unaligned_u32(ptr) };
    let _d = unsafe { *raw_ptr }; // SAFETY: non-null pointer owned by caller
    // Bool formatting and idiomatic String::from + ... chains are not flagged by GLINT013.
    let _bmsg = "flag=" + format(&a) + " eq=" + format(&(step == 0));
    let _single = String::from("a") + "b" + "c";
    // String mentioning legacy {| E} must not trigger GLINT008.
    let _note = "legacy syntax was {| E}";
    // Idiomatic for_n and unified for(0..n) / for(&xs) / compound assign / one-armed if / bitwise ops.
    for(0..4usize) { idx => total += idx as i64 };
    for(0usize..4usize) { idx => total += idx as i64 };
    for(&items) { x => total += *x };
    for(&mut items) { x => *x -= 1 };
    if(a) { total += 1 };
    let mut bits = 0x0fi64;
    bits |= 0x30;
    bits &= 0x3f;
    bits ^= 0x05;
    let _div_bit = total / { bits | 1 };
    // Dynamic worklist/BFS loop whose bound grows must NOT trigger GLINT003.
    let mut bfs: Vec<i64> = Vec::new();
    Vec::push(&mut bfs, 1);
    let mut bi = 0usize;
    while({ bi < Vec::len(&bfs) }) {
        let v = bfs[bi];
        if(v < 2) { Vec::push(&mut bfs, v + 1) };
        bi += 1
    };
    total
}

struct IdiomaticItem { x: i64, y: i64 }
impl Debug for IdiomaticItem {}
impl Eq for IdiomaticItem {}
impl Clone for IdiomaticItem {}
impl Hash for IdiomaticItem {}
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

echo "=== [4/5] CLI flags (--json, --deny-warnings, --allow, --help, default exit code, self-lint) ==="
help_out=$(run_lint --help)
assert_contains "--help mentions --allow" "$help_out" "--allow CODE"

set +e
run_lint "$tmp/pos001.glorious" >/dev/null
rc_default=$?
run_lint --deny-warnings "$tmp/pos001.glorious" >/dev/null
rc_deny=$?
run_lint --allow GLINT014 --deny-warnings "$tmp/pos014.glorious" >/dev/null
rc_allow_sep=$?
run_lint --allow=GLINT014 --deny-warnings "$tmp/pos014.glorious" >/dev/null
rc_allow_eq=$?
run_lint --allow GLINT009 --allow GLINT014 --deny-warnings "$tmp/pos009.glorious" "$tmp/pos014.glorious" >/dev/null
rc_allow_rep=$?
run_lint --allow GLINT009,GLINT014 --deny-warnings "$tmp/pos009.glorious" "$tmp/pos014.glorious" >/dev/null
rc_allow_csv=$?
partial_out=$(run_lint --allow GLINT009 --deny-warnings "$tmp/pos009.glorious" "$tmp/pos014.glorious")
rc_allow_partial=$?
run_lint --allow >/dev/null 2>&1
rc_allow_missing=$?
set -e
assert_exit "warnings exit 0 by default" "$rc_default" 0
assert_exit "warnings exit 1 with --deny-warnings" "$rc_deny" 1
assert_exit "--allow GLINT014 suppresses GLINT014" "$rc_allow_sep" 0
assert_exit "--allow=GLINT014 suppresses GLINT014" "$rc_allow_eq" 0
assert_exit "repeatable --allow suppresses multiple rules" "$rc_allow_rep" 0
assert_exit "comma-separated --allow suppresses multiple rules" "$rc_allow_csv" 0
assert_exit "selective --allow still denies unallowed warnings" "$rc_allow_partial" 1
assert_not_contains "selective --allow hides GLINT009" "$partial_out" "GLINT009"
assert_contains "selective --allow keeps GLINT014" "$partial_out" "GLINT014"
assert_exit "--allow without value exits 2" "$rc_allow_missing" 2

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
assert_not_contains "docs/site/micro zero GLINT009" "$micro_out" "GLINT009"
assert_not_contains "docs/site/micro zero GLINT010" "$micro_out" "GLINT010"
assert_not_contains "docs/site/micro zero GLINT011" "$micro_out" "GLINT011"
assert_not_contains "docs/site/micro zero GLINT012" "$micro_out" "GLINT012"
assert_not_contains "docs/site/micro zero GLINT013" "$micro_out" "GLINT013"
assert_not_contains "docs/site/micro zero GLINT007" "$micro_out" "GLINT007"

set +e
micro_clean=$(run_lint --allow GLINT014 --deny-warnings "$root/docs/site/micro")
rc_micro_clean=$?
set -e
assert_exit "docs/site/micro passes --allow GLINT014 --deny-warnings at default --max-line 120" "$rc_micro_clean" 0

micro_json=$(run_lint --allow GLINT014 --json "$root/docs/site/micro")
if command -v python3 >/dev/null 2>&1; then
    if printf '%s\n' "$micro_json" | python3 -c 'import json,sys; d=json.load(sys.stdin); assert isinstance(d,list) and len(d)==0'; then
        ok "docs/site/micro --allow GLINT014 --json output is clean empty JSON array"
    else
        bad "docs/site/micro --allow GLINT014 --json output is clean empty JSON array" "unexpected json output: $micro_json"
    fi
fi

echo "=== [6/6] Autofix (--fix, --fix --dry-run, --diff, --allow) ==="
cat > "$tmp/fix_all.glorious" <<'EOF'
fn poly<E: EffectRow>(f: fn() -> () / {| E}) -> () / {Console | E} {
    let mut untouched = 42;
    let mut mutated = 1;
    mutated = mutated + untouched;
    while({ true }) {
        if(mutated > 0) {
            if(mutated > 2) { f() } else { () }
        } else { () };
        break(())
    }
}
EOF
cp "$tmp/fix_all.glorious" "$tmp/fix_orig.glorious"

dry_out=$(run_lint --fix --dry-run "$tmp/fix_all.glorious" 2>&1)
assert_contains "--fix --dry-run shows unified diff header" "$dry_out" "--- a/"
assert_contains "--fix --dry-run rewrites legacy effect row" "$dry_out" "+fn poly<E: EffectRow>(f: fn() -> () / E) -> () / Console + E {"
assert_contains "--fix --dry-run removes unused mut" "$dry_out" "+    let untouched = 42;"
assert_contains "--fix --dry-run rewrites while({ true })" "$dry_out" "+    loop {"
assert_contains "--fix --dry-run rewrites if..else { () }" "$dry_out" "+        };"
if cmp -s "$tmp/fix_all.glorious" "$tmp/fix_orig.glorious"; then
    ok "--fix --dry-run leaves file unmodified on disk"
else
    bad "--fix --dry-run leaves file unmodified on disk" "file was modified"
fi

diff_out=$(run_lint --diff "$tmp/fix_all.glorious")
assert_contains "--diff previews GLINT008 rewrite" "$diff_out" "+fn poly<E: EffectRow>(f: fn() -> () / E) -> () / Console + E {"
if cmp -s "$tmp/fix_all.glorious" "$tmp/fix_orig.glorious"; then
    ok "--diff leaves file unmodified on disk"
else
    bad "--diff leaves file unmodified on disk" "file was modified"
fi

# Selective --allow during --fix preserves allowed rules untouched
cp "$tmp/fix_orig.glorious" "$tmp/fix_allow.glorious"
run_lint --fix --allow GLINT006 "$tmp/fix_allow.glorious" >/dev/null 2>&1
allow_text=$(cat "$tmp/fix_allow.glorious")
assert_contains "--fix --allow GLINT006 keeps let mut untouched" "$allow_text" "let mut untouched = 42;"
assert_contains "--fix --allow GLINT006 still fixes GLINT009" "$allow_text" "loop {"

# Full --fix applies all 4 rules (GLINT001/006/008/009) in reverse byte order and leaves 0 warnings
set +e
fix_err=$(run_lint --fix --deny-warnings "$tmp/fix_all.glorious" 2>&1)
rc_fix=$?
set -e
assert_exit "--fix --deny-warnings exits 0" "$rc_fix" 0
assert_contains "--fix reports fixed count" "$fix_err" "fixed 6 issue(s)"

fixed_text=$(cat "$tmp/fix_all.glorious")
assert_contains "--fix applied GLINT008" "$fixed_text" "fn poly<E: EffectRow>(f: fn() -> () / E) -> () / Console + E {"
assert_contains "--fix applied GLINT006" "$fixed_text" "let untouched = 42;"
assert_contains "--fix preserved used mut" "$fixed_text" "let mut mutated = 1;"
assert_contains "--fix applied GLINT009" "$fixed_text" "loop {"
assert_contains "--fix applied nested GLINT001" "$fixed_text" "if(mutated > 2) { f() };"

set +e
recheck_out=$(run_lint --deny-warnings "$tmp/fix_all.glorious")
rc_recheck=$?
set -e
assert_exit "re-lint after --fix exits 0 with --deny-warnings" "$rc_recheck" 0
if [ -z "$recheck_out" ]; then
    ok "re-lint after --fix produces 0 warnings"
else
    bad "re-lint after --fix produces 0 warnings" "unexpected warnings: $recheck_out"
fi

echo "=== [7/7] Strict lint gates for packages/covey/ and library/std/ ==="
set +e
covey_gate_out=$(run_lint --allow GLINT002,GLINT006,GLINT007,GLINT010,GLINT011,GLINT013,GLINT014 --deny-warnings "$root/packages/covey")
rc_covey_gate=$?
set -e
assert_exit "packages/covey zero GLINT001/003/004/005/008/009/012" "$rc_covey_gate" 0
assert_not_contains "packages/covey zero GLINT001" "$covey_gate_out" "GLINT001"
assert_not_contains "packages/covey zero GLINT003" "$covey_gate_out" "GLINT003"
assert_not_contains "packages/covey zero GLINT009" "$covey_gate_out" "GLINT009"

std_gated=()
for f in "$root"/library/std/*.glorious; do
    case "$(basename "$f")" in
        collections.glorious|hash.glorious) continue ;;
    esac
    std_gated+=("$f")
done
set +e
std_gate_out=$(run_lint --allow GLINT002,GLINT005,GLINT006,GLINT007,GLINT010,GLINT011,GLINT013,GLINT014 --deny-warnings "${std_gated[@]}")
rc_std_gate=$?
set -e
assert_exit "library/std (core modules) zero GLINT001/003/004/008/009/012" "$rc_std_gate" 0
assert_not_contains "library/std (core modules) zero GLINT001" "$std_gate_out" "GLINT001"
assert_not_contains "library/std (core modules) zero GLINT003" "$std_gate_out" "GLINT003"
assert_not_contains "library/std (core modules) zero GLINT009" "$std_gate_out" "GLINT009"

# Also gate library/std/collections.glorious and library/std/hash.glorious with tight ceilings.
set +e
coll_zero_out=$(run_lint --allow GLINT001,GLINT002,GLINT003,GLINT005,GLINT006,GLINT007,GLINT010,GLINT011,GLINT013,GLINT014 --deny-warnings "$root/library/std/collections.glorious" "$root/library/std/hash.glorious")
rc_coll_zero=$?
set -e
assert_exit "library/std collections+hash zero GLINT004/008/009/012" "$rc_coll_zero" 0
if command -v python3 >/dev/null 2>&1; then
    coll_json=$(run_lint --json "$root/library/std/collections.glorious" "$root/library/std/hash.glorious")
    if printf '%s\n' "$coll_json" | python3 -c 'import json,sys,collections; d=json.load(sys.stdin); c=collections.Counter(x["code"] for x in d); assert c["GLINT001"]<=58 and c["GLINT003"]<=11, dict(c)'; then
        ok "library/std collections+hash GLINT001<=58 & GLINT003<=11 ceiling"
    else
        bad "library/std collections+hash ceiling" "exceeded GLINT001/GLINT003 ceiling"
    fi
fi

echo ""
echo "=== Summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
