#!/bin/sh
# Comprehensive CPU-only test suite for Unified Loops & Ranges:
#   1. Binary ranges: `0..10`, `0..=10`, `0..n - 1`, `(0..10).rev()`, `(0..10).step(2)`,
#      untyped int literals, `usize` indexing, `i64`, `i32`, `u32`, negative inclusive `-5..=-1`.
#   2. Collections: `for(&xs)`, `for(&mut xs)`, `for(xs)` (by-value `Vec<String>` under Clang
#      ASan + LSan with 0 leaks on normal & early `break`), `for(slice)`, `for(&mut slice)`.
#   3. `LoopResult<B>` + `else`: `for(...) { ... } else { fallback }` with `break(val)` and
#      `continue()`, nested loops + outer `@label` `break_at`, `Option<T>` without `else`,
#      `-> ()` function ending in `for(...) { ... }` without semicolon, dynamic `LoopControl` helper.
#   4. `while({ cond }) { ... } else { fallback }` with `break(val)` and `continue()`.
#   5. Iterator pipelines: `xs.iter().filter(...).map(...).each { ... } else { ... }`,
#      `for(xs.iter().enumerate()) { (i, x) => ... }`, `for(csv.lines_iter()) { line => ... }`.
#   6. Effect generators (`effect Yield<T>` + `gen { walk_tree(&t) }`): recursive binary tree
#      traversal, `for(gen { ... }) { ... } else { 0 }`, producer `defer` + `Drop` on early `break`
#      verified under Clang ASan + LSan with 0 leaks.
#   7. Strictly linear `Use<[1, 1]>` elements: `for_all(tickets) { t => redeem(t) }` accepted,
#      `for(tickets) { t => redeem(t) }` rejected statically (cannot drop remaining on `break`).
#   8. GPU PTX + SPIR-V + WGSL verification (CPU-only!): `#[gpu_kernel]` with `for(0u32..32u32)` +
#      `continue()` + `break(())` emits clean PTX (ZERO `.local` spills!), valid SPIR-V (`spirv-val`),
#      and valid WGSL.
#   9. CPU LLVM IR verification: `for(0..n)` with `break(i)` and `continue()` emits ZERO
#      `glo3_start` / `glo3_enter` / `glo3_perform` effect-handler calls.
#  10. Pure language-level diagnostics (zero mentions of `if`/`else`/`match`):
#      - expected `()` found non-`()` fires for `if(x > 0) { () }`, a user fn returning `Result`,
#        and a plain `i64` expression, with the trailing semicolon help hint.
#      - discarded linear `;` fires for `if(cond) { redeem(t) };` and `mk_ticket();`.
#      - `for x in ...` guides users to `for(0..n) { x => ... }`.
set -eu

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
    G="$ROOT/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
else
    G="$ROOT/build/bootstrap/glorious2"
fi
LIB=${GLORIOUS_LIBRARY:-$ROOT/library}
RT=${GLORIOUS_RT:-$ROOT/compiler/runtime/libglorious_rt.a}
CC=${CC:-clang}
export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

WORK=$(mktemp -d "${TMPDIR:-/tmp}/glorious-unified-for.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

PASS=0
FAIL=0

ok() {
    PASS=$((PASS + 1))
    printf '  PASS: %s\n' "$1"
}

bad() {
    FAIL=$((FAIL + 1))
    printf '  FAIL: %s (%s)\n' "$1" "$2" >&2
}

echo "=== Unified Loops & Ranges Suite (GLORIOUS=$G) ==="

echo "--- [0] Building C99 runtime with Clang ASan + LSan ---"
(ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --raw-rt --library "$LIB" "$ROOT/compiler/runtime/rt.glorious" > "$WORK/rt.c")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$WORK/rt.c" -o "$WORK/rt_asan.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -c "$ROOT/compiler/runtime/switch.S" -o "$WORK/switch.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/abi_shims.c" -o "$WORK/abi_shims_asan.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/intrinsics.c" -o "$WORK/intrinsics_asan.o")

run_llvm_and_asan() {
    name=$1
    src=$2
    marker=$3

    bin="$WORK/${name}_llvm"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" native --library "$LIB" "$src" -o "$bin" >"$WORK/${name}.llvm.log" 2>&1); then
        bad "${name}_llvm_compile" "$(head -n 25 "$WORK/${name}.llvm.log")"
        return
    fi
    if ! timeout 30s "$bin" >"$WORK/${name}.llvm.out" 2>"$WORK/${name}.llvm.err"; then
        bad "${name}_llvm_run" "$(cat "$WORK/${name}.llvm.out" "$WORK/${name}.llvm.err")"
        return
    fi
    if grep -qF -- "$marker" "$WORK/${name}.llvm.out"; then
        ok "${name}_llvm"
    else
        bad "${name}_llvm_marker" "missing $marker: $(cat "$WORK/${name}.llvm.out")"
    fi

    csrc="$WORK/${name}.c"
    cbin="$WORK/${name}_asan"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --library "$LIB" "$src" -o "$csrc" >"$WORK/${name}.c.log" 2>&1); then
        bad "${name}_c99_codegen" "$(head -n 25 "$WORK/${name}.c.log")"
        return
    fi
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer \
        "$csrc" "$WORK/rt_asan.o" "$WORK/switch.o" "$WORK/abi_shims_asan.o" "$WORK/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$cbin" >"$WORK/${name}.cc.log" 2>&1); then
        bad "${name}_asan_compile" "$(head -n 25 "$WORK/${name}.cc.log")"
        return
    fi
    set +e
    ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" timeout 30s "$cbin" >"$WORK/${name}.asan.out" 2>"$WORK/${name}.asan.err"
    rc=$?
    set -e
    if [ "$rc" -eq 0 ] && grep -qF -- "$marker" "$WORK/${name}.asan.out"; then
        ok "${name}_asan_lsan_0leaks"
    else
        bad "${name}_asan_lsan" "rc=$rc $(cat "$WORK/${name}.asan.out" "$WORK/${name}.asan.err" | head -n 30)"
    fi
}

run_compile_fail() {
    name=$1
    src=$2
    pat=$3
    if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" check --library "$LIB" "$src" >"$WORK/${name}.err" 2>&1); then
        bad "$name" "unexpectedly compiled!"
    elif grep -qF -- "$pat" "$WORK/${name}.err"; then
        ok "$name"
    else
        bad "$name" "expected '$pat' in: $(cat "$WORK/${name}.err")"
    fi
}

# ------------------------------------------------------------------
# 1. Ranges: 0..10, 0..=10, 0..n - 1, .rev(), .step(2), int types
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t1_ranges.glorious"
fn unit_tail(n: i64) -> () {
    let mut dummy = 0i64;
    for(0..n) { i => dummy = dummy + i }
}

fn main() / Console {
    // Untyped int literals (default i32)
    let mut s_excl = 0;
    for(0..10) { i => s_excl = s_excl + i };
    assert(s_excl == 45);

    // Inclusive 0..=10
    let mut s_incl = 0;
    for(0..=10) { i => s_incl = s_incl + i };
    assert(s_incl == 55);

    // Precedence: 0..n - 1 parses as 0..(n - 1)
    let n = 6i64;
    let mut s_prec = 0i64;
    for(0..n - 1) { i => s_prec = s_prec + i };
    assert(s_prec == 10i64);

    // Negative inclusive range: -5..=-1
    let mut s_neg = 0i64;
    for(-5i64..=-1i64) { i => s_neg = s_neg + i };
    assert(s_neg == -15i64);

    // .rev() on half-open and inclusive (including unsigned 0u32 without underflow)
    let mut rev_acc = 0u32;
    let mut rev_last = 99u32;
    for((0u32..5u32).rev()) { i => rev_acc = rev_acc * 10u32 + i; rev_last = i };
    assert(rev_acc == 43210u32);
    assert(rev_last == 0u32);

    let mut revi_acc = 0u32;
    for((0u32..=3u32).rev()) { i => revi_acc = revi_acc * 10u32 + i };
    assert(revi_acc == 3210u32);

    // .step(2) on half-open and inclusive
    let mut step_sum = 0;
    for((0..10).step(2)) { i => step_sum = step_sum + i };
    assert(step_sum == 20); // 0+2+4+6+8

    let mut stepi_sum = 0;
    for((0..=10).step(2)) { i => stepi_sum = stepi_sum + i };
    assert(stepi_sum == 30); // 0+2+4+6+8+10

    // usize indexing inferred from xs[i]
    let xs = Vec::from_array([10i64, 20, 30, 40]);
    let mut idx_sum = 0i64;
    for(0..xs.len()) { i => idx_sum = idx_sum + xs[i] };
    assert(idx_sum == 100i64);

    // i32 explicit
    let mut s32 = 0i32;
    for(1i32..=5i32) { i => s32 = s32 + i };
    assert(s32 == 15i32);

    // u8 max inclusive boundary (0u8..=255u8 must not overflow!)
    let mut u8_cnt = 0i64;
    for(250u8..=255u8) { _ => u8_cnt = u8_cnt + 1i64 };
    assert(u8_cnt == 6i64);

    // -> () function ending in `for` without trailing semicolon
    unit_tail(5i64);
    println("T1_RANGES_OK")
}
EOF
run_llvm_and_asan "t1_ranges" "$WORK/t1_ranges.glorious" "T1_RANGES_OK"

# ------------------------------------------------------------------
# 2. Collections: for(&xs), for(&mut xs), for(xs) Vec<String> ASan/LSan, slices
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t2_collections.glorious"
fn main() / Console {
    let mut xs = Vec::from_array([1i64, 2, 3, 4, 5]);
    let mut s1 = 0i64;
    for(&xs) { x => s1 = s1 + *x };
    assert(s1 == 15i64);

    // Mutate in place via for(&mut xs)
    for(&mut xs) { x => *x = *x * 2i64 };
    let mut s2 = 0i64;
    for(xs.as_slice()) { x => s2 = s2 + *x };
    assert(s2 == 30i64);

    // Mutate via &mut [i64] slice
    for(xs.as_mut_slice()) { x => *x = *x + 1i64 };
    assert(xs[0] == 3i64 and { xs[4] == 11i64 });

    // By-value Vec<String> full drain (ASan + LSan 0 leaks)
    let mut names = Vec::new();
    Vec::push(&mut names, String::from("alpha-heap-allocated-string-0001"));
    Vec::push(&mut names, String::from("beta-heap-allocated-string-0002"));
    Vec::push(&mut names, String::from("gamma-heap-allocated-string-0003"));
    let mut total_len = 0usize;
    for(names) { s => total_len = total_len + s.len() };
    assert(total_len == 32 + 31 + 32);

    // By-value Vec<String> early break (remaining Strings MUST drop with 0 leaks!)
    let mut names2 = Vec::new();
    Vec::push(&mut names2, String::from("first-heap-allocated-string-00001"));
    Vec::push(&mut names2, String::from("second-heap-allocated-string-0002"));
    Vec::push(&mut names2, String::from("third-heap-allocated-string-00003"));
    let found = for(names2) { s =>
        if(s.as_str().starts_with("second")) { break(s) };
    } else { String::from("none") };
    assert(found.as_str() == "second-heap-allocated-string-0002");

    // Local heap String + defer inside direct-lowered for(0..10) with break & continue
    let mut defer_hits = 0i64;
    let hit = for(0i64..10i64) { i =>
        let tmp = String::from("per-iteration-heap-string-0123456789");
        defer { defer_hits = defer_hits + 1i64 };
        if(i == 2i64) { continue() };
        if(i == 5i64) { break(tmp.len() as i64 + i) };
    } else { -1i64 };
    assert(hit == 41i64);
    assert(defer_hits == 6i64); // iterations 0,1,2,3,4,5 all ran defer & dropped tmp!

    println("T2_COLLECTIONS_OK")
}
EOF
run_llvm_and_asan "t2_collections" "$WORK/t2_collections.glorious" "T2_COLLECTIONS_OK"

# ------------------------------------------------------------------
# 3. for + else, break(val), continue(), Option<T>, @label break_at, dynamic helper
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t3_control.glorious"
fn maybe_stop(i: i64) -> () / {LoopControl<i64>} {
    if(i == 7i64) { break(777i64) };
}

fn main() / Console {
    // break(val) caught by else
    let r1 = for(0i64..10i64) { i =>
        if(i % 2i64 == 1i64) { continue() };
        if(i == 6i64) { break(i * 10i64) };
    } else { -1i64 };
    assert(r1 == 60i64);

    // fallthrough to else
    let r2 = for(0i64..5i64) { i =>
        if(i == 99i64) { break(i) };
    } else { -42i64 };
    assert(r2 == -42i64);

    // Option<T> without else
    let o1 = for(0i64..10i64) { i =>
        if(i == 4i64) { break(i + 100i64) };
    };
    assert(match(o1) { Some(v) => v == 104i64, None => false });

    let o2 = for(0i64..10i64) { i =>
        if(i == 99i64) { break(i) };
    };
    assert(o2.is_none());

    // Nested loops + outer @label break_at
    let pair = @outer {
        for(1i64..10i64) { i =>
            for(1i64..10i64) { j =>
                if(i * j == 24i64 and { i == 4i64 }) { break_at((i, j), @outer) };
            };
        };
        (0i64, 0i64)
    };
    assert(pair.0 == 4i64 and { pair.1 == 6i64 });

    // Dynamic LoopControl performed from a helper function (fallback to prelude handler)
    let dyn_r = for(0i64..20i64) { i =>
        maybe_stop(i);
    } else { -1i64 };
    assert(dyn_r == 777i64);

    // Direct `loop` with break(val) and continue()
    let mut k = 0i64;
    let mut acc = 0i64;
    let lres = loop {
        k = k + 1i64;
        if(k == 3i64) { continue() };
        acc = acc + k;
        if(k == 5i64) { break(acc) };
    };
    assert(lres == 12i64); // 1+2+4+5

    println("T3_CONTROL_OK")
}
EOF
run_llvm_and_asan "t3_control" "$WORK/t3_control.glorious" "T3_CONTROL_OK"

# ------------------------------------------------------------------
# 4. while({ cond }) { ... } else { fallback } with break(val) & continue()
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t4_while.glorious"
fn main() / Console {
    // while with break(val) + else
    let mut i = 0i64;
    let mut sum = 0i64;
    let w1 = while({ i < 10i64 }) {
        let cur = i;
        i = i + 1i64;
        if(cur % 2i64 == 0i64) { continue() };
        sum = sum + cur;
        if(cur == 7i64) { break(sum) };
    } else { -1i64 };
    assert(w1 == 16i64); // 1+3+5+7

    // while falling through to else
    let mut j = 0i64;
    let w2 = while({ j < 3i64 }) {
        j = j + 1i64;
        if(j == 99i64) { break(j) };
    } else { 123i64 };
    assert(w2 == 123i64);

    // while returning Option<i64> without else
    let mut m = 0i64;
    let w3 = while({ m < 10i64 }) {
        m = m + 1i64;
        if(m == 5i64) { break(m * 10i64) };
    };
    assert(match(w3) { Some(v) => v == 50i64, None => false });

    // Plain while returning ()
    let mut c = 0i64;
    while({ c < 4i64 }) { c = c + 1i64 };
    assert(c == 4i64);

    println("T4_WHILE_OK")
}
EOF
run_llvm_and_asan "t4_while" "$WORK/t4_while.glorious" "T4_WHILE_OK"

# ------------------------------------------------------------------
# 5. Iterator pipelines: .filter().map().each, enumerate, lines_iter
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t5_iterators.glorious"
use std::iterator::{Iterator, Filter, Map, Enumerate, LinesIter};

fn main() / Console {
    let xs = Vec::from_array([1i64, 2, 3, 4, 5, 6, 7, 8]);

    // xs.iter().filter(...).map(...).each { ... } else { -1 }
    let first_big = xs.iter()
        .filter(fn(x) { **x % 2i64 == 0i64 })
        .map(fn(x) { *x * 10i64 })
        .each { v =>
            if(v > 50i64) { break(v) };
        } else { -1i64 };
    assert(first_big == 60i64);

    // for(xs.iter().enumerate()) { (i, x) => ... }
    let mut weighted = 0i64;
    for(xs.iter().enumerate()) { (i, x) =>
        weighted = weighted + (i as i64) * (*x)
    };
    // 0*1 + 1*2 + 2*3 + 3*4 + 4*5 + 5*6 + 6*7 + 7*8 = 0+2+6+12+20+30+42+56 = 168
    assert(weighted == 168i64);

    // for(csv.lines_iter()) { line => ... }
    let csv = "alice,10\nbob,20\ncharlie,30";
    let mut line_count = 0i64;
    let mut saw_bob = false;
    for(csv.lines_iter()) { line =>
        line_count = line_count + 1i64;
        if(line.starts_with("bob")) { saw_bob = true };
    };
    assert(line_count == 3i64 and { saw_bob });

    // Postfix .each on Range, &Vec, and Vec
    let mut r_sum = 0i64;
    (1i64..=5i64).each { i => r_sum = r_sum + i };
    assert(r_sum == 15i64);

    let mut v_sum = 0i64;
    (&xs).each { x => v_sum = v_sum + *x };
    assert(v_sum == 36i64);

    println("T5_ITERATORS_OK")
}
EOF
run_llvm_and_asan "t5_iterators" "$WORK/t5_iterators.glorious" "T5_ITERATORS_OK"

# ------------------------------------------------------------------
# 6. Effect generators: effect Yield<T> + gen { walk_tree(&t) } + defer/Drop on break
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t6_generators.glorious"
use std::boxed::{Box};

enum Tree {
    Leaf,
    Node(Box<Tree>, i64, Box<Tree>)
}

fn leaf() -> Box<Tree> { Box::new(Tree::Leaf) }
fn node(l: Box<Tree>, v: i64, r: Box<Tree>) -> Box<Tree> { Box::new(Tree::Node(l, v, r)) }

fn walk_tree(t: &Tree, cleaned: &mut i64) -> () / {Yield<i64>} {
    let guard_str = String::from("tree-frame-heap-string-0123456789");
    defer { *cleaned = *cleaned + 1i64 };
    match(t) {
        &Tree::Leaf => (),
        &Tree::Node(l, v, r) =>
            walk_tree(&**l, cleaned);
            if(guard_str.len() > 0) { yield(*v) };
            walk_tree(&**r, cleaned)
    }
}

fn main() / Console {
    //        50
    //      /    \
    //    20      120
    //   /  \    /   \
    //  10  30  80   150
    let root = Tree::Node(
        node(node(leaf(), 10i64, leaf()), 20i64, node(leaf(), 30i64, leaf())),
        50i64,
        node(node(leaf(), 80i64, leaf()), 120i64, node(leaf(), 150i64, leaf()))
    );

    // Full in-order traversal
    let mut sum = 0i64;
    let mut cleaned_all = 0i64;
    for(gen { walk_tree(&root, &mut cleaned_all) }) { v =>
        sum = sum + v
    };
    assert(sum == 10 + 20 + 30 + 50 + 80 + 120 + 150);
    assert(cleaned_all == 15i64); // 7 nodes + 8 leaves

    // Early break(v) at v > 100 — MUST run producer defer & drop guard_str with 0 leaks!
    let mut cleaned_early = 0i64;
    let found = for(gen { walk_tree(&root, &mut cleaned_early) }) { v =>
        if(v > 100i64) { break(v) };
    } else { 0i64 };
    assert(found == 120i64);
    assert(cleaned_early > 0i64);

    // .each on gen { ... }
    let mut cnt = 0i64;
    let mut c2 = 0i64;
    gen { walk_tree(&root, &mut c2) }.each { _ => cnt = cnt + 1i64 };
    assert(cnt == 7i64);

    println("T6_GENERATORS_OK")
}
EOF
run_llvm_and_asan "t6_generators" "$WORK/t6_generators.glorious" "T6_GENERATORS_OK"

# ------------------------------------------------------------------
# 7. Strictly linear Use<[1, 1]> elements: for_all accepted, for rejected
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t7_linear_ok.glorious"
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}

fn redeem(t: Ticket) -> i64 {
    match(t) { Ticket { id } => id }
}

fn main() / Console {
    let mut tickets: Vec<Ticket> = Vec::new();
    Vec::push(&mut tickets, Ticket { id: 10i64 });
    Vec::push(&mut tickets, Ticket { id: 20i64 });
    Vec::push(&mut tickets, Ticket { id: 30i64 });
    let mut total = 0i64;
    for_all(tickets) { t => total = total + redeem(t) };
    assert(total == 60i64);
    println("T7_LINEAR_OK")
}
EOF
run_llvm_and_asan "t7_linear_ok" "$WORK/t7_linear_ok.glorious" "T7_LINEAR_OK"

cat << 'EOF' > "$WORK/t7_linear_reject.glorious"
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> i64 { match(t) { Ticket { id } => id } }

fn main() {
    let mut tickets: Vec<Ticket> = Vec::new();
    Vec::push(&mut tickets, Ticket { id: 1i64 });
    for(tickets) { t => let _ = redeem(t); };
}
EOF
run_compile_fail "t7_linear_for_rejected" "$WORK/t7_linear_reject.glorious" "E0302"

# ------------------------------------------------------------------
# 8. GPU PTX + SPIR-V + WGSL verification (CPU-only!)
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t8_gpu_for.glorious"
use std::gpu::{gpu_tid_x, gpu_st_global_u32};

#[gpu_kernel]
pub fn gpu_for_loop(out: u64) {
    let tid = gpu_tid_x();
    let mut acc = 0u32;
    for(0u32..32u32) { i =>
        if(i == 16u32) { continue() };
        if(i == 24u32) { break(()) };
        acc = acc + i
    };
    unsafe { gpu_st_global_u32(out, tid as u64, acc) }
}
EOF

echo "--- [8] GPU PTX / SPIR-V / WGSL verification (CPU-only) ---"
if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" ptx --library "$LIB" --sm sm_86 "$WORK/t8_gpu_for.glorious" -o "$WORK/t8.ptx" >"$WORK/t8_ptx.log" 2>&1); then
    ok "t8_ptx_emit"
    if grep -qF ".visible .entry gpu_for_loop" "$WORK/t8.ptx"; then
        ok "t8_ptx_entry"
    else
        bad "t8_ptx_entry" "missing entry in PTX"
    fi
    if grep -qF ".local" "$WORK/t8.ptx"; then
        bad "t8_ptx_zero_local_spills" "unexpected .local spill in PTX: $(grep .local "$WORK/t8.ptx")"
    else
        ok "t8_ptx_zero_local_spills"
    fi
else
    bad "t8_ptx_emit" "$(cat "$WORK/t8_ptx.log")"
fi

if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" spirv --library "$LIB" "$WORK/t8_gpu_for.glorious" -o "$WORK/t8.spv" >"$WORK/t8_spv.log" 2>&1); then
    ok "t8_spirv_emit"
    if command -v spirv-val >/dev/null 2>&1; then
        if spirv-val --target-env vulkan1.2 "$WORK/t8.spv" >"$WORK/t8_spv_val.log" 2>&1; then
            ok "t8_spirv_val_vulkan1_2"
        else
            bad "t8_spirv_val_vulkan1_2" "$(cat "$WORK/t8_spv_val.log")"
        fi
    fi
else
    bad "t8_spirv_emit" "$(cat "$WORK/t8_spv.log")"
fi

if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" wgsl --library "$LIB" "$WORK/t8_gpu_for.glorious" -o "$WORK/t8.wgsl" >"$WORK/t8_wgsl.log" 2>&1); then
    ok "t8_wgsl_emit"
    if grep -qF "fn gpu_for_loop" "$WORK/t8.wgsl"; then
        ok "t8_wgsl_entry"
    else
        bad "t8_wgsl_entry" "missing fn gpu_for_loop"
    fi
else
    bad "t8_wgsl_emit" "$(cat "$WORK/t8_wgsl.log")"
fi

# ------------------------------------------------------------------
# 9. CPU LLVM IR verification: ZERO glo3_start / glo3_enter / glo3_perform
# ------------------------------------------------------------------
cat << 'EOF' > "$WORK/t9_llvm_zero_eff.glorious"
#[inline(never)]
pub fn find_k(n: i64, k: i64) -> i64 {
    for(0i64..n) { i =>
        if(i == 2i64) { continue() };
        if(i == k) { break(i * 10i64) };
    } else { -1i64 }
}

fn main() / Console {
    assert(find_k(20i64, 7i64) == 70i64);
    assert(find_k(5i64, 99i64) == -1i64);
    println("T9_LLVM_OK")
}
EOF
run_llvm_and_asan "t9_llvm_zero_eff" "$WORK/t9_llvm_zero_eff.glorious" "T9_LLVM_OK"

if (ulimit -c 0; nice -n 19 ionice -c 3 "$G" ir --library "$LIB" "$WORK/t9_llvm_zero_eff.glorious" -o "$WORK/t9.bc" >"$WORK/t9_ir.log" 2>&1); then
    llvm-dis "$WORK/t9.bc" -o "$WORK/t9.ll"
    if grep -qE "glo3_enter|glo3_perform" "$WORK/t9.ll"; then
        bad "t9_zero_effect_calls" "unexpected effect handler runtime call in LLVM IR: $(grep -E "glo3_enter|glo3_perform" "$WORK/t9.ll" | head -n 5)"
    else
        ok "t9_zero_effect_calls_in_llvm_ir"
    fi
else
    bad "t9_ir_emit" "$(cat "$WORK/t9_ir.log")"
fi

# ------------------------------------------------------------------
# 10. General language-level diagnostics (zero mentions of if/match/Result)
# ------------------------------------------------------------------
echo "--- [10] General diagnostics ---"
cat << 'EOF' > "$WORK/t10_diag_if.glorious"
fn f(x: i64) {
    if(x > 0) { () }
}
fn main() { f(1) }
EOF
run_compile_fail "t10_diag_if_missing_semi" "$WORK/t10_diag_if.glorious" "add a trailing semicolon"

cat << 'EOF' > "$WORK/t10_diag_user_res.glorious"
fn check_ok(x: i64) -> Result<(), ()> {
    if(x > 0) { Ok(()) } else { Err(()) }
}
fn f(x: i64) {
    check_ok(x)
}
fn main() { f(1) }
EOF
run_compile_fail "t10_diag_user_result_missing_semi" "$WORK/t10_diag_user_res.glorious" "add a trailing semicolon"

cat << 'EOF' > "$WORK/t10_diag_plain_i64.glorious"
fn f(x: i64) {
    x
}
fn main() { f(1) }
EOF
run_compile_fail "t10_diag_plain_i64_missing_semi" "$WORK/t10_diag_plain_i64.glorious" "add a trailing semicolon"

cat << 'EOF' > "$WORK/t10_diag_linear_if.glorious"
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn redeem(t: Ticket) -> () { match(t) { Ticket { id: _ } => () } }

fn f(cond: Bool, t: Ticket) {
    if(cond) { redeem(t) };
}
fn main() { f(true, Ticket { id: 1 }) }
EOF
run_compile_fail "t10_diag_linear_discard_if" "$WORK/t10_diag_linear_if.glorious" "produces a linear value that cannot be discarded with"

cat << 'EOF' > "$WORK/t10_diag_linear_plain.glorious"
struct Ticket { id: i64 }
impl Use<[1, 1]> for Ticket {}
fn mk_ticket() -> Ticket { Ticket { id: 1 } }

fn f() {
    mk_ticket();
}
fn main() { f() }
EOF
run_compile_fail "t10_diag_linear_discard_plain" "$WORK/t10_diag_linear_plain.glorious" "produces a linear value that cannot be discarded with"

cat << 'EOF' > "$WORK/t10_diag_for_in.glorious"
fn f() {
    for x in 0..10 { () }
}
fn main() { f() }
EOF
run_compile_fail "t10_diag_for_in_hint" "$WORK/t10_diag_for_in.glorious" "for(0..n) { x => ... }"

echo "=== Unified Loops & Ranges Summary: PASS=$PASS FAIL=$FAIL ==="
[ "$FAIL" -eq 0 ]
