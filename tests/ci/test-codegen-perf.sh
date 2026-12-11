#!/bin/sh
# Regression test for LLVM codegen quality optimizations (Tier-1 Polish Pack):
#   1. `fib(n)`: `n - 2` emits `sub nsw` with zero `llvm.ssub.with.overflow`
#   2. `align N` parameter attribute preserved on pointer parameters
#   3. `noundef` emitted on scalar/pointer parameters and returns
#   4. `getelementptr inbounds` emitted on dereferenceable/indexed GEPs
#   5. `llvm.memcpy` emitted (not `llvm.memmove`) for non-overlapping struct/alloca copies
#   6. `tail call` emitted on non-escaping calls
#   7. `llvm.fshl` / `llvm.fshr` emitted for `std::bits::rotl_*` / `rotr_*`
#   8. Real `std::atomic` memory orderings (`monotonic`, `acquire`, `release`, `acq_rel`)
#   9. `opt -passes=verify` passes on every emitted `.bc`
#  10. `Vec::sort` (`n/2` scratch) correctness, stability, and effect-unwind safety
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
find_glorious() {
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        printf '%s\n' "$GLORIOUS_BIN"
    elif [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
        printf '%s\n' "$GLORIOUS"
    elif [ -x "$root/build/bootstrap/glorious2" ]; then
        printf '%s\n' "$root/build/bootstrap/glorious2"
    elif [ -x "$root/build/glorious2" ]; then
        printf '%s\n' "$root/build/glorious2"
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

g=$(find_glorious)
lib=${GLORIOUS_LIBRARY:-$root/library}
export GLORIOUS_LIBRARY="$lib"
if [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-cg-perf.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0
ok() { pass=$((pass + 1)); printf '  PASS  %s\n' "$1"; }
bad() { fail=$((fail + 1)); printf '  FAIL  %s\n' "$1"; }

echo "=== test-codegen-perf ($g) ==="

# ------------------------------------------------------------------
# 1. fib(n): n-2 uses `sub nsw`, zero `ssub.with.overflow`, `tail call`, `noundef`
# ------------------------------------------------------------------
"$g" ir "$root/tests/bench/fib.glorious" -o "$tmp/fib.bc" --library "$lib"
if opt -passes=verify -disable-output "$tmp/fib.bc"; then
    ok "opt -passes=verify fib.bc"
else
    bad "opt -passes=verify fib.bc"
fi
llvm-dis "$tmp/fib.bc" -o "$tmp/fib.ll"

if grep -q 'sub nsw i64 .*, 2' "$tmp/fib.ll"; then
    ok "fib: n - 2 uses sub nsw i64"
else
    bad "fib: expected 'sub nsw i64 ..., 2'"
fi

if ! grep -q 'llvm\.ssub\.with\.overflow' "$tmp/fib.ll"; then
    ok "fib: zero llvm.ssub.with.overflow"
else
    bad "fib: unexpected llvm.ssub.with.overflow still present"
fi

if grep -q 'tail call fastcc i64 @__glo_fn_' "$tmp/fib.ll"; then
    ok "fib: tail call emitted"
else
    bad "fib: expected tail call"
fi

if grep -q 'define internal fastcc noundef i64 @__glo_fn_.*(i64 noundef' "$tmp/fib.ll"; then
    ok "fib: noundef on scalar param and return"
else
    bad "fib: expected noundef on scalar param and return"
fi

# ------------------------------------------------------------------
# 2. struct copy + align param attr + inbounds GEP + memcpy (not memmove)
# ------------------------------------------------------------------
cat > "$tmp/struct_copy.glorious" << 'EOF'
struct Big { a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64 }

#[inline(never)]
fn sum_big(x: &Big) -> i64 {
    x.a + x.b + x.c + x.d + x.e + x.f + x.g + x.h
}

#[inline(never)]
fn copy_and_sum(x: Big) -> i64 {
    let y = x;
    sum_big(&y)
}

fn main() -> i64 {
    let b = Big { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 };
    copy_and_sum(b)
}
EOF

"$g" ir "$tmp/struct_copy.glorious" -o "$tmp/struct_copy.bc" --library "$lib"
if opt -passes=verify -disable-output "$tmp/struct_copy.bc"; then
    ok "opt -passes=verify struct_copy.bc"
else
    bad "opt -passes=verify struct_copy.bc"
fi
llvm-dis "$tmp/struct_copy.bc" -o "$tmp/struct_copy.ll"

if grep -qE 'define .*ptr .*align 8.*dereferenceable\(64\)' "$tmp/struct_copy.ll"; then
    ok "align 8 param attribute present on &Big"
else
    bad "expected align 8 param attribute on &Big"
fi

if grep -q 'call void @llvm\.memcpy\.p0\.p0\.i64' "$tmp/struct_copy.ll"; then
    ok "llvm.memcpy emitted for struct/alloca copy"
else
    bad "expected call to llvm.memcpy"
fi

if ! grep -q 'call void @llvm\.memmove\.p0\.p0\.i64' "$tmp/struct_copy.ll"; then
    ok "zero llvm.memmove calls in struct_copy"
else
    bad "unexpected llvm.memmove call in struct_copy"
fi

if grep -q 'getelementptr inbounds i8, ptr %0, i64 8' "$tmp/struct_copy.ll"; then
    ok "getelementptr inbounds emitted on dereferenceable param fields"
else
    bad "expected getelementptr inbounds on dereferenceable param fields"
fi

# ------------------------------------------------------------------
# 3. rotl/rotr -> llvm.fshl/llvm.fshr AND std::atomic memory orderings
# ------------------------------------------------------------------
cat > "$tmp/rot_atomic.glorious" << 'EOF'
use std::bits::{rotl_u32, rotr_u32, rotl_u64, rotr_u64};
use std::atomic::{AtomicU64, Ordering, fence};
use std::intrinsics::{int_wrapping_add};

#[inline(never)]
fn do_rots(x: u32, y: u64, r: u32) -> u64 {
    let a = rotl_u32(x, r);
    let b = rotr_u32(a, 7u32);
    let c = rotl_u64(y, r);
    let d = rotr_u64(c, 13u32);
    int_wrapping_add(b as u64, d)
}

#[inline(never)]
fn do_atomics(a: &AtomicU64) -> u64 {
    let v0 = a.load(Ordering::Relaxed);
    a.store(int_wrapping_add(v0, 1u64), Ordering::Release);
    let v1 = a.fetch_add(2u64, Ordering::Relaxed);
    let v2 = a.fetch_sub(1u64, Ordering::Acquire);
    let v3 = a.fetch_or(4u64, Ordering::Release);
    let v4 = a.fetch_xor(2u64, Ordering::AcqRel);
    fence(Ordering::Acquire);
    let v5 = a.load(Ordering::SeqCst);
    int_wrapping_add(int_wrapping_add(v0, v1), int_wrapping_add(int_wrapping_add(v2, v3), int_wrapping_add(v4, v5)))
}

fn main() -> u64 {
    let a = AtomicU64::new(10u64);
    let r = do_rots(0x12345678u32, 0x0123456789ABCDEFu64, 5u32);
    let s = do_atomics(&a);
    int_wrapping_add(r, s)
}
EOF

"$g" ir "$tmp/rot_atomic.glorious" -o "$tmp/rot_atomic.bc" --library "$lib"
if opt -passes=verify -disable-output "$tmp/rot_atomic.bc"; then
    ok "opt -passes=verify rot_atomic.bc"
else
    bad "opt -passes=verify rot_atomic.bc"
fi
llvm-dis "$tmp/rot_atomic.bc" -o "$tmp/rot_atomic.ll"

for intr in llvm.fshl.i32 llvm.fshr.i32 llvm.fshl.i64 llvm.fshr.i64; do
    if grep -q "call .*@${intr}(" "$tmp/rot_atomic.ll"; then
        ok "rotate emits @${intr}"
    else
        bad "expected call to @${intr}"
    fi
done

if grep -q 'atomicrmw add .* monotonic' "$tmp/rot_atomic.ll"; then
    ok "atomicrmw monotonic emitted"
else
    bad "expected atomicrmw ... monotonic"
fi

if grep -q 'atomicrmw sub .* acquire' "$tmp/rot_atomic.ll"; then
    ok "atomicrmw acquire emitted"
else
    bad "expected atomicrmw ... acquire"
fi

if grep -q 'atomicrmw or .* release' "$tmp/rot_atomic.ll"; then
    ok "atomicrmw release emitted"
else
    bad "expected atomicrmw ... release"
fi

if grep -q 'atomicrmw xor .* acq_rel' "$tmp/rot_atomic.ll"; then
    ok "atomicrmw acq_rel emitted"
else
    bad "expected atomicrmw ... acq_rel"
fi

if grep -q 'load atomic .* monotonic' "$tmp/rot_atomic.ll"; then
    ok "load atomic monotonic emitted"
else
    bad "expected load atomic ... monotonic"
fi

if grep -q 'store atomic .* release' "$tmp/rot_atomic.ll"; then
    ok "store atomic release emitted"
else
    bad "expected store atomic ... release"
fi

if grep -q 'fence acquire' "$tmp/rot_atomic.ll"; then
    ok "fence acquire emitted"
else
    bad "expected fence acquire"
fi

"$g" native "$tmp/rot_atomic.glorious" -o "$tmp/rot_atomic" --library "$lib"
if timeout 30s "$tmp/rot_atomic" >/dev/null; then
    ok "rot_atomic native run"
else
    bad "rot_atomic native run"
fi

# ------------------------------------------------------------------
# 4. Vec::sort (n/2 scratch): correctness, stability, and effect unwind
# ------------------------------------------------------------------
cat > "$tmp/sort_check.glorious" << 'EOF'
use std::intrinsics::{int_wrapping_add, int_wrapping_mul, int_and, int_shr};
effect Abort { abort_sort() -> ! }

struct Pair { key: i64, idx: i64 }

fn is_sorted_pairs(v: &Vec<Pair>) -> Bool {
    let mut i: usize = 1;
    let mut ok = true;
    while({ i < v.len() and { ok } }) {
        let a = &v[i - 1];
        let b = &v[i];
        if(a.key > b.key or { a.key == b.key and { a.idx > b.idx } }) { ok = false };
        i = i + 1
    };
    ok
}

fn check_size(n: usize) -> Bool {
    let mut v: Vec<Pair> = Vec::with_capacity(n);
    let mut s: i64 = 123456789i64;
    let mut i: usize = 0;
    while({ i < n }) {
        s = int_wrapping_add(int_wrapping_mul(s, 6364136223846793005i64), 1442695040888963407i64);
        let k = int_and(int_shr(s, 16i64), 127i64);
        Vec::push(&mut v, Pair { key: k, idx: i as i64 });
        i = i + 1
    };
    Vec::sort_by(&mut v, fn(a: &Pair, b: &Pair) -> Bool { a.key < b.key });
    if(not(is_sorted_pairs(&v))) { return(false, @check_size) };
    // Reverse and re-sort (exercises vec_turn_round + descending run detection)
    Vec::reverse(&mut v);
    Vec::sort_by(&mut v, fn(a: &Pair, b: &Pair) -> Bool { a.key < b.key });
    let mut j: usize = 1;
    while({ j < v.len() }) {
        if(v[j - 1].key > v[j].key) { return(false, @check_size) };
        j = j + 1
    };
    true
}

fn check_effect_unwind() -> Bool {
    let n: usize = 200;
    let mut v: Vec<i64> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while({ i < n }) {
        Vec::push(&mut v, (n - i) as i64);
        i = i + 1
    };
    let mut expected_sum: i64 = 0;
    i = 0;
    while({ i < n }) { expected_sum = expected_sum + v[i]; i = i + 1 };
    let mut cmp_count: usize = 0;
    handle {
        Vec::sort_by(&mut v, fn(a: &i64, b: &i64) -> Bool / {Abort} {
            cmp_count = cmp_count + 1;
            if(cmp_count > 120) { abort_sort() };
            *a < *b
        })
    } {
        Abort::abort_sort() => ()
    };
    // Even after aborting mid-merge/quicksort, every element must still be present exactly once!
    let mut actual_sum: i64 = 0;
    i = 0;
    while({ i < n }) { actual_sum = actual_sum + v[i]; i = i + 1 };
    actual_sum == expected_sum and { v.len() == n }
}

fn main() -> i64 {
    let ok = check_size(1) and { check_size(2) } and { check_size(31) } and { check_size(32) }
        and { check_size(33) } and { check_size(64) } and { check_size(127) } and { check_size(513) }
        and { check_size(4097) } and { check_effect_unwind() };
    if(ok) { 0 } else { 1 }
}
EOF

"$g" native "$tmp/sort_check.glorious" -o "$tmp/sort_check" --library "$lib"
sort_out=$(timeout 30s "$tmp/sort_check" || true)
if [ "$sort_out" = "0" ]; then
    ok "Vec::sort n/2 scratch stability + effect-unwind safety"
else
    bad "Vec::sort n/2 scratch stability + effect-unwind safety (got '$sort_out')"
fi

echo "=== test-codegen-perf: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
