#!/bin/sh
# End-to-end Zero-Overhead Live Binary Hotpatching CI Test Suite (`tests/ci/test-hotpatch.sh`).
#
# Proves live in-process patching of NORMAL Glorious binaries (both default
# LLVM backend AND `GLORIOUS_BACKEND=x86`, NO `--hot` flag!) across 5 comprehensive tests:
#   1. Zero-overhead binary checks: 5-byte NOP prologues (`0f 1f 44 00 00/08`) &
#      non-loaded `.note.glorious.meta` (`sh_flags = 0`, 0 bytes RAM at runtime)
#   2. Live PID hotpatch (`v1 -> v2`) with zero restart & live state preservation
#   3. Multi-patch (`v2 -> v3`) with automatic inlined-callee closure expansion +
#      multi-level live rollback (`v3 -> v2 -> v1`)
#   4. Live zero-move struct field reorder + side-table field addition (persisted
#      across `v2 -> v3`!) + in-place enum variant addition
#   5. Static safety gate rejections (effect-row widening, ABI signature mismatch,
#      1-byte enum growth, `#[repr(C)]` FFI layout change) proving live PID stays
#      completely untouched!
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
work=$(mktemp -d "${TMPDIR:-/tmp}/g2-hot-ci-XXXXXX")
PATCH=${GLORIOUS_PATCH:-$work/glorious-patch}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi
if [ ! -f "$rt" ]; then
    echo "FAIL: runtime archive not found at $rt" >&2
    exit 1
fi
if [ ! -x "$PATCH" ]; then
    echo "Building glorious-patch at $PATCH..."
    GLORIOUS="$G" GLORIOUS_LIBRARY="$lib" GLORIOUS_RT="$rt" sh "$root/packages/tools/patch/build.sh" "$PATCH"
fi
PID1=""
PID2=""
PID3=""
cleanup() {
    [ -n "$PID1" ] && kill -9 "$PID1" 2>/dev/null || true
    [ -n "$PID2" ] && kill -9 "$PID2" 2>/dev/null || true
    [ -n "$PID3" ] && kill -9 "$PID3" 2>/dev/null || true
    [ -n "$PID1" ] && rm -f "/tmp/glorious-patch-$PID1.state" "/tmp/g2-hot-adapt-$PID1.glorious" 2>/dev/null || true
    [ -n "$PID2" ] && rm -f "/tmp/glorious-patch-$PID2.state" "/tmp/g2-hot-adapt-$PID2.glorious" 2>/dev/null || true
    [ -n "$PID3" ] && rm -f "/tmp/glorious-patch-$PID3.state" "/tmp/g2-hot-adapt-$PID3.glorious" 2>/dev/null || true
    rm -rf "$work"
}
trap cleanup EXIT INT TERM

# Under Linux Yama ptrace_scope=1, sibling processes cannot attach unless the
# target opted in or is a child of the tracer. This tiny exec wrapper ONLY calls
# prctl(PR_SET_PTRACER, PR_SET_PTRACER_ANY) before exec'ing the 100% unmodified
# normal Glorious binary (ZERO runtime code added to the Glorious binary!).
cat > "$work/yama_exec.c" << 'EOF'
#include <sys/prctl.h>
#include <unistd.h>
int main(int argc, char **argv) {
    prctl(0x59616d61, (unsigned long)-1, 0, 0, 0);
    execv(argv[1], argv + 1);
    return 1;
}
EOF
clang -O2 "$work/yama_exec.c" -o "$work/yama_exec"

wait_for_lines() {
    file=$1
    want=$2
    tries=0
    while [ "$tries" -lt 80 ]; do
        n=$(wc -l < "$file" 2>/dev/null || echo 0)
        if [ "$n" -ge "$want" ]; then
            return 0
        fi
        sleep 0.05
        tries=$((tries + 1))
    done
    echo "FAIL: timed out waiting for $want lines in $file (got $n)" >&2
    cat "$file" >&2 || true
    return 1
}

HOTPATCH_BACKENDS=${HOTPATCH_BACKENDS:-"llvm x86"}
for CUR_BACKEND in $HOTPATCH_BACKENDS; do
echo "============================================================"
echo "Running 5 live hotpatch tests for backend: $CUR_BACKEND"
echo "============================================================"
echo "TEST 1 [$CUR_BACKEND]: Zero-overhead normal binary (NOP5 + .note.glorious.meta)"
echo "============================================================"

cat > "$work/app.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

struct State {
    counter: i64,
    multiplier: i64,
}

fn bonus_calc(x: i64) -> i64 {
    x + 1
}

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    s.counter = s.counter + 1;
    bonus_calc(s.counter * s.multiplier)
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, multiplier: 10 };
        let mut i = 0;
        while({ i < 600 }) {
            let v = compute(&mut st);
            println(("tick c=" + st.counter + " m=" + st.multiplier + " val=" + v).as_str());
            sleep(Duration::from_millis(50));
            i = i + 1
        }
    })
}
EOF

if [ "$CUR_BACKEND" = "x86" ]; then
    GLORIOUS_RT="$rt" GLORIOUS_BACKEND=x86 GLORIOUS_NO_CACHE=1 \
        "$G" native "$work/app.glorious" -o "$work/app" --library "$lib"
else
    GLORIOUS_RT="$rt" GLORIOUS_NO_CACHE=1 \
        "$G" native "$work/app.glorious" -o "$work/app" --library "$lib"
fi

# Verify .note.glorious.meta has Address=0 & sh_flags=0 (NOT loaded into RAM!)
meta_line=$(readelf -WS "$work/app" | grep '\.note\.glorious\.meta')
echo "  ELF section: $meta_line"
echo "$meta_line" | grep -q "NOTE *0000000000000000" || { echo "FAIL: .note.glorious.meta must have vaddr 0 (0B RAM)"; exit 1; }
if readelf -Wl "$work/app" | grep -q '\.note\.glorious\.meta'; then
    echo "FAIL: .note.glorious.meta must NOT be in any PT_LOAD segment" >&2
    exit 1
fi

# Verify 5-byte single-instruction NOP (`0f 1f 44 00 00` on x86, `0f 1f 44 00 08` on LLVM) at user function entry!
if [ "$CUR_BACKEND" = "x86" ]; then
    objdump -d "$work/app" | grep -A 2 "<__glo_x86_" | grep -q "0f 1f 44 00 00" || {
        echo "FAIL: missing 5-byte NOP (0f 1f 44 00 00) at x86 function entry" >&2
        exit 1
    }
else
    objdump -d "$work/app" | grep -A 2 "<__glo_fn_" | grep -qE "0f 1f 44 00 (00|08)" || {
        echo "FAIL: missing 5-byte NOP (0f 1f 44 00 08) at LLVM function entry" >&2
        exit 1
    }
fi

# Verify --inspect reads metadata & detects backend + inlined callee `bonus_calc` inside `compute`
"$PATCH" --inspect "$work/app" > "$work/inspect.out"
grep -q "backend=$CUR_BACKEND" "$work/inspect.out" || {
    echo "FAIL: --inspect did not report backend=$CUR_BACKEND" >&2
    cat "$work/inspect.out" >&2
    exit 1
}
grep -q "fn compute .*inlined=\[bonus_calc\]" "$work/inspect.out" || {
    echo "FAIL: --inspect did not report inlined=[bonus_calc] on compute" >&2
    cat "$work/inspect.out" >&2
    exit 1
}
grep -q "struct State size=16 align=8" "$work/inspect.out" || {
    echo "FAIL: --inspect missing struct State schema" >&2
    cat "$work/inspect.out" >&2
    exit 1
}
echo "PASS TEST 1: NOP5 + 0-RAM .note.glorious.meta + inlined callee graph verified"

echo "============================================================"
echo "TEST 2: Live PID hotpatch (v1 -> v2) with zero restart"
echo "============================================================"

"$work/yama_exec" "$work/app" > "$work/run1.log" 2>&1 &
PID1=$!
wait_for_lines "$work/run1.log" 4

# Verify v1: val == counter * 10 + 1
v1_last=$(tail -n 1 "$work/run1.log")
echo "  v1 live (PID=$PID1): $v1_last"
echo "$v1_last" | awk '{
    split($2, a, "="); c = a[2] + 0;
    split($3, b, "="); m = b[2] + 0;
    split($4, d, "="); v = d[2] + 0;
    if (c < 1 || m != 10 || v != c * 10 + 1) exit 1;
}' || { echo "FAIL: unexpected v1 output: $v1_last" >&2; exit 1; }
c_before=$(echo "$v1_last" | sed 's/.*c=\([0-9]*\).*/\1/')

# Edit compute body -> v2 (counter * multiplier + 1000)
cat > "$work/app_v2.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

struct State {
    counter: i64,
    multiplier: i64,
}

fn bonus_calc(x: i64) -> i64 {
    x + 1
}

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    s.counter = s.counter + 1;
    bonus_calc(s.counter * s.multiplier) + 999
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, multiplier: 10 };
        let mut i = 0;
        while({ i < 600 }) {
            let v = compute(&mut st);
            println(("tick c=" + st.counter + " m=" + st.multiplier + " val=" + v).as_str());
            sleep(Duration::from_millis(50));
            i = i + 1
        }
    })
}
EOF

"$PATCH" "$PID1" "$work/app_v2.glorious" --library "$lib"
n_now=$(wc -l < "$work/run1.log")
wait_for_lines "$work/run1.log" $((n_now + 3))
v2_last=$(tail -n 1 "$work/run1.log")
echo "  v2 live (PID=$PID1): $v2_last"
echo "$v2_last" | awk -v cb="$c_before" '{
    split($2, a, "="); c = a[2] + 0;
    split($3, b, "="); m = b[2] + 0;
    split($4, d, "="); v = d[2] + 0;
    if (c <= cb || m != 10 || v != c * 10 + 1000) exit 1;
}' || { echo "FAIL: v2 patch did not take effect or lost live counter! ($v2_last, before=$c_before)" >&2; exit 1; }
echo "PASS TEST 2: Live v1 -> v2 switched seamlessly with counter preserved ($c_before -> $(echo "$v2_last" | sed 's/.*c=\([0-9]*\).*/\1/'))"

echo "============================================================"
echo "TEST 3: Multi-patch (v2 -> v3) via inlined-callee closure + rollback"
echo "============================================================"

# Edit ONLY `bonus_calc` (`compute` source text is 100% identical to v1!)
cat > "$work/app_v3.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

struct State {
    counter: i64,
    multiplier: i64,
}

fn bonus_calc(x: i64) -> i64 {
    x + 5000
}

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    s.counter = s.counter + 1;
    bonus_calc(s.counter * s.multiplier)
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, multiplier: 10 };
        let mut i = 0;
        while({ i < 600 }) {
            let v = compute(&mut st);
            println(("tick c=" + st.counter + " m=" + st.multiplier + " val=" + v).as_str());
            sleep(Duration::from_millis(50));
            i = i + 1
        }
    })
}
EOF

c_before_v3=$(tail -n 1 "$work/run1.log" | sed 's/.*c=\([0-9]*\).*/\1/')
"$PATCH" "$PID1" "$work/app_v3.glorious" --library "$lib" > "$work/v3_plan.out"
cat "$work/v3_plan.out"
grep -q "CLOSURE \[inline-expand\]: adding caller \`compute\` (inlined \`bonus_calc\`)" "$work/v3_plan.out" || {
    echo "FAIL: expected inlined-callee closure expansion diagnostic" >&2
    exit 1
}

n_now=$(wc -l < "$work/run1.log")
wait_for_lines "$work/run1.log" $((n_now + 3))
v3_last=$(tail -n 1 "$work/run1.log")
echo "  v3 live (PID=$PID1): $v3_last"
echo "$v3_last" | awk -v cb="$c_before_v3" '{
    split($2, a, "="); c = a[2] + 0;
    split($3, b, "="); m = b[2] + 0;
    split($4, d, "="); v = d[2] + 0;
    if (c <= cb || m != 10 || v != c * 10 + 5000) exit 1;
}' || { echo "FAIL: v3 inlined-callee patch failed: $v3_last" >&2; exit 1; }

# Rollback v3 -> v2
"$PATCH" --rollback "$PID1"
n_now=$(wc -l < "$work/run1.log")
wait_for_lines "$work/run1.log" $((n_now + 3))
rb2_last=$(tail -n 1 "$work/run1.log")
echo "  rollback v3 -> v2 (PID=$PID1): $rb2_last"
echo "$rb2_last" | awk '{
    split($2, a, "="); c = a[2] + 0;
    split($4, d, "="); v = d[2] + 0;
    if (v != c * 10 + 1000) exit 1;
}' || { echo "FAIL: rollback v3 -> v2 failed: $rb2_last" >&2; exit 1; }

# Rollback v2 -> v1
"$PATCH" --rollback "$PID1"
n_now=$(wc -l < "$work/run1.log")
wait_for_lines "$work/run1.log" $((n_now + 3))
rb1_last=$(tail -n 1 "$work/run1.log")
echo "  rollback v2 -> v1 (PID=$PID1): $rb1_last"
echo "$rb1_last" | awk '{
    split($2, a, "="); c = a[2] + 0;
    split($4, d, "="); v = d[2] + 0;
    if (v != c * 10 + 1) exit 1;
}' || { echo "FAIL: rollback v2 -> v1 failed: $rb1_last" >&2; exit 1; }
echo "PASS TEST 3: Multi-patch v2->v3 (inlined closure) + multi-level rollback v3->v2->v1 verified"

echo "============================================================"
echo "TEST 4: Live struct reorder + side-table field add + enum variant add"
echo "============================================================"

cat > "$work/evol_v1.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

#[repr(C)]
struct FfiHeader {
    magic: i64,
}

enum Flag {
    Off,
    On,
}

struct State {
    counter: i64,
    multiplier: i64,
}

enum Mode {
    Add(i64),
    Mul(i64),
}

fn eval_mode(m: Mode, x: i64) -> i64 {
    match(m) {
        Mode::Add(k) => x + k,
        Mode::Mul(k) => x * k,
    }
}

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    let _hdr = FfiHeader { magic: 42 };
    let _fl = Flag::On;
    s.counter = s.counter + 1;
    let m = Mode::Add(s.multiplier);
    eval_mode(m, s.counter)
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, multiplier: 10 };
        let mut i = 0;
        while({ i < 600 }) {
            let v = compute(&mut st);
            println(("tick c=" + st.counter + " m=" + st.multiplier + " val=" + v).as_str());
            sleep(Duration::from_millis(50));
            i = i + 1
        }
    })
}
EOF

if [ "$CUR_BACKEND" = "x86" ]; then
    GLORIOUS_RT="$rt" GLORIOUS_BACKEND=x86 GLORIOUS_NO_CACHE=1 \
        "$G" native "$work/evol_v1.glorious" -o "$work/evol" --library "$lib"
else
    GLORIOUS_RT="$rt" GLORIOUS_NO_CACHE=1 \
        "$G" native "$work/evol_v1.glorious" -o "$work/evol" --library "$lib"
fi

"$work/yama_exec" "$work/evol" > "$work/run2.log" 2>&1 &
PID2=$!
wait_for_lines "$work/run2.log" 4
e1_last=$(tail -n 1 "$work/run2.log")
echo "  evol v1 live (PID=$PID2): $e1_last"

# Evol v2: Reorder State fields + add `bonus: i64` (side-table) + add `Mode::Sub(i64)` (in-place enum)!
cat > "$work/evol_v2.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

#[repr(C)]
struct FfiHeader {
    magic: i64,
}

enum Flag {
    Off,
    On,
}

struct State {
    multiplier: i64,
    counter: i64,
    bonus: i64,
}

enum Mode {
    Add(i64),
    Mul(i64),
    Sub(i64),
}

fn eval_mode(m: Mode, x: i64) -> i64 {
    match(m) {
        Mode::Add(k) => x + k,
        Mode::Mul(k) => x * k,
        Mode::Sub(k) => x * 100 - k,
    }
}

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    let _hdr = FfiHeader { magic: 42 };
    let _fl = Flag::On;
    s.counter = s.counter + 1;
    s.bonus = s.bonus + 7;
    let m = Mode::Sub(s.multiplier);
    eval_mode(m, s.counter) + s.bonus
}

fn main() {
    run_host(fn() {
        let mut st = State { multiplier: 10, counter: 0, bonus: 0 };
        let mut i = 0;
        while({ i < 600 }) {
            let v = compute(&mut st);
            println(("tick c=" + st.counter + " m=" + st.multiplier + " val=" + v).as_str());
            sleep(Duration::from_millis(50));
            i = i + 1
        }
    })
}
EOF

"$PATCH" "$PID2" "$work/evol_v2.glorious" --library "$lib" > "$work/evol_v2.plan"
cat "$work/evol_v2.plan"
grep -q "LAYOUT \[zero-move\]: struct \`State\` reordered fields" "$work/evol_v2.plan"
grep -q "LAYOUT \[side-table\]: struct \`State\` added field \`bonus: i64\`" "$work/evol_v2.plan"
grep -q "LAYOUT \[enum-in-place\]: enum \`Mode\` added 1 variant" "$work/evol_v2.plan"

n_now=$(wc -l < "$work/run2.log")
wait_for_lines "$work/run2.log" $((n_now + 4))
tail -n 3 "$work/run2.log" > "$work/e2_tail.log"
cat "$work/e2_tail.log"
# Verify consecutive ticks have m==10, counter increments by 1, and delta(val) == 107 (100 from Mode::Sub + 7 from side-table bonus)!
awk '{
    split($2, a, "="); c[NR] = a[2] + 0;
    split($3, b, "="); m[NR] = b[2] + 0;
    split($4, d, "="); v[NR] = d[2] + 0;
} END {
    if (NR < 2) exit 1;
    for (i = 1; i <= NR; i++) if (m[i] != 10) exit 1;
    if (c[2] != c[1] + 1) exit 1;
    if (v[2] - v[1] != 107) exit 1;
    # Also verify bonus > 0: v[2] - (c[2]*100 - 10) must be a positive multiple of 7
    bonus = v[2] - (c[2] * 100 - 10);
    if (bonus < 14 || bonus % 7 != 0) exit 1;
}' "$work/e2_tail.log" || { echo "FAIL: struct reorder / side-table bonus / enum variant check failed" >&2; exit 1; }

# Evol v3 on SAME live PID: keep `bonus`, stop incrementing it (just return `s.bonus * 1000 + s.counter`)
# Proves side-table `s.bonus` value stored by v2 is PRESERVED across v2 -> v3!
cat > "$work/evol_v3.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

#[repr(C)]
struct FfiHeader {
    magic: i64,
}

enum Flag {
    Off,
    On,
}

struct State {
    multiplier: i64,
    counter: i64,
    bonus: i64,
}

enum Mode {
    Add(i64),
    Mul(i64),
    Sub(i64),
}

fn eval_mode(m: Mode, x: i64) -> i64 {
    match(m) {
        Mode::Add(k) => x + k,
        Mode::Mul(k) => x * k,
        Mode::Sub(k) => x * 100 - k,
    }
}

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    let _hdr = FfiHeader { magic: 42 };
    let _fl = Flag::On;
    s.counter = s.counter + 1;
    s.bonus * 1000 + s.counter
}

fn main() {
    run_host(fn() {
        let mut st = State { multiplier: 10, counter: 0, bonus: 0 };
        let mut i = 0;
        while({ i < 600 }) {
            let v = compute(&mut st);
            println(("tick c=" + st.counter + " m=" + st.multiplier + " val=" + v).as_str());
            sleep(Duration::from_millis(50));
            i = i + 1
        }
    })
}
EOF

"$PATCH" "$PID2" "$work/evol_v3.glorious" --library "$lib"
n_now=$(wc -l < "$work/run2.log")
wait_for_lines "$work/run2.log" $((n_now + 3))
e3_last=$(tail -n 1 "$work/run2.log")
echo "  evol v3 live (side-table preserved across v2->v3!): $e3_last"
echo "$e3_last" | awk '{
    split($2, a, "="); c = a[2] + 0;
    split($3, b, "="); m = b[2] + 0;
    split($4, d, "="); v = d[2] + 0;
    bonus = int((v - c) / 1000);
    if (m != 10 || bonus < 14 || bonus % 7 != 0 || (v - c) % 1000 != 0) exit 1;
}' || { echo "FAIL: side-table bonus not preserved across v2 -> v3: $e3_last" >&2; exit 1; }
echo "PASS TEST 4: Live struct reorder + side-table field add (persisted across v2->v3) + enum variant add verified"

echo "============================================================"
echo "TEST 5: Static Safety Gate rejections (live PID untouched!)"
echo "============================================================"

# 5a: Effect-row widening (`{}` -> `{Console}`) on live `compute` boundary!
cat > "$work/bad_eff.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

#[repr(C)]
struct FfiHeader { magic: i64 }
enum Flag { Off, On }
struct State { counter: i64, multiplier: i64 }
enum Mode { Add(i64), Mul(i64) }
fn eval_mode(m: Mode, x: i64) -> i64 { match(m) { Mode::Add(k) => x + k, Mode::Mul(k) => x * k } }

#[inline(never)]
fn compute(s: &mut State) -> i64 / {std::host::Console} {
    println("widened effect!");
    s.counter = s.counter + 1;
    eval_mode(Mode::Add(s.multiplier), s.counter)
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, multiplier: 10 };
        let v = compute(&mut st);
        println(("v=" + v).as_str())
    })
}
EOF

if "$PATCH" "$PID2" "$work/bad_eff.glorious" --library "$lib" > "$work/rej_eff.out" 2>&1; then
    echo "FAIL: effect-row widening should have been rejected!" >&2
    exit 1
fi
grep -q "REJECT \[effect-widening\]" "$work/rej_eff.out" || { cat "$work/rej_eff.out" >&2; exit 1; }
echo "  5a PASS: $(grep 'REJECT \[effect-widening\]' "$work/rej_eff.out")"

# 5b: Signature / ABI mismatch on live `compute`!
cat > "$work/bad_abi.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

#[repr(C)]
struct FfiHeader { magic: i64 }
enum Flag { Off, On }
struct State { counter: i64, multiplier: i64 }
enum Mode { Add(i64), Mul(i64) }
fn eval_mode(m: Mode, x: i64) -> i64 { match(m) { Mode::Add(k) => x + k, Mode::Mul(k) => x * k } }

#[inline(never)]
fn compute(s: &mut State, extra: i64) -> i64 {
    s.counter = s.counter + extra;
    eval_mode(Mode::Add(s.multiplier), s.counter)
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, multiplier: 10 };
        let v = compute(&mut st, 2);
        println(("v=" + v).as_str())
    })
}
EOF

if "$PATCH" --dry-run "$work/evol" "$work/bad_abi.glorious" --library "$lib" > "$work/rej_abi.out" 2>&1; then
    echo "FAIL: ABI signature mismatch should have been rejected!" >&2
    exit 1
fi
grep -q "REJECT \[abi-mismatch\]" "$work/rej_abi.out" || { cat "$work/rej_abi.out" >&2; exit 1; }
echo "  5b PASS: $(grep 'REJECT \[abi-mismatch\]' "$work/rej_abi.out")"

# 5c: Incompatible 1-byte enum growth (`Flag`: 1B -> 16B)!
cat > "$work/bad_enum.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

#[repr(C)]
struct FfiHeader { magic: i64 }
enum Flag { Off, On, Code(i64) }
struct State { counter: i64, multiplier: i64 }
enum Mode { Add(i64), Mul(i64) }
fn eval_mode(m: Mode, x: i64) -> i64 { match(m) { Mode::Add(k) => x + k, Mode::Mul(k) => x * k } }

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    let _fl = Flag::Code(1);
    s.counter = s.counter + 1;
    eval_mode(Mode::Add(s.multiplier), s.counter)
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, multiplier: 10 };
        let v = compute(&mut st);
        println(("v=" + v).as_str())
    })
}
EOF

if "$PATCH" --dry-run "$work/evol" "$work/bad_enum.glorious" --library "$lib" > "$work/rej_enum.out" 2>&1; then
    echo "FAIL: 1-byte enum growth should have been rejected!" >&2
    exit 1
fi
grep -q "REJECT \[enum-layout\]" "$work/rej_enum.out" || { cat "$work/rej_enum.out" >&2; exit 1; }
echo "  5c PASS: $(grep 'REJECT \[enum-layout\]' "$work/rej_enum.out")"

# 5d: Incompatible #[repr(C)] FFI struct change!
cat > "$work/bad_ffi.glorious" << 'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

#[repr(C)]
struct FfiHeader { magic: i64, version: i64 }
enum Flag { Off, On }
struct State { counter: i64, multiplier: i64 }
enum Mode { Add(i64), Mul(i64) }
fn eval_mode(m: Mode, x: i64) -> i64 { match(m) { Mode::Add(k) => x + k, Mode::Mul(k) => x * k } }

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    let _hdr = FfiHeader { magic: 42, version: 2 };
    s.counter = s.counter + 1;
    eval_mode(Mode::Add(s.multiplier), s.counter)
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, multiplier: 10 };
        let v = compute(&mut st);
        println(("v=" + v).as_str())
    })
}
EOF

if "$PATCH" "$PID2" "$work/bad_ffi.glorious" --library "$lib" > "$work/rej_ffi.out" 2>&1; then
    echo "FAIL: #[repr(C)] FFI struct layout change should have been rejected!" >&2
    exit 1
fi
grep -q "REJECT \[ffi-layout\]" "$work/rej_ffi.out" || { cat "$work/rej_ffi.out" >&2; exit 1; }
echo "  5d PASS: $(grep 'REJECT \[ffi-layout\]' "$work/rej_ffi.out")"

# Prove PID2 is STILL alive and ticking untouched after all rejected patches!
kill -0 "$PID2" || { echo "FAIL: live PID2 died after rejected patches!" >&2; exit 1; }
n_now=$(wc -l < "$work/run2.log")
wait_for_lines "$work/run2.log" $((n_now + 2))
echo "  PID2 still alive and ticking untouched: $(tail -n 1 "$work/run2.log")"
echo "PASS TEST 5: All 4 static safety rejections enforced with live PID untouched"

# ============================================================
# TEST 6 [llvm]: Cached default build + LLVM -O2 direct-callee inline closure
#   A medium helper function (too large for SSA inliner, so in direct_callees
#   only, NOT inlined_callees) gets inlined by LLVM -O2 into `compute`.
#   Also compiled WITHOUT GLORIOUS_NO_CACHE=1 to exercise the cached shard plan.
# ============================================================
if [ "$CUR_BACKEND" = "llvm" ]; then
echo "============================================================"
echo "TEST 6 [llvm]: Cached build + LLVM -O2 direct-callee inline closure"
echo "============================================================"
cat > "$work/llvmi.glorious" <<'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

struct State { counter: i64, acc: i64 }

fn heavy_step(x: i64, d: i64) -> i64 {
    if(d <= 0i64) { x * 3 + 7 } else { heavy_step(x + d, d - 1i64) + d * 2 }
}

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    s.counter = s.counter + 1;
    let v = heavy_step(s.counter, 3i64);
    s.acc = s.acc + v;
    v
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, acc: 0 };
        let mut i = 0;
        while({ i < 600 }) {
            let v = compute(&mut st);
            println(("llvmi c=" + st.counter + " v=" + v).as_str());
            sleep(Duration::from_millis(50));
            i = i + 1
        }
    })
}
EOF

# Compile with default cache enabled (NO GLORIOUS_NO_CACHE=1!)
GLORIOUS_RT="$rt" "$G" native "$work/llvmi.glorious" -o "$work/llvmi" --library "$lib" --cache-dir "$work/cache"

"$work/yama_exec" "$work/llvmi" > "$work/run3.log" 2>&1 &
PID3=$!
wait_for_lines "$work/run3.log" 4
line_v1=$(tail -n 1 "$work/run3.log")
echo "  llvmi v1 live (PID=$PID3): $line_v1"

cat > "$work/llvmi_v2.glorious" <<'EOF'
use std::host::{run_host, sleep, println};
use std::time::{Duration};

struct State { counter: i64, acc: i64 }

fn heavy_step(x: i64, d: i64) -> i64 {
    if(d <= 0i64) { x * 3 + 7 + 100000 } else { heavy_step(x + d, d - 1i64) + d * 2 }
}

#[inline(never)]
fn compute(s: &mut State) -> i64 {
    s.counter = s.counter + 1;
    let v = heavy_step(s.counter, 3i64);
    s.acc = s.acc + v;
    v
}

fn main() {
    run_host(fn() {
        let mut st = State { counter: 0, acc: 0 };
        let mut i = 0;
        while({ i < 600 }) {
            let v = compute(&mut st);
            println(("llvmi c=" + st.counter + " v=" + v).as_str());
            sleep(Duration::from_millis(50));
            i = i + 1
        }
    })
}
EOF

"$PATCH" "$PID3" "$work/llvmi_v2.glorious" --library "$lib" | tee "$work/patch6.out"
grep -q "llvm-inlinable modified callee" "$work/patch6.out" || {
    echo "FAIL TEST 6: expected llvm-inlinable modified callee expansion for LLVM -O2 direct-callee inline closure" >&2
    cat "$work/patch6.out" >&2
    kill -9 "$PID3" 2>/dev/null || true
    exit 1
}
n_after3=$(wc -l < "$work/run3.log")
wait_for_lines "$work/run3.log" $((n_after3 + 3))
line_v2=$(tail -n 1 "$work/run3.log")
echo "  llvmi v2 live (PID=$PID3): $line_v2"
val_v2=$(echo "$line_v2" | sed -n 's/.*v=\([0-9]*\).*/\1/p')
if [ -z "$val_v2" ] || [ "$val_v2" -lt 100000 ]; then
    echo "FAIL TEST 6: expected v >= 100000 after LLVM -O2 direct-callee inline closure patch, got: $line_v2" >&2
    cat "$work/run3.log" >&2
    kill -9 "$PID3" 2>/dev/null || true
    exit 1
fi
kill -9 "$PID3" 2>/dev/null || true
rm -f "/tmp/glorious-patch-$PID3.state" "/tmp/g2-hot-adapt-$PID3.glorious" "$work/run3.log" "$work/llvmi" 2>/dev/null || true
echo "PASS TEST 6: Cached build + LLVM -O2 direct-callee inline closure live patch verified"
fi

# Clean up live PIDs for this backend iteration
[ -n "$PID1" ] && kill -9 "$PID1" 2>/dev/null || true
[ -n "$PID2" ] && kill -9 "$PID2" 2>/dev/null || true
[ -n "$PID1" ] && rm -f "/tmp/glorious-patch-$PID1.state" "/tmp/g2-hot-adapt-$PID1.glorious" 2>/dev/null || true
[ -n "$PID2" ] && rm -f "/tmp/glorious-patch-$PID2.state" "/tmp/g2-hot-adapt-$PID2.glorious" 2>/dev/null || true
PID1=""
PID2=""
rm -f "$work/run1.log" "$work/run2.log" "$work/app" "$work/evol"

echo "============================================================"
echo "ALL 5 LIVE HOTPATCH TESTS PASSED FOR BACKEND: $CUR_BACKEND!"
echo "============================================================"
done

echo "============================================================"
echo "ALL LIVE HOTPATCH TESTS PASSED (BACKENDS: $HOTPATCH_BACKENDS)!"
echo "============================================================"
