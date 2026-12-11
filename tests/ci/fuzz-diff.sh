#!/bin/sh
# Deterministic Differential Soundness Fuzzer & ASan/UBSan Sanitizer Harness.
#
# Generates FUZZ_N (default 30) diverse valid Glorious programs from FUZZ_SEED
# exercising nested structs, enums/pattern matching, loops/recursion, checked
# arithmetic, bitwise ops, arrays/Vecs, closures/HOFs, algebraic effects/handlers,
# and linear/affine values, then compiles and executes each across:
#   1. LLVM native backend (`glorious2 native`)
#   2. Direct x86-64 ELF backend (`GLORIOUS_BACKEND=x86 glorious2 native`)
#   3. C99 backend (`glorious2 c` + `clang -O1 -std=c99`)
# asserting identical exit codes and byte-for-byte identical stdout, plus runs
# ASAN_N (default 8) cases under Clang AddressSanitizer + UndefinedBehaviorSanitizer.
#
# Usage:
#   GLORIOUS=/path/to/glorious2 sh tests/ci/fuzz-diff.sh
#   FUZZ_N=50 FUZZ_SEED=42 ASAN_N=10 GLORIOUS=/path/to/glorious2 sh tests/ci/fuzz-diff.sh
#   FUZZ_ONLY=7 KEEP_FAIL=1 GLORIOUS=/path/to/glorious2 sh tests/ci/fuzz-diff.sh
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
lib=${GLORIOUS_LIBRARY:-$root/library}
rt_a=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt_a"

FUZZ_N=${FUZZ_N:-30}
FUZZ_SEED=${FUZZ_SEED:-20261210}
ASAN_N=${ASAN_N:-8}
FUZZ_ONLY=${FUZZ_ONLY:-}
KEEP_FAIL=${KEEP_FAIL:-0}
CC=${CC:-clang}

if [ ! -x "$G" ]; then
    echo "error: compiler not found at $G (set GLORIOUS=/path/to/glorious2)" >&2
    exit 1
fi
if ! command -v python3 >/dev/null 2>&1; then
    echo "error: python3 is required for ci/fuzz-diff.sh" >&2
    exit 1
fi
if ! command -v "$CC" >/dev/null 2>&1; then
    echo "error: $CC is required for C99 + sanitizer differential checks" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-fuzz-diff.XXXXXX")
failed_keep=0
cleanup() {
    if [ "$failed_keep" = "0" ] || [ "$KEEP_FAIL" = "0" ]; then
        rm -rf "$work"
    else
        echo "Repro artifacts preserved in: $work" >&2
    fi
}
trap cleanup EXIT

mkdir -p "$work/cases" "$work/cache" "$work/bin"
export XDG_CACHE_HOME="$work/cache"
export GLORIOUS_CACHE_DIR="$work/cache"

echo "=== [1/4] Generating $FUZZ_N deterministic Glorious programs (seed=$FUZZ_SEED) ==="
python3 - "$work/cases" "$FUZZ_N" "$FUZZ_SEED" <<'PYEOF'
import os, sys, random

out_dir = sys.argv[1]
n_cases = int(sys.argv[2])
base_seed = int(sys.argv[3])

def gen_expr(rng, vars_avail, depth=0):
    if depth >= 2 or rng.random() < 0.35:
        if vars_avail and rng.random() < 0.7:
            return rng.choice(vars_avail)
        return str(rng.randint(-17, 29))
    op = rng.choice(["+", "-", "*", "band", "bor", "bxor", "shl", "shr", "div", "rem"])
    a = gen_expr(rng, vars_avail, depth + 1)
    b = gen_expr(rng, vars_avail, depth + 1)
    if op in ("+", "-", "*"):
        # Keep operands bounded to avoid signed i64 overflow traps
        return f"(({a}) % 1000 {op} ({b}) % 1000)"
    if op == "band":
        return f"int_and(({a}), ({b}))"
    if op == "bor":
        return f"int_or(({a}) % 4096, ({b}) % 4096)"
    if op == "bxor":
        return f"int_xor(({a}), ({b}))"
    if op == "shl":
        sh = rng.randint(1, 5)
        return f"int_shl(({a}) % 1024, {sh})"
    if op == "shr":
        sh = rng.randint(1, 4)
        return f"int_shr(({a}), {sh})"
    if op == "div":
        d = rng.choice([2, 3, 5, 7, 11, -3, -5])
        return f"(({a}) / {d})"
    d = rng.choice([3, 5, 7, 13, 17])
    return f"(({a}) % {d})"

def gen_program(idx):
    rng = random.Random(base_seed * 10007 + idx * 7919 + 13)
    k1 = rng.randint(2, 19)
    k2 = rng.randint(3, 23)
    k3 = rng.randint(5, 31)
    loop_n = rng.randint(6, 22)
    rec_n = rng.randint(5, 11)
    arr_vals = [rng.randint(-50, 80) for _ in range(6)]
    vec_n = rng.randint(5, 16)
    e1 = gen_expr(rng, ["a", "b", "c"], 0)
    e2 = gen_expr(rng, ["x", "y"], 0)
    eff_limit = rng.randint(3, 9)
    abort_at = rng.randint(2, eff_limit + 2)
    lin_bias = rng.randint(10, 99)
    exit_mod = rng.choice([0, 0, 0, 1, 7, 13])  # test both 0 and non-zero exit codes
    use_f64 = (idx % 3 == 0)

    # Rotate feature emphasis while combining multiple subsystems in every single case
    lines = []
    lines.append(f"// Differential fuzz case #{idx} (seed={base_seed})")
    lines.append("use std::intrinsics::*;")
    lines.append("use std::vec::{Vec};")
    lines.append("use std::host::{run_host, println, exit};")
    lines.append("")
    # 1. Nested structs + methods
    lines.append("struct Inner { p: i64, q: i64 }")
    lines.append("impl Use<[0, *]> for Inner {}")
    lines.append("struct Outer { a: Inner, b: Inner, tag: i64 }")
    lines.append("impl Use<[0, *]> for Outer {}")
    lines.append("")
    lines.append("fn inner_mix(s: Inner) -> i64 {")
    lines.append(f"    let (x, y) = (s.p, s.q);")
    lines.append(f"    {e2}")
    lines.append("}")
    lines.append("fn outer_score(o: &Outer) -> i64 {")
    lines.append(f"    inner_mix(o.a) + inner_mix(o.b) * {k1} + o.tag")
    lines.append("}")
    lines.append("fn bump_outer(o: &mut Outer, d: i64) {")
    lines.append("    o.a.p = o.a.p + d;")
    lines.append("    o.b.q = int_xor(o.b.q, d * 3);")
    lines.append("    o.tag = o.tag + 1")
    lines.append("}")
    lines.append("")
    # 2. Enums + pattern matching
    lines.append("enum Op { Add(i64, i64), Mul(i64, i64), Mix(Inner, i64), Zero }")
    lines.append("impl Use<[0, *]> for Op {}")
    lines.append("fn eval_op(op: Op) -> i64 {")
    lines.append("    match(op) {")
    lines.append("        Op::Add(x, y) => x + y,")
    lines.append("        Op::Mul(x, y) => (x % 200) * (y % 200),")
    lines.append("        Op::Mix(inn, z) => inner_mix(inn) - z,")
    lines.append("        Op::Zero => 0")
    lines.append("    }")
    lines.append("}")
    lines.append("")
    # 3. Checked arithmetic + bitwise (i64 & u32) + recursion
    lines.append("fn arith_mix(a: i64, b: i64, c: i64) -> i64 {")
    lines.append(f"    let u1: u32 = ((a % 500 + 500) as u32);")
    lines.append(f"    let u2: u32 = ((b % 250 + 250) as u32);")
    lines.append(f"    let umix = int_xor(int_shl(u1, 3u32), int_shr(u2, 1u32)) + int_and(u1, u2);")
    lines.append(f"    ({e1}) + (umix as i64)")
    lines.append("}")
    lines.append("fn rec_fold(n: i64, acc: i64) -> i64 {")
    lines.append("    if(n <= 0) { acc }")
    lines.append(f"    else if(n % 2 == 0) {{ rec_fold(n - 1, acc + arith_mix(n, acc % 97, {k2})) }}")
    lines.append(f"    else {{ rec_fold(n - 1, int_xor(acc, n * {k3}) + (n % 5)) }}")
    lines.append("}")
    lines.append("")
    # 4. Closures & higher-order functions
    lines.append("fn apply_fold<F>(n: i64, init: i64, f: F) -> i64 where F: Fn<(i64, i64), Output = i64> {")
    lines.append("    let mut acc = init;")
    lines.append("    let mut i = 0;")
    lines.append("    while({ i < n }) { acc = f(acc, i); i = i + 1 };")
    lines.append("    acc")
    lines.append("}")
    lines.append("")
    # 5. Algebraic effects & handlers (tail-resumptive [1,1] + aborting [0,0])
    lines.append("effect Accum { [1, 1] add_val(x: i64) -> i64 }")
    lines.append("effect Stop { [0, 0] bail(code: i64) -> ! }")
    lines.append("fn run_effects(limit: i64, stop_at: i64) -> i64 / {Accum, Stop} {")
    lines.append("    let mut i = 0;")
    lines.append("    let mut last = 0;")
    lines.append("    while({ i < limit }) {")
    lines.append("        if(i == stop_at) { bail(last + i * 11) } else { () };")
    lines.append(f"        last = add_val(i * {k1} + {k2});")
    lines.append("        i = i + 1")
    lines.append("    };")
    lines.append("    last")
    lines.append("}")
    lines.append("")
    # 6. Linear Use<[1, 1]> and affine Use<[0, 1]> values
    lines.append("struct LinTok { val: i64 }")
    lines.append("impl Use<[1, 1]> for LinTok {}")
    lines.append("fn consume_lin(t: LinTok, scale: i64) -> i64 {")
    lines.append("    let LinTok { val } = t;")
    lines.append("    val * scale + 1")
    lines.append("}")
    lines.append("struct AffTok { val: i64 }")
    lines.append("impl Use<[0, 1]> for AffTok {}")
    lines.append("fn maybe_use_aff(a: AffTok, flag: Bool) -> i64 {")
    lines.append("    if(flag) { let AffTok { val } = a; val + 7 } else { 0 }")
    lines.append("}")
    lines.append("")
    # 7. Arrays & Vecs
    lines.append("fn vec_and_arr_test(seed: i64) -> i64 {")
    arr_lit = ", ".join(str(v) for v in arr_vals)
    lines.append(f"    let arr = [{arr_lit}];")
    lines.append("    let mut v: Vec<i64> = Vec::new();")
    lines.append("    let mut i = 0usize;")
    lines.append(f"    while({{ i < {vec_n}usize }}) {{")
    lines.append(f"        let base = arr[i % 6usize];")
    lines.append(f"        Vec::push(&mut v, base + (i as i64) * {k2} + (seed % 31));")
    lines.append("        i = i + 1usize")
    lines.append("    };")
    lines.append("    let mut sum = 0;")
    lines.append("    let mut j = 0usize;")
    lines.append("    while({ j < v.len() }) {")
    lines.append("        if(j % 2usize == 0usize) { v[j] = v[j] + 3 } else { v[j] = v[j] - 1 };")
    lines.append("        sum = sum + v[j];")
    lines.append("        j = j + 1usize")
    lines.append("    };")
    lines.append("    let popped = match(Vec::pop(&mut v)) { Some(x) => x, None => 0 };")
    lines.append("    sum + popped * 2 + (v.len() as i64)")
    lines.append("}")
    lines.append("")
    if use_f64:
        lines.append("fn fp_check(n: i64) -> i64 {")
        lines.append("    let mut acc = 1.25f64;")
        lines.append("    let mut i = 1;")
        lines.append("    while({ i <= n }) {")
        lines.append("        acc = acc + (i as f64) * 0.5f64 - 0.125f64;")
        lines.append("        i = i + 1")
        lines.append("    };")
        lines.append("    (acc * 8.0f64) as i64")
        lines.append("}")
        lines.append("")
    # main()
    lines.append("fn main() {")
    lines.append("    run_host({")
    lines.append(f"        let mut o = Outer {{ a: Inner {{ p: {k1}, q: {k2} }}, b: Inner {{ p: {k3}, q: -{k1} }}, tag: {idx} }};")
    lines.append(f"        let mut s_acc = outer_score(&o);")
    lines.append("        let mut li = 0;")
    lines.append(f"        while({{ li < {loop_n} }}) {{")
    lines.append("            bump_outer(&mut o, li - 3);")
    lines.append("            let op = if(li % 4 == 0) { Op::Add(o.a.p, li) }")
    lines.append("                else if(li % 4 == 1) { Op::Mul(o.b.p, li + 2) }")
    lines.append("                else if(li % 4 == 2) { Op::Mix(o.a, li * 3) }")
    lines.append("                else { Op::Zero };")
    lines.append("            s_acc = s_acc + eval_op(op);")
    lines.append("            li = li + 1")
    lines.append("        };")
    lines.append(f"        let r_val = rec_fold({rec_n}, s_acc % 1000);")
    lines.append(f"        let cap = {k1} + (r_val % 19);")
    lines.append(f"        let hof_val = apply_fold({loop_n}, 7, fn(a: i64, b: i64) -> i64 {{ int_xor(a + cap, b * {k2} + 1) }});")
    lines.append("        let mut state = 0;")
    lines.append("        let eff_val = handle {")
    lines.append("            handle {")
    lines.append(f"                run_effects({eff_limit}, {abort_at})")
    lines.append("            }() { x => x, bail(code) => code + 1000 }")
    lines.append("        }() { x => x + state, add_val(v) => state = state + v; state };")
    lines.append(f"        let tok = LinTok {{ val: (s_acc % 100) + {lin_bias} }};")
    lines.append(f"        let lin_val = if(r_val % 2 == 0) {{ consume_lin(tok, 3) }} else {{ consume_lin(tok, 5) }};")
    lines.append(f"        let aff_val = maybe_use_aff(AffTok {{ val: {lin_bias} }}, ({idx} % 2) == 0);")
    lines.append("        let va_val = vec_and_arr_test(r_val);")
    if use_f64:
        lines.append(f"        let fp_val: i64 = fp_check({loop_n});")
    else:
        lines.append("        let fp_val: i64 = 0i64;")
    lines.append("        println((String::from(\"s=\") + s_acc + \" r=\" + r_val + \" h=\" + hof_val).as_str());")
    lines.append("        println((String::from(\"e=\") + eff_val + \" l=\" + lin_val + \" a=\" + aff_val + \" v=\" + va_val + \" f=\" + fp_val).as_str());")
    if exit_mod != 0:
        lines.append(f"        exit({exit_mod}i32)")
    else:
        lines.append("        exit(0i32)")
    lines.append("    })")
    lines.append("}")
    return "\n".join(lines) + "\n"

for i in range(n_cases):
    p = os.path.join(out_dir, f"case_{i:03d}.glorious")
    with open(p, "w") as f:
        f.write(gen_program(i))
PYEOF

echo "=== [2/4] Pre-building C99 runtime (normal + ASan/UBSan) ==="
"$G" c --raw-rt "$root/compiler/runtime/rt.glorious" > "$work/rt.c"
"$CC" -O1 -std=c99 -w -c "$work/rt.c" -o "$work/rt.o"
"$CC" -c "$root/compiler/runtime/switch.S" -o "$work/switch.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$work/rt.c" -o "$work/rt_san.o"

echo "=== [3/4] Running 3-way differential testing (LLVM vs x86-64 vs C99) ==="
total=0
passed=0
failed=0
asan_ran=0
asan_passed=0
asan_failed=0

run_prog() {
    bin_p=$1; out_p=$2; err_p=$3
    set +e
    timeout 20 "$bin_p" >"$out_p" 2>"$err_p"
    rc=$?
    set -e
    printf '%s' "$rc"
}

i=0
while [ "$i" -lt "$FUZZ_N" ]; do
    if [ -n "$FUZZ_ONLY" ] && [ "$i" != "$FUZZ_ONLY" ]; then
        i=$((i + 1))
        continue
    fi
    cid=$(printf '%03d' "$i")
    src="$work/cases/case_${cid}.glorious"
    d="$work/run_${cid}"
    mkdir -p "$d"
    total=$((total + 1))

    # 1. LLVM native
    if ! "$G" native "$src" -o "$d/prog_llvm" >"$d/llvm.comp" 2>&1; then
        echo "FAIL [case_$cid LLVM compile]:"
        head -n 20 "$d/llvm.comp"
        failed=$((failed + 1)); failed_keep=1; i=$((i + 1)); continue
    fi
    rc_llvm=$(run_prog "$d/prog_llvm" "$d/llvm.out" "$d/llvm.err")

    # 2. Direct x86-64 ELF backend
    if ! GLORIOUS_BACKEND=x86 "$G" native "$src" -o "$d/prog_x86" >"$d/x86.comp" 2>&1; then
        echo "FAIL [case_$cid x86 compile]:"
        head -n 20 "$d/x86.comp"
        failed=$((failed + 1)); failed_keep=1; i=$((i + 1)); continue
    fi
    rc_x86=$(run_prog "$d/prog_x86" "$d/x86.out" "$d/x86.err")

    # 3. C99 backend
    if ! "$G" c "$src" >"$d/prog.c" 2>"$d/c.emit"; then
        echo "FAIL [case_$cid C99 emit]:"
        head -n 20 "$d/c.emit"
        failed=$((failed + 1)); failed_keep=1; i=$((i + 1)); continue
    fi
    if ! "$CC" -O1 -std=c99 -w -fuse-ld=lld "$d/prog.c" "$work/rt.o" "$work/switch.o" -lpthread -ldl -lm -o "$d/prog_c" >"$d/c.comp" 2>&1; then
        echo "FAIL [case_$cid C99 clang]:"
        head -n 20 "$d/c.comp"
        failed=$((failed + 1)); failed_keep=1; i=$((i + 1)); continue
    fi
    rc_c=$(run_prog "$d/prog_c" "$d/c.out" "$d/c.err")

    # Compare exit codes & stdout across all 3 backends
    case_ok=1
    if [ "$rc_llvm" != "$rc_x86" ] || ! cmp -s "$d/llvm.out" "$d/x86.out"; then
        echo "FAIL [case_$cid DIFF LLVM vs x86]: rc_llvm=$rc_llvm rc_x86=$rc_x86"
        diff -u "$d/llvm.out" "$d/x86.out" | head -n 20 || true
        case_ok=0
    fi
    if [ "$rc_llvm" != "$rc_c" ] || ! cmp -s "$d/llvm.out" "$d/c.out"; then
        echo "FAIL [case_$cid DIFF LLVM vs C99]: rc_llvm=$rc_llvm rc_c=$rc_c"
        diff -u "$d/llvm.out" "$d/c.out" | head -n 20 || true
        case_ok=0
    fi

    if [ "$case_ok" = "1" ]; then
        passed=$((passed + 1))
    else
        failed=$((failed + 1))
        failed_keep=1
    fi

    # 4. ASan + UBSan check on first ASAN_N cases
    if [ "$asan_ran" -lt "$ASAN_N" ]; then
        asan_ran=$((asan_ran + 1))
        if ! "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -fuse-ld=lld \
            "$d/prog.c" "$work/rt_san.o" "$work/switch.o" -lpthread -ldl -lm -o "$d/prog_san" >"$d/san.comp" 2>&1; then
            echo "FAIL [case_$cid ASan/UBSan build]:"
            head -n 20 "$d/san.comp"
            asan_failed=$((asan_failed + 1)); failed_keep=1
        else
            set +e
            ASAN_OPTIONS="detect_leaks=0:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
                timeout 20 "$d/prog_san" >"$d/san.out" 2>"$d/san.err"
            rc_san=$?
            set -e
            if [ "$rc_san" != "$rc_llvm" ] || ! cmp -s "$d/llvm.out" "$d/san.out" || grep -qE "ERROR: AddressSanitizer|runtime error:" "$d/san.err"; then
                echo "FAIL [case_$cid ASan/UBSan]: rc_san=$rc_san rc_llvm=$rc_llvm"
                head -n 30 "$d/san.err"
                asan_failed=$((asan_failed + 1)); failed_keep=1
            else
                asan_passed=$((asan_passed + 1))
            fi
        fi
    fi

    i=$((i + 1))
done

echo "=== [4/4] Differential Fuzzer Summary ==="
echo "DIFF 3-WAY (LLVM vs x86 vs C99): $passed/$total passed ($failed failed) [seed=$FUZZ_SEED]"
echo "SANITIZERS (ASan + UBSan):       $asan_passed/$asan_ran passed ($asan_failed failed)"
[ "$failed" -eq 0 ] && [ "$asan_failed" -eq 0 ]
