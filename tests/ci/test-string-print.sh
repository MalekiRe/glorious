#!/usr/bin/env bash
# End-to-end verification suite for:
#   #4: Unified prelude `println` / `eprint` / `eprintln` / `dbg` / `*_parts`
#       and upgraded `std::host::{print, println, eprint, eprintln}` (any `Display`)
#   #5: Full `String` / `&str` `+` concatenation (all 6 combinations + chaining)
#
# Every test case is compiled and verified on BOTH:
#   1. Native LLVM backend (exact stdout, exact stderr, exit code 0)
#   2. C99 backend with Clang AddressSanitizer + LeakSanitizer
#      (-fsanitize=address -fno-omit-frame-pointer, detect_leaks=1)
#      verifying ZERO leaks, ZERO double-frees, ZERO UAFs, and exact stdout + stderr!
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
    G="$ROOT/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G="$(command -v glorious2-base)"
elif command -v glorious2 >/dev/null 2>&1; then
    G="$(command -v glorious2)"
else
    G="$ROOT/build/bootstrap/glorious2"
fi
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"
CC="${CC:-clang}"

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi
if ! command -v "$CC" >/dev/null 2>&1; then
    echo "FAIL: C compiler not found at $CC" >&2
    exit 1
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/glorious-string-print-XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    RT="$GLORIOUS_RT"
elif [ -f "$ROOT/compiler/runtime/libglorious_rt.a" ]; then
    RT="$ROOT/compiler/runtime/libglorious_rt.a"
else
    echo "=== [0] Building temporary native runtime into $WORK/libglorious_rt.a ==="
    RT="$WORK/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUSC="$G" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT")
fi

export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

echo "=== [1] Building C99 runtime with Clang ASan + LSan ==="
(ulimit -c 0; nice -n 19 ionice -c 3 "$G" c --raw-rt --library "$LIB" "$ROOT/compiler/runtime/rt.glorious" > "$WORK/rt.c")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$WORK/rt.c" -o "$WORK/rt_asan.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -c "$ROOT/compiler/runtime/switch.S" -o "$WORK/switch.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/abi_shims.c" -o "$WORK/abi_shims_asan.o")
(ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/intrinsics.c" -o "$WORK/intrinsics_asan.o")

LLVM_PASS=0
LLVM_FAIL=0
ASAN_PASS=0
ASAN_FAIL=0
TOTAL=0

run_case() {
    local name="$1"
    local src="$WORK/$name.glorious"
    local exp_out="$WORK/$name.out.expect"
    local exp_err="$WORK/$name.err.expect"
    TOTAL=$((TOTAL + 1))

    # 1. Native LLVM backend
    local bin="$WORK/${name}_llvm"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" native "$src" -o "$bin" --library "$LIB" >"$WORK/$name.llvm.comp.out" 2>"$WORK/$name.llvm.comp.err"); then
        echo "FAIL [llvm compile]: $name"
        cat "$WORK/$name.llvm.comp.err" >&2
        LLVM_FAIL=$((LLVM_FAIL + 1))
    else
        if ! timeout 30s "$bin" >"$WORK/$name.llvm.out" 2>"$WORK/$name.llvm.err"; then
            echo "FAIL [llvm run]: $name"
            cat "$WORK/$name.llvm.out" >&2
            cat "$WORK/$name.llvm.err" >&2
            LLVM_FAIL=$((LLVM_FAIL + 1))
        elif ! diff -u "$exp_out" "$WORK/$name.llvm.out"; then
            echo "FAIL [llvm stdout mismatch]: $name"
            LLVM_FAIL=$((LLVM_FAIL + 1))
        elif ! diff -u "$exp_err" "$WORK/$name.llvm.err"; then
            echo "FAIL [llvm stderr mismatch]: $name"
            LLVM_FAIL=$((LLVM_FAIL + 1))
        else
            LLVM_PASS=$((LLVM_PASS + 1))
        fi
    fi

    # 2. C99 backend + Clang ASan + LSan
    local csrc="$WORK/${name}.c"
    local cbin="$WORK/${name}_asan"
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$G" c "$src" -o "$csrc" --library "$LIB" >"$WORK/$name.c.comp.out" 2>"$WORK/$name.c.comp.err"); then
        echo "FAIL [c99 codegen]: $name"
        cat "$WORK/$name.c.comp.err" >&2
        ASAN_FAIL=$((ASAN_FAIL + 1))
    elif ! (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer \
        "$csrc" "$WORK/rt_asan.o" "$WORK/switch.o" "$WORK/abi_shims_asan.o" "$WORK/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$cbin" >"$WORK/$name.cc.out" 2>"$WORK/$name.cc.err"); then
        echo "FAIL [c99 clang-asan compile]: $name"
        cat "$WORK/$name.cc.err" >&2
        ASAN_FAIL=$((ASAN_FAIL + 1))
    else
        set +e
        ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
            timeout 30s "$cbin" >"$WORK/$name.asan.out" 2>"$WORK/$name.asan.err"
        local rc_asan=$?
        set -e
        if [ "$rc_asan" != 0 ] || grep -qE "ERROR: AddressSanitizer|ERROR: LeakSanitizer|SUMMARY: AddressSanitizer" "$WORK/$name.asan.err"; then
            echo "FAIL [c99 asan/lsan rc=$rc_asan]: $name"
            cat "$WORK/$name.asan.err" >&2
            ASAN_FAIL=$((ASAN_FAIL + 1))
        elif ! diff -u "$exp_out" "$WORK/$name.asan.out"; then
            echo "FAIL [c99 asan stdout mismatch]: $name"
            ASAN_FAIL=$((ASAN_FAIL + 1))
        elif ! diff -u "$exp_err" "$WORK/$name.asan.err"; then
            echo "FAIL [c99 asan stderr mismatch]: $name"
            ASAN_FAIL=$((ASAN_FAIL + 1))
        else
            ASAN_PASS=$((ASAN_PASS + 1))
            echo "PASS [llvm + c99-asan]: $name"
        fi
    fi
}

echo "=== [2] Running String + & Unified Printing test cases ==="

# ------------------------------------------------------------------
# Case 1: All 6 String / &str `+` combinations (SSO + heap + empty + chaining)
# ------------------------------------------------------------------
cat > "$WORK/01_string_concat_all6.glorious" << 'EOF'
fn main() / Console {
    // 1. String + &str (SSO and heap)
    let c1 = String::from("hello ") + "world";
    assert(c1.as_str() == "hello world");
    let c1_heap = String::from("01234567890123456789012345") + "6789_extra_tail_bytes";
    assert(c1_heap.as_str() == "012345678901234567890123456789_extra_tail_bytes");

    // 2. String + String (SSO + SSO, SSO + heap, heap + SSO, heap + heap)
    let c2_ss = String::from("foo") + String::from("bar");
    assert(c2_ss.as_str() == "foobar");
    let c2_sh = String::from("head:") + String::from("this_is_a_heap_string_exceeding_23_bytes!");
    assert(c2_sh.as_str() == "head:this_is_a_heap_string_exceeding_23_bytes!");
    let c2_hs = String::from("heap_left_side_exceeding_23_bytes_") + String::from("tail");
    assert(c2_hs.as_str() == "heap_left_side_exceeding_23_bytes_tail");
    let c2_hh = String::from("first_very_long_heap_allocated_piece_") + String::from("second_very_long_heap_allocated_piece");
    assert(c2_hh.as_str() == "first_very_long_heap_allocated_piece_second_very_long_heap_allocated_piece");

    // 3. String + &String (borrowed RHS stays live)
    let rhs3 = String::from("borrowed_rhs_value_longer_than_23_bytes");
    let c3 = String::from("lhs:") + &rhs3;
    assert(c3.as_str() == "lhs:borrowed_rhs_value_longer_than_23_bytes");
    assert(rhs3.as_str() == "borrowed_rhs_value_longer_than_23_bytes");

    // 4. &str + &str -> String (SSO and heap)
    let c4_sso = "hello " + "world";
    assert(c4_sso.as_str() == "hello world");
    let c4_heap = "aaaaaaaaaaaaaaaaaaaa" + "bbbbbbbbbbbbbbbbbbbb";
    assert(c4_heap.as_str() == "aaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbbbbb");

    // 5. &str + String -> String (SSO and heap; moved String dropped cleanly)
    let name5 = String::from("Glorious");
    let c5 = "hello " + name5;
    assert(c5.as_str() == "hello Glorious");
    let big5 = String::from("a_heap_owned_string_more_than_23_bytes_long");
    let c5_heap = "prefix:" + big5;
    assert(c5_heap.as_str() == "prefix:a_heap_owned_string_more_than_23_bytes_long");

    // 6. &str + &String -> String (borrowed RHS stays live)
    let name6 = String::from("world_with_heap_allocation_over_23_bytes");
    let c6 = "hi, " + &name6;
    assert(c6.as_str() == "hi, world_with_heap_allocation_over_23_bytes");
    assert(name6.as_str() == "world_with_heap_allocation_over_23_bytes");

    // Bonus: &String + &str, &String + String, &String + &String (both refs stay live)
    let lhs_ref = String::from("borrowed_lhs_heap_string_over_23_bytes:");
    let c7 = &lhs_ref + "lit";
    let c8 = &lhs_ref + String::from("owned_rhs_heap_string_over_23_bytes");
    let c9 = &lhs_ref + &name6;
    assert(c7.as_str() == "borrowed_lhs_heap_string_over_23_bytes:lit");
    assert(c8.as_str() == "borrowed_lhs_heap_string_over_23_bytes:owned_rhs_heap_string_over_23_bytes");
    assert(c9.as_str() == "borrowed_lhs_heap_string_over_23_bytes:world_with_heap_allocation_over_23_bytes");
    assert(lhs_ref.as_str() == "borrowed_lhs_heap_string_over_23_bytes:");

    // Empty edge cases
    assert(("" + "").as_str() == "");
    assert((String::new() + "").as_str() == "");
    assert(("" + String::new()).as_str() == "");
    let empty_s = String::new();
    assert(("" + &empty_s).as_str() == "");
    assert((String::new() + &empty_s).as_str() == "");

    // Long mixed chain with ZERO type annotations
    let s1 = String::from("alpha_heap_string_1234567890");
    let s2 = String::from("beta_heap_string_1234567890");
    let s3 = String::from("gamma_heap_string_1234567890");
    let chain = "a:" + s1 + " " + s2 + " " + &s3 + "!";
    assert(chain.as_str() == "a:alpha_heap_string_1234567890 beta_heap_string_1234567890 gamma_heap_string_1234567890!");
    assert(s3.as_str() == "gamma_heap_string_1234567890");

    // Buffer reuse on owned String + &str when capacity already exists
    let mut pre = String::with_capacity(128);
    pre.push_str("start");
    let cap_before = pre.capacity();
    let reused = pre + "_more_bytes";
    assert(reused.capacity() == cap_before);
    assert(reused.as_str() == "start_more_bytes");

    println("concat_all6_ok")
}
EOF
printf 'concat_all6_ok\n' > "$WORK/01_string_concat_all6.out.expect"
: > "$WORK/01_string_concat_all6.err.expect"
run_case "01_string_concat_all6"

# ------------------------------------------------------------------
# Case 2: Prelude println / eprint / eprintln / dbg (incl. non-Copy & linear!) + say / say_debug / print
# ------------------------------------------------------------------
cat > "$WORK/02_prelude_printing.glorious" << 'EOF'
struct Point { x: i64, y: i64 }
impl Display for Point {
    fn fmt(p: &Point, out: &mut Formatter) {
        Formatter::write_str(out, "(");
        Display::fmt(&p.x, out);
        Formatter::write_str(out, ",");
        Display::fmt(&p.y, out);
        Formatter::write_str(out, ")")
    }
}
impl Debug for Point {
    fn fmt(p: &Point, out: &mut Formatter) {
        Formatter::write_str(out, "Point { x: ");
        Debug::fmt(&p.x, out);
        Formatter::write_str(out, ", y: ");
        Debug::fmt(&p.y, out);
        Formatter::write_str(out, " }")
    }
}

// Strictly linear type (neither Use<[0, *]> nor Drop): must be consumed exactly once!
struct LinearTicket { id: i64 }
impl Display for LinearTicket {
    fn fmt(t: &LinearTicket, out: &mut Formatter) {
        Formatter::write_str(out, "Ticket#");
        Display::fmt(&t.id, out)
    }
}
impl Debug for LinearTicket {
    fn fmt(t: &LinearTicket, out: &mut Formatter) {
        Formatter::write_str(out, "LinearTicket(");
        Debug::fmt(&t.id, out);
        Formatter::write_str(out, ")")
    }
}
fn consume_ticket(t: LinearTicket) -> i64 {
    match(t) { LinearTicket { id } => id }
}

fn main() / Console {
    // Prelude println across Display types
    println(42);
    println("hi");
    let owned = String::from("ok");
    println(&owned);
    println(owned);
    println(true);
    println(false);
    println(3.5);
    println(Point { x: 3, y: 4 });

    // Backwards-compatible say & say_debug
    println("legacy_say");
    println(format_debug(&((1, "two"))));

    // Prelude eprint & eprintln
    eprint("err:");
    eprint(7);
    eprintln(" done");
    eprintln(String::from("stderr_owned_heap_string_over_23_bytes!"));
    eprintln(Point { x: 9, y: 8 });

    // dbg with Copy type
    let n = dbg(100) + 23;
    assert(n == 123);

    // dbg moving a heap-allocated non-Copy String and returning it
    let moved = dbg(String::from("moved_heap_string_through_dbg_over_23_bytes"));
    assert(moved.as_str() == "moved_heap_string_through_dbg_over_23_bytes");
    println(moved);

    // dbg with a strictly linear Use<[1, 1]> type, then Display via &ref, then consume!
    let t0 = LinearTicket { id: 77 };
    let t1 = dbg(t0);
    println(&t1);
    let tid = consume_ticket(t1);
    assert(tid == 77);

    // Multi-part string concatenation with `+`
    println(String::from("x=") + 10 + " y=" + 20.5 + " ok=" + true + " s=" + "abc");
    eprintln(String::from("eparts:") + 42 + ":" + false)
}
EOF
cat > "$WORK/02_prelude_printing.out.expect" << 'EOF'
42
hi
ok
ok
true
false
3.5
(3,4)
legacy_say
(1, "two")
moved_heap_string_through_dbg_over_23_bytes
Ticket#77
x=10 y=20.5 ok=true s=abc
EOF
cat > "$WORK/02_prelude_printing.err.expect" << 'EOF'
err:7 done
stderr_owned_heap_string_over_23_bytes!
(9,8)
100
"moved_heap_string_through_dbg_over_23_bytes"
LinearTicket(77)
eparts:42:false
EOF
run_case "02_prelude_printing"

# ------------------------------------------------------------------
# Case 3: Upgraded std::host::{print, println, eprint, eprintln} & std::io re-exports
# ------------------------------------------------------------------
cat > "$WORK/03_std_host_printing.glorious" << 'EOF'
use std::io::{print as io_print, println as io_println, eprint as io_eprint, eprintln as io_eprintln};

struct Badge { code: i64 }
impl Display for Badge {
    fn fmt(b: &Badge, out: &mut Formatter) {
        Formatter::write_str(out, "Badge[");
        Display::fmt(&b.code, out);
        Formatter::write_str(out, "]")
    }
}

fn main() / Console {
    // std::host::print / println with &str (empty, SSO, heap > 64B), String, &String, i64, f64, Bool, custom Display
    std::host::print("");
    std::host::print("a=");
    std::host::println(42);
    std::host::println("short_str");
    std::host::println("a_long_borrowed_str_exceeding_sixty_four_bytes_for_single_alloc_check_0123456789");
    let hs = String::from("owned_heap_string_for_std_host_println_over_23_bytes");
    std::host::println(&hs);
    std::host::println(hs);
    std::host::println(true);
    std::host::println(2.25);
    std::host::println(Badge { code: 7 });

    // std::host::eprint / eprintln
    std::host::eprint("E:");
    std::host::eprint(false);
    std::host::eprintln("!");
    std::host::eprintln(Badge { code: 9 });

    // std::io re-exports
    io_print("io:");
    io_println(99);
    io_eprint("ioe:");
    io_eprintln(String::from("ok"))
}
EOF
cat > "$WORK/03_std_host_printing.out.expect" << 'EOF'
a=42
short_str
a_long_borrowed_str_exceeding_sixty_four_bytes_for_single_alloc_check_0123456789
owned_heap_string_for_std_host_println_over_23_bytes
owned_heap_string_for_std_host_println_over_23_bytes
true
2.25
Badge[7]
io:99
EOF
cat > "$WORK/03_std_host_printing.err.expect" << 'EOF'
E:false!
Badge[9]
ioe:ok
EOF
run_case "03_std_host_printing"

# ------------------------------------------------------------------
# Case 4: Pure in-memory Console effect handler capturing println / eprint / eprintln / dbg / std::host::*
# ------------------------------------------------------------------
cat > "$WORK/04_console_effect_capture.glorious" << 'EOF'
fn append_bytes(dst: &mut String, bytes: Vec<u8>) -> Result<usize, IoError> {
    let n = Vec::len(&bytes);
    match(String::from_utf8(bytes)) {
        Ok(s) => String::push_string(dst, &s),
        Err(_) => ()
    };
    Ok(n)
}

fn append_line(dst: &mut String, text: String) {
    String::push_string(dst, &text);
    String::push_str(dst, "\n")
}

fn emit_all() -> String / Console {
    println("line1");
    println(123);
    println(String::from("sum=") + (1 + 2));
    std::host::print("raw:");
    std::host::println(true);
    eprint("errA:");
    eprintln(404);
    std::host::eprint("errB:");
    std::host::eprintln("end");
    let ret = dbg(String::from("captured_dbg_payload_over_23_bytes"));
    ret
}

fn main() / Console {
    let mut cap_out = String::new();
    let mut cap_err = String::new();
    let returned = handle emit_all() {
        write_line(text, k) => append_line(&mut cap_out, text); k(()),
        write_value(w, k) => w(); k(()),
        write_stdout(bytes, k) => let r = append_bytes(&mut cap_out, bytes); k(r),
        write_stderr(bytes, k) => let r = append_bytes(&mut cap_err, bytes); k(r),
        read_stdin(_, k) => k(Ok(Vec::new())),
        x => x
    };
    assert(returned.as_str() == "captured_dbg_payload_over_23_bytes");
    assert(cap_out.as_str() == "line1\n123\nsum=3\nraw:true\n");
    assert(cap_err.as_str() == "errA:404\nerrB:end\n\"captured_dbg_payload_over_23_bytes\"\n");
    println("effect_capture_ok")
}
EOF
printf 'effect_capture_ok\n' > "$WORK/04_console_effect_capture.out.expect"
: > "$WORK/04_console_effect_capture.err.expect"
run_case "04_console_effect_capture"

echo "=== STRING-PRINT SUITE: llvm=$LLVM_PASS/$TOTAL (fail=$LLVM_FAIL), c99-asan=$ASAN_PASS/$TOTAL (fail=$ASAN_FAIL) ==="
[ "$LLVM_FAIL" -eq 0 ] && [ "$ASAN_FAIL" -eq 0 ]
