#!/bin/sh
# End-to-end test suite for structural drop glue across aggregates,
# temporaries, unused by-value parameters, moves, overwrites, early exits,
# and custom impl Drop + field drops.
#
# Every test case is compiled and verified on:
#   1. Native LLVM backend (exact destructor log & exit code)
#   2. C99 backend with Clang AddressSanitizer + LeakSanitizer
#      (-fsanitize=address -fno-omit-frame-pointer, detect_leaks=1)
#      verifying ZERO leaks, ZERO double-frees, ZERO UAFs, and exact output!
#
# Respects GLORIOUS, GLORIOUS_LIBRARY, GLORIOUS_RT, and CC environment variables.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
G=${GLORIOUS:-$root/build/bootstrap/glorious2}
if [ ! -x "$G" ] && [ -x /home/malek/.local/bin/glorious2-base ]; then
    G=/home/malek/.local/bin/glorious2-base
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}
CC=${CC:-clang}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi
if ! command -v "$CC" >/dev/null 2>&1; then
    echo "FAIL: C compiler not found at $CC" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-drop-glue-XXXXXX")
trap 'rm -rf "$work"' EXIT

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

echo "=== Building C99 runtime with Clang ASan ==="
"$G" c --raw-rt "$root/compiler/runtime/rt.glorious" > "$work/rt.c"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$work/rt.c" -o "$work/rt_asan.o"
"$CC" -c "$root/compiler/runtime/switch.S" -o "$work/switch.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$root/compiler/runtime/abi_shims.c" -o "$work/abi_shims_asan.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer -c "$root/compiler/runtime/intrinsics.c" -o "$work/intrinsics_asan.o"

llvm_pass=0
llvm_fail=0
asan_pass=0
asan_fail=0
total=0

run_case() {
    name=$1
    src="$work/$name.glorious"
    exp="$work/$name.expect"
    total=$((total + 1))

    # 1. Native LLVM backend
    bin="$work/${name}_llvm"
    if ! "$G" native "$src" -o "$bin" --library "$lib" >"$work/$name.llvm.comp.out" 2>"$work/$name.llvm.comp.err"; then
        echo "FAIL [llvm compile]: $name"
        cat "$work/$name.llvm.comp.err" >&2
        llvm_fail=$((llvm_fail + 1))
    else
        if ! timeout 30s "$bin" >"$work/$name.llvm.out" 2>"$work/$name.llvm.err"; then
            echo "FAIL [llvm run]: $name"
            cat "$work/$name.llvm.out" >&2
            cat "$work/$name.llvm.err" >&2
            llvm_fail=$((llvm_fail + 1))
        elif ! diff -u "$exp" "$work/$name.llvm.out"; then
            echo "FAIL [llvm output mismatch]: $name"
            llvm_fail=$((llvm_fail + 1))
        else
            llvm_pass=$((llvm_pass + 1))
        fi
    fi

    # 2. C99 backend + Clang ASan + LSan
    csrc="$work/${name}.c"
    cbin="$work/${name}_asan"
    if ! "$G" c "$src" -o "$csrc" --library "$lib" >"$work/$name.c.comp.out" 2>"$work/$name.c.comp.err"; then
        echo "FAIL [c99 codegen]: $name"
        cat "$work/$name.c.comp.err" >&2
        asan_fail=$((asan_fail + 1))
    elif ! "$CC" -O1 -std=c99 -w -g -fsanitize=address -fno-omit-frame-pointer \
        "$csrc" "$work/rt_asan.o" "$work/switch.o" "$work/abi_shims_asan.o" "$work/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$cbin" >"$work/$name.cc.out" 2>"$work/$name.cc.err"; then
        echo "FAIL [c99 clang-asan compile]: $name"
        cat "$work/$name.cc.err" >&2
        asan_fail=$((asan_fail + 1))
    else
        set +e
        ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
            timeout 30s "$cbin" >"$work/$name.asan.out" 2>"$work/$name.asan.err"
        rc_asan=$?
        set -e
        if [ "$rc_asan" != 0 ] || grep -qE "ERROR: AddressSanitizer|ERROR: LeakSanitizer|SUMMARY: AddressSanitizer" "$work/$name.asan.err"; then
            echo "FAIL [c99 asan/lsan rc=$rc_asan]: $name"
            cat "$work/$name.asan.err" >&2
            asan_fail=$((asan_fail + 1))
        elif ! diff -u "$exp" "$work/$name.asan.out"; then
            echo "FAIL [c99 asan output mismatch]: $name"
            asan_fail=$((asan_fail + 1))
        else
            asan_pass=$((asan_pass + 1))
            echo "PASS [llvm + c99-asan]: $name"
        fi
    fi
}

# ------------------------------------------------------------------ 1. Direct Drop
cat > "$work/01_direct_drop.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
impl Spy {
    fn new(id: i64) -> Spy { Spy { id: id } }
}
fn main() {
    let a = Spy::new(1);
    {
        let b = Spy::new(2);
        let c = Spy::new(3);
        println(100)
    };
    println(200)
}
EOF
cat > "$work/01_direct_drop.expect" << 'EOF'
100
3
2
200
1
EOF
run_case 01_direct_drop

# ------------------------------------------------------------------ 2. Struct field Drop (no explicit impl Drop)
cat > "$work/02_struct_field.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
struct Holder { d: Spy, n: i64 }
struct Pair { a: Spy, b: Spy }
fn main() {
    {
        let h = Holder { d: Spy { id: 10 }, n: 99 };
        println(h.n)
    };
    {
        let p = Pair { a: Spy { id: 20 }, b: Spy { id: 21 } };
        println(100)
    };
    println(999)
}
EOF
cat > "$work/02_struct_field.expect" << 'EOF'
99
10
100
21
20
999
EOF
run_case 02_struct_field

# ------------------------------------------------------------------ 3. Nested struct Drop (3 levels)
cat > "$work/03_nested_struct.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
struct Inner { d: Spy }
struct Mid { inner: Inner, tag: Spy }
struct Outer { mid: Mid, tail: Spy }
fn main() {
    {
        let o = Outer {
            mid: Mid { inner: Inner { d: Spy { id: 1 } }, tag: Spy { id: 2 } },
            tail: Spy { id: 3 }
        };
        println(0)
    };
    println(99)
}
EOF
cat > "$work/03_nested_struct.expect" << 'EOF'
0
3
2
1
99
EOF
run_case 03_nested_struct

# ------------------------------------------------------------------ 4. Tuple & Fixed Array (unrolled + loop N>32)
cat > "$work/04_tuple_and_array.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
fn main() {
    {
        let t = (Spy { id: 1 }, Spy { id: 2 }, (Spy { id: 3 }, 42));
        println(t.2.1)
    };
    {
        let arr = [Spy { id: 10 }, Spy { id: 11 }, Spy { id: 12 }];
        println(arr[0].id)
    };
    {
        // Array of 40 heap-allocated Strings exercises the >32 loop drop glue path + LSan check
        let big = [
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa00"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa01"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa02"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa03"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa04"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa05"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa06"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa07"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa08"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa09"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa10"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa11"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa12"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa13"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa14"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa15"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa16"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa17"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa18"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa19"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa20"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa21"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa22"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa23"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa24"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa25"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa26"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa27"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa28"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa29"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa30"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa31"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa32"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa33"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa34"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa35"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa36"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa37"),
            String::from("aaaaaaaaaaaaaaaaaaaaaaaaa38"), String::from("aaaaaaaaaaaaaaaaaaaaaaaaa39")
        ];
        println(big[39].len())
    };
    println(999)
}
EOF
cat > "$work/04_tuple_and_array.expect" << 'EOF'
42
3
2
1
10
12
11
10
27
999
EOF
run_case 04_tuple_and_array

# ------------------------------------------------------------------ 5. Enum (Option, Result, custom multi-variant, recursive boxed enum)
cat > "$work/05_enum_variants.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
struct Holder { d: Spy }
enum E {
    A(Spy, Spy),
    B(i64),
    C(Holder)
}
enum List {
    Cons(Spy, List),
    Nil
}
fn main() {
    {
        let o1: Option<Spy> = Some(Spy { id: 1 });
        let o2: Option<Spy> = None;
        println(100)
    };
    {
        let r1: Result<Spy, Spy> = Ok(Spy { id: 2 });
        let r2: Result<Spy, Spy> = Err(Spy { id: 3 });
        println(200)
    };
    {
        let e1 = E::A(Spy { id: 10 }, Spy { id: 11 });
        let e2 = E::B(555);
        let e3 = E::C(Holder { d: Spy { id: 12 } });
        println(300)
    };
    {
        let xs = List::Cons(Spy { id: 30 }, List::Cons(Spy { id: 31 }, List::Cons(Spy { id: 32 }, List::Nil)));
        println(400)
    };
    println(999)
}
EOF
cat > "$work/05_enum_variants.expect" << 'EOF'
100
1
200
3
2
300
12
11
10
400
32
31
30
999
EOF
run_case 05_enum_variants

# ------------------------------------------------------------------ 6. Unused by-value parameters (named, wildcard, Vec, struct, closures)
cat > "$work/06_unused_params.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
struct Holder { d: Spy, n: i64 }
fn take_unused(s: Spy) {}
fn eat_vec(_v: Vec<i64>) {}
fn take_wild(_: Spy) {}
fn read_field(h: Holder) -> i64 { h.n }
fn two_params(a: Spy, b: Spy) {}
fn call_clo(f: fn(Spy) -> i64, s: Spy) -> i64 { f(s) }
fn main() {
    take_unused(Spy { id: 1 });
    println(10);
    let mut v: Vec<i64> = Vec::new();
    Vec::push(&mut v, 1); Vec::push(&mut v, 2); Vec::push(&mut v, 3);
    eat_vec(v);
    take_wild(Spy { id: 2 });
    println(20);
    println(read_field(Holder { d: Spy { id: 3 }, n: 77 }));
    two_params(Spy { id: 4 }, Spy { id: 5 });
    println(30);
    println(call_clo(fn(s: Spy) -> i64 { 88 }, Spy { id: 6 }));
    println(call_clo(fn(_: Spy) -> i64 { 89 }, Spy { id: 7 }));
    println(999)
}
EOF
cat > "$work/06_unused_params.expect" << 'EOF'
1
10
2
20
3
77
5
4
30
6
88
7
89
999
EOF
run_case 06_unused_params

# ------------------------------------------------------------------ 7. Statement & borrowing temporaries
cat > "$work/07_temporaries.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
struct Holder { d: Spy, n: i64 }
struct Pair { a: Spy, b: Spy }
fn mk_spy(id: i64) -> Spy { Spy { id: id } }
fn mk_holder(id: i64, n: i64) -> Holder { Holder { d: Spy { id: id }, n: n } }
fn mk_pair(a: i64, b: i64) -> Pair { Pair { a: Spy { id: a }, b: Spy { id: b } } }
fn mk_vec() -> Vec<i64> {
    let mut v: Vec<i64> = Vec::new();
    Vec::push(&mut v, 10); Vec::push(&mut v, 20); Vec::push(&mut v, 30);
    v
}
fn mk_long_str() -> String { String::from("hello-heap-allocated-string-12345") }
fn main() {
    mk_spy(99);
    println(1);
    let _ = mk_spy(88);
    println(2);
    let n1 = mk_vec().len();
    println(n1);
    let n2 = mk_long_str().len();
    println(n2);
    let eq = mk_long_str().as_str() == "hello-heap-allocated-string-12345";
    println(if(eq) { 1 } else { 0 });
    {
        println((&mk_spy(77)).id)
    };
    println(3);
    let Holder { n: x, .. } = mk_holder(50, 500);
    println(x);
    {
        let Pair { a: kept, .. } = mk_pair(60, 61);
        println(kept.id)
    };
    println(999)
}
EOF
cat > "$work/07_temporaries.expect" << 'EOF'
99
1
88
2
3
33
1
77
77
3
50
500
61
60
60
999
EOF
run_case 07_temporaries

# ------------------------------------------------------------------ 8. Moved-out values & partial field moves (NO double-drop!)
cat > "$work/08_moved_no_double_drop.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
struct Holder { d: Spy, n: i64 }
struct Pair { a: Spy, b: Spy }
fn consume(s: Spy) / Console { println(1000 + s.id) }
fn cond_move(c: Bool, id: i64) / Console {
    let s = Spy { id: id };
    if(c) { consume(s) } else { println(0) };
    println(50)
}
fn main() {
    {
        let s = Spy { id: 1 };
        consume(s);
        println(10)
    };
    {
        let h = Holder { d: Spy { id: 2 }, n: 0 };
        let d = h.d;
        println(20)
    };
    {
        let p = Pair { a: Spy { id: 3 }, b: Spy { id: 4 } };
        let x = p.a;
        consume(x);
        println(30)
    };
    cond_move(true, 5);
    cond_move(false, 6);
    {
        let s = Spy { id: 7 };
        let opt = Some(Holder { d: s, n: 0 });
        println(40)
    };
    println(999)
}
EOF
cat > "$work/08_moved_no_double_drop.expect" << 'EOF'
1001
1
10
20
2
1003
3
30
4
1005
5
50
0
50
6
40
7
999
EOF
run_case 08_moved_no_double_drop

# ------------------------------------------------------------------ 9. Overwrite, partial-move restore, early return, break, custom impl Drop + fields
cat > "$work/09_overwrite_early_custom.glorious" << 'EOF'
struct Spy { id: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) { std::host::console(fn() { println(self.id) }) }
}
struct Holder { d: Spy }
struct Pair { a: Spy, b: Spy }
struct CustomOuter { a: Spy, b: Spy }
impl Drop for CustomOuter {
    fn drop(self: &mut CustomOuter) { std::host::console(fn() { println(777) }) }
}
fn consume(s: Spy) / Console { println(1000 + s.id) }
fn early_ret(flag: Bool, p: Holder) -> i64 / Console {
    let h = Holder { d: Spy { id: 20 } };
    let t = (Spy { id: 21 }, Spy { id: 22 });
    if(flag) { return(42, @early_ret) };
    99
}
fn main() {
    // Reassignment drops old before overwriting
    {
        let mut s = Spy { id: 1 };
        s = Spy { id: 2 };
        println(100)
    };
    // Self-consuming String overwrite (ASan/LSan checks no UAF / double-free / leak)
    {
        let mut s = String::from("aaaaaaaaaaaaaaaaaaaaaaaaa");
        s = s + "bbbbbbbbbbbbbbbbbbbbbbbbb";
        println(s.len())
    };
    // Partial-move restore
    {
        let mut p = Pair { a: Spy { id: 10 }, b: Spy { id: 11 } };
        consume(p.a);
        p.a = Spy { id: 12 };
        println(200)
    };
    // Early return drops live aggregates + param
    println(early_ret(true, Holder { d: Spy { id: 19 } }));
    // Loop break + labeled block exit drop live aggregates
    {
        let mut i = 0;
        @brk {
            while({ i < 5 }) {
                let h = Holder { d: Spy { id: 30 + i } };
                if(i == 1) { @brk(()) };
                i = i + 1
            }
        }
    };
    // Custom impl Drop runs BEFORE field drops (which run in reverse declaration order)
    {
        let c = CustomOuter { a: Spy { id: 40 }, b: Spy { id: 41 } };
        println(300)
    };
    println(999)
}
EOF
cat > "$work/09_overwrite_early_custom.expect" << 'EOF'
1
100
2
50
1010
10
200
11
12
22
21
20
19
42
30
31
300
777
41
40
999
EOF
run_case 09_overwrite_early_custom

# ------------------------------------------------------------------ 10. Heap collections ASan + LSan stress (zero leaks, zero double-frees, zero UAFs)
cat > "$work/10_heap_collections_asan.glorious" << 'EOF'
use std::collections::HashMap;
struct Bag {
    items: Vec<String>,
    meta: HashMap<String, Vec<String>>,
    opt: Option<String>,
    res: Result<Vec<String>, String>
}
fn mk_str(prefix: &str, n: i64) -> String {
    let s = String::from(prefix) + "-heap-allocated-payload-0123456789-";
    if(n % 2 == 0) { s + "even" } else { s + "odd" }
}
fn mk_bag(seed: i64) -> Bag {
    let mut items: Vec<String> = Vec::new();
    Vec::push(&mut items, mk_str("itemA", seed));
    Vec::push(&mut items, mk_str("itemB", seed + 1));
    let mut meta: HashMap<String, Vec<String>> = HashMap::new();
    let mut sub: Vec<String> = Vec::new();
    Vec::push(&mut sub, mk_str("val", seed));
    HashMap::insert(&mut meta, mk_str("key", seed), sub);
    let mut rv: Vec<String> = Vec::new();
    Vec::push(&mut rv, mk_str("ok", seed));
    Bag { items: items, meta: meta, opt: Some(mk_str("opt", seed)), res: Ok(rv) }
}
fn drop_unused_bag(b: Bag) -> usize { b.items.len() }
fn early_bag(flag: Bool) -> usize {
    let b = mk_bag(10);
    if(flag) { return(b.items.len(), @early_bag) };
    0
}
fn main() {
    let mut b = mk_bag(1);
    b = mk_bag(2);
    println(drop_unused_bag(b));
    println(early_bag(true));
    // Statement temporary Bag + borrowing temporary
    mk_bag(3);
    println((&mk_bag(4)).items.len());
    // Vec<Vec<String>> nested heap drop
    let mut vv: Vec<Vec<String>> = Vec::new();
    let mut inner: Vec<String> = Vec::new();
    Vec::push(&mut inner, mk_str("deep", 99));
    Vec::push(&mut vv, inner);
    println(vv.len())
}
EOF
cat > "$work/10_heap_collections_asan.expect" << 'EOF'
2
2
2
1
EOF
run_case 10_heap_collections_asan

# ------------------------------------------------------------------ 11. Labeled return inside match inside loop with Drop types
cat > "$work/11_loop_match_labeled_return.glorious" << 'EOF'
struct Tracked { id: i64, data: Vec<u8> }
impl Drop for Tracked {
    fn drop(t: &mut Tracked) { std::host::console(fn() { println("drop:" + t.id) }) }
}
enum Step { Done(Tracked), Retry, Fail(String) }
fn mk_tracked(id: i64, n: usize) -> Tracked {
    let mut v: Vec<u8> = Vec::new();
    let mut i = 0usize;
    while({ i < n }) {
        Vec::push(&mut v, (i % 251usize) as u8);
        i = i + 1usize
    };
    Tracked { id: id, data: v }
}
fn fetch_ok(retries: i64) -> Result<Tracked, String> {
    let mut left = retries;
    loop {
        let step = if(left > 0) {
            left = left - 1;
            Step::Retry
        } else {
            Step::Done(mk_tracked(1, 32usize))
        };
        match(step) {
            Step::Done(t) => return(Ok(t), @fetch_ok),
            Step::Fail(msg) => return(Err(msg), @fetch_ok),
            Step::Retry => ()
        }
    }
}
fn fetch_err(retries: i64) -> Result<Tracked, String> {
    let mut left = retries;
    loop {
        let step = if(left > 0) {
            left = left - 1;
            Step::Retry
        } else {
            Step::Fail(String::from("boom-payload-heap-allocated"))
        };
        match(step) {
            Step::Done(t) => return(Ok(t), @fetch_err),
            Step::Fail(msg) => return(Err(msg), @fetch_err),
            Step::Retry => ()
        }
    }
}
fn main() {
    match(fetch_ok(2)) {
        Ok(t) => println("ok:" + t.id + ":" + (Vec::len(&t.data) as i64)),
        Err(_) => println("unexpected")
    };
    match(fetch_err(1)) {
        Ok(_) => println("unexpected"),
        Err(e) => println("err:" + e)
    };
    println("done")
}
EOF
cat > "$work/11_loop_match_labeled_return.expect" << 'EOF'
ok:1:32
drop:1
err:boom-payload-heap-allocated
done
EOF
run_case 11_loop_match_labeled_return

echo ""
echo "========================================"
echo "test-drop-glue summary:"
echo "  Native LLVM:    $llvm_pass / $total passed ($llvm_fail failed)"
echo "  C99 Clang ASan: $asan_pass / $total passed ($asan_fail failed)"
echo "========================================"
if [ "$llvm_fail" -ne 0 ] || [ "$asan_fail" -ne 0 ]; then
    exit 1
fi
