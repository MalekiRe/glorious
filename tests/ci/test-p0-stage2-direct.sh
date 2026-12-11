#!/bin/sh
# End-to-end CI Regression Suite for the 4 P0/Stage2 Direct-Lowering & Box Fixes:
#   1. P0 SIGSEGV: spawn_os capturing Arc<Mutex<T>>/Arc<RwLock<T>>/String/Vec/Box
#      (and borrowed Copy locals) inside `while` and `for_n` loops (by-value move
#      into closure env + outer drop-flag clearing).
#   2. P0 Leak/Double-Alloc: Single-allocation owning `std::boxed::Box<T>` with
#      deterministic `Drop` (including recursive `Box<Expr>` ASTs, ZSTs,
#      `into_inner`, `as_ref`/`as_mut`, and created == dropped verification).
#   3. Stage2 E0500: `&Enum` and `&mut Enum` struct-variant pattern matching
#      (explicit rename, shorthand, rest, nested literal, generic, Drop fields).
#   4. Stage2 E0500: Const generic parameters (`const N: usize`, `Matrix<R, C>`)
#      in value position, turbofish `::<2, 3>()` / `::<C, R>()`, impl methods,
#      and multiple distinct specializations in one program.
#
# Every test case is verified on BOTH:
#   1. Native LLVM backend (exact output & exit code)
#   2. C99 backend with Clang ASan + UBSan + LSan (0 UAF, 0 double-free,
#      0 UBSan, 0 leaked bytes!)
set -eu

export SKIP_GPU=1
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

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-p0-direct-XXXXXX")
trap 'rm -rf "$work"' EXIT

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

echo "=== Building C99 runtime with Clang ASan + UBSan ==="
"$G" c --raw-rt "$root/compiler/runtime/rt.glorious" --library "$lib" > "$work/rt.c"
"$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$work/rt.c" -o "$work/rt_san.o"
"$CC" -c "$root/compiler/runtime/switch.S" -o "$work/switch.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$root/compiler/runtime/abi_shims.c" -o "$work/abi_shims_san.o"
"$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$root/compiler/runtime/intrinsics.c" -o "$work/intrinsics_san.o"

llvm_pass=0
llvm_fail=0
san_pass=0
san_fail=0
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

    # 2. C99 backend + Clang ASan + UBSan + LSan
    csrc="$work/${name}.c"
    cbin="$work/${name}_san"
    if ! "$G" c "$src" -o "$csrc" --library "$lib" >"$work/$name.c.comp.out" 2>"$work/$name.c.comp.err"; then
        echo "FAIL [c99 codegen]: $name"
        cat "$work/$name.c.comp.err" >&2
        san_fail=$((san_fail + 1))
    elif ! "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer \
        "$csrc" "$work/rt_san.o" "$work/switch.o" "$work/abi_shims_san.o" "$work/intrinsics_san.o" \
        -lpthread -ldl -lm -o "$cbin" >"$work/$name.cc.out" 2>"$work/$name.cc.err"; then
        echo "FAIL [c99 clang-asan+ubsan compile]: $name"
        cat "$work/$name.cc.err" >&2
        san_fail=$((san_fail + 1))
    else
        set +e
        ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
        UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" \
            timeout 30s "$cbin" >"$work/$name.san.out" 2>"$work/$name.san.err"
        rc_san=$?
        set -e
        if [ "$rc_san" != 0 ] || grep -qE "ERROR: AddressSanitizer|ERROR: LeakSanitizer|SUMMARY: AddressSanitizer|runtime error:|SUMMARY: UndefinedBehaviorSanitizer" "$work/$name.san.err"; then
            echo "FAIL [c99 asan+ubsan+lsan rc=$rc_san]: $name"
            cat "$work/$name.san.err" >&2
            san_fail=$((san_fail + 1))
        elif ! diff -u "$exp" "$work/$name.san.out"; then
            echo "FAIL [c99 asan+ubsan output mismatch]: $name"
            san_fail=$((san_fail + 1))
        else
            san_pass=$((san_pass + 1))
            echo "PASS [llvm + c99-asan+ubsan+lsan]: $name"
        fi
    fi
}

# ------------------------------------------------------------------ 1. Bug 1: spawn_os + Arc<Mutex>/Arc<RwLock> in while loops
cat > "$work/01_spawn_os_arc_mutex_rwlock_while.glorious" << 'EOF'
use std::sync::{Arc, Mutex, RwLock};
use std::thread::{spawn_os, join_os, OsThread};
use std::vec::Vec;

fn main() -> i64 / Console {
    // A. Arc<Mutex<i64>> in while loop (direct c.as_ref().lock() without `let mine = c;`)
    let counter = Arc::new(Mutex::new(0i64));
    let mut hs: Vec<OsThread<i64>> = Vec::new();
    let mut t: usize = 0;
    while({ t < 4 }) {
        let c = counter.clone();
        hs.push(spawn_os(fn() -> i64 {
            let mut i: i64 = 0;
            while({ i < 5000 }) {
                let mut g = c.as_ref().lock();
                *g.get_mut() = *g.get() + 1;
                g.unlock();
                i = i + 1
            };
            1
        }));
        t = t + 1
    };
    let mut done = 0i64;
    while({ hs.len() > 0 }) {
        match(hs.pop()) { Some(h) => done = done + join_os(h), None => () }
    };
    let g = counter.as_ref().lock();
    let mv = *g.get();
    g.unlock();
    println(done);
    println(mv);

    // B. Arc<RwLock<i64>> in while loop
    let rw = Arc::new(RwLock::new(10i64));
    let mut rhs: Vec<OsThread<i64>> = Vec::new();
    let mut r: usize = 0;
    while({ r < 4 }) {
        let rc = rw.clone();
        rhs.push(spawn_os(fn() -> i64 {
            let mut s: i64 = 0;
            let mut i: i64 = 0;
            while({ i < 200 }) {
                let rg = rc.as_ref().read();
                s = s + *rg.get();
                rg.unlock();
                i = i + 1
            };
            s
        }));
        r = r + 1
    };
    let mut rsum = 0i64;
    while({ rhs.len() > 0 }) {
        match(rhs.pop()) { Some(h) => rsum = rsum + join_os(h), None => () }
    };
    println(rsum);
    if(done == 4 and { mv == 20000 } and { rsum == 8000 }) { 0 } else { 1 }
}
EOF
cat > "$work/01_spawn_os_arc_mutex_rwlock_while.expect" << 'EOF'
4
20000
8000
0
EOF
run_case 01_spawn_os_arc_mutex_rwlock_while

# ------------------------------------------------------------------ 2. Bug 1: spawn_os capturing String, Vec, Box, borrowed-before-spawn Arc, and borrowed Copy i64 in while & for_n
cat > "$work/02_spawn_os_owned_types_and_for_n.glorious" << 'EOF'
use std::atomic::{AtomicI64, Ordering};
use std::sync::Arc;
use std::boxed::Box;
use std::thread::{spawn_os, join_os, OsThread};
use std::vec::Vec;

struct Tracker { created: AtomicI64, dropped: AtomicI64 }
struct Spy { tr: Arc<Tracker>, tag: String }
impl Drop for Spy {
    fn drop(self: &mut Spy) {
        let _ = AtomicI64::fetch_add(&self.tr.as_ref().dropped, 1i64, Ordering::SeqCst);
    }
}
fn mk_spy(tr: &Arc<Tracker>, label: &str) -> Spy {
    let _ = AtomicI64::fetch_add(&tr.as_ref().created, 1i64, Ordering::SeqCst);
    Spy { tr: tr.clone(), tag: String::from(label) }
}

fn main() -> i64 / Console {
    let tr = Arc::new(Tracker { created: AtomicI64::new(0i64), dropped: AtomicI64::new(0i64) });
    let mut hs: Vec<OsThread<i64>> = Vec::new();

    // while loop: String + Vec<i64> + Box<i64> + Spy (borrowed before spawn!) + Copy i64 (borrowed before spawn!)
    let mut i: usize = 0;
    while({ i < 4 }) {
        let k = (i as i64) + 1;
        let k_str = to_string(&k); // borrows &k (puts Copy k into a stack cell!)
        let mut v: Vec<i64> = Vec::new();
        v.push(k);
        v.push(k * 10);
        let vf = v;
        let b = Box::new(k * 100);
        let spy = mk_spy(&tr, "while-thread-spy-payload-0123456789");
        let pre_len = spy.tag.len() as i64; // borrows spy before spawn_os!
        let job = fn() -> i64 {
            k + (k_str.len() as i64) + vf[0] + vf[1] + *b.as_ref() + (spy.tag.len() as i64) - pre_len
        };
        hs.push(spawn_os(job));
        i = i + 1
    };

    // for_n loop: Arc + String captured directly in spawn_os
    for(0..4) { j =>
        let s = String::from("for-n-thread-payload-0123456789");
        let spy = mk_spy(&tr, "for-n-spy-payload-0123456789");
        let jj = (j as i64) + 1;
        hs.push(spawn_os(fn() -> i64 { (s.len() as i64) + (spy.tag.len() as i64) + jj }))
    };

    let mut total = 0i64;
    while({ hs.len() > 0 }) {
        match(hs.pop()) { Some(h) => total = total + join_os(h), None => () }
    };
    let c = AtomicI64::load(&tr.as_ref().created, Ordering::SeqCst);
    let d = AtomicI64::load(&tr.as_ref().dropped, Ordering::SeqCst);
    println(total);
    println(c);
    println(d);
    if(c == 8 and { d == 8 } and { total == 1370 }) { 0 } else { 1 }
}
EOF
cat > "$work/02_spawn_os_owned_types_and_for_n.expect" << 'EOF'
1370
8
8
0
EOF
run_case 02_spawn_os_owned_types_and_for_n

# ------------------------------------------------------------------ 3. Bug 1 regression guard: non-escaping & multi-call closures still borrow cleanly
cat > "$work/03_borrowing_and_multicall_closures.glorious" << 'EOF'
fn main() -> i64 / Console {
    let s1 = String::from("hello");
    let f1 = fn() -> usize { s1.len() };
    let a = f1();
    let b = s1.len();

    let s2 = String::from("world!!");
    let f2 = fn() -> usize { s2.len() };
    let c = f2() + f2();

    let s3 = String::from("abc");
    let mut acc: usize = 0;
    for(0..3) { _ => acc = acc + s3.len() };

    println(a + b);
    println(c);
    println(acc);
    if(a + b == 10 and { c == 14 } and { acc == 9 }) { 0 } else { 1 }
}
EOF
cat > "$work/03_borrowing_and_multicall_closures.expect" << 'EOF'
10
14
9
0
EOF
run_case 03_borrowing_and_multicall_closures

# ------------------------------------------------------------------ 4. Bug 2: Recursive Box<Expr> AST drop tracking, ZST Box, into_inner, as_ref/as_mut
cat > "$work/04_recursive_box_ast_drop.glorious" << 'EOF'
use std::atomic::{AtomicI64, Ordering};
use std::sync::Arc;
use std::boxed::Box;

struct Tracker { created: AtomicI64, dropped: AtomicI64 }
struct Spy { tr: Arc<Tracker>, v: i64 }
impl Drop for Spy {
    fn drop(self: &mut Spy) {
        let _ = AtomicI64::fetch_add(&self.tr.as_ref().dropped, 1i64, Ordering::SeqCst);
    }
}
fn mk(tr: &Arc<Tracker>, v: i64) -> Spy {
    let _ = AtomicI64::fetch_add(&tr.as_ref().created, 1i64, Ordering::SeqCst);
    Spy { tr: tr.clone(), v: v }
}

enum Expr {
    Lit(Spy),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
}

fn build(tr: &Arc<Tracker>, depth: i64, seed: i64) -> Box<Expr> {
    if(depth <= 0) {
        Box::new(Expr::Lit(mk(tr, seed)))
    } else if(depth % 2 == 0) {
        Box::new(Expr::Add(build(tr, depth - 1, seed + 1), build(tr, depth - 1, seed + 2)))
    } else {
        Box::new(Expr::Sub(build(tr, depth - 1, seed + 3), build(tr, depth - 1, seed + 1)))
    }
}

fn eval(e: &Expr) -> i64 {
    match(e) {
        Expr::Lit(s) => s.v,
        Expr::Add(l, r) => i64::wrapping_add(eval(l.as_ref()), eval(r.as_ref())),
        Expr::Sub(l, r) => i64::wrapping_sub(eval(l.as_ref()), eval(r.as_ref()))
    }
}

fn main() -> i64 / Console {
    let tr = Arc::new(Tracker { created: AtomicI64::new(0i64), dropped: AtomicI64::new(0i64) });
    let mut sum = 0i64;
    let mut r = 0i64;
    while({ r < 3 }) {
        let tree = build(&tr, 10, r);
        sum = i64::wrapping_add(sum, eval(tree.as_ref()));
        r = r + 1
    };
    // Also test Box::as_mut, Box::into_inner, Box::clone, and ZST Box<()>
    let mut b = Box::new(String::from("boxed-string-heap-payload-0123456789"));
    b.as_mut().push_str("!");
    let b2 = clone(&b);
    let inner = Box::into_inner(b);
    let inner2 = Box::into_inner(b2);
    let zu = Box::new(());
    let _ = Box::into_inner(zu);

    let c = AtomicI64::load(&tr.as_ref().created, Ordering::SeqCst);
    let d = AtomicI64::load(&tr.as_ref().dropped, Ordering::SeqCst);
    println(sum);
    println(c);
    println(d);
    println(inner.len() + inner2.len());
    if(c == d and { c == 3072 } and { inner.len() == 37 }) { 0 } else { 1 }
}
EOF
cat > "$work/04_recursive_box_ast_drop.expect" << 'EOF'
0
3072
3072
74
0
EOF
run_case 04_recursive_box_ast_drop

# ------------------------------------------------------------------ 5. Bug 3: &Enum and &mut Enum struct-variant pattern matching
cat > "$work/05_ref_enum_struct_variant.glorious" << 'EOF'
enum Role {
    Guest,
    Admin { level: u8, tag: String }
}

enum Packet<T> {
    Empty,
    Data { id: u32, payload: T }
}

fn show_renamed(r: &Role) -> u8 {
    match(r) {
        Role::Guest => 0u8,
        Role::Admin { level: lv, tag: _ } => *lv
    }
}

fn show_shorthand(r: &Role) -> usize {
    match(r) {
        Role::Guest => 0,
        Role::Admin { level, tag } => (*level as usize) + tag.len()
    }
}

fn show_explicit_ref(r: &Role) -> u8 {
    match(r) {
        &Role::Guest => 0u8,
        &Role::Admin { level: 9u8, tag: _ } => 99u8,
        &Role::Admin { level: lv, tag: _ } => *lv
    }
}

fn promote(r: &mut Role) {
    match(r) {
        Role::Guest => (),
        Role::Admin { level, tag } =>
            *level = *level + 1u8;
            tag.push_str("+")
    }
}

fn packet_mut(p: &mut Packet<String>) -> u32 {
    match(p) {
        Packet::Empty => 0u32,
        Packet::Data { id, payload } =>
            *id = *id + 10u32;
            payload.push_str("!");
            *id + (payload.len() as u32)
    }
}

fn main() -> i64 / Console {
    let mut r = Role::Admin { level: 9u8, tag: String::from("ops") };
    let a = show_renamed(&r);
    let b = show_shorthand(&r);
    let c = show_explicit_ref(&r);
    promote(&mut r);
    let d = show_renamed(&r);
    let e = show_shorthand(&r);
    let f = show_explicit_ref(&r);
    let g = show_renamed(&Role::Guest);

    let mut pkt = Packet::Data { id: 5u32, payload: String::from("abc") };
    let pv = packet_mut(&mut pkt);

    println(a as i64);
    println(b);
    println(c as i64);
    println(d as i64);
    println(e);
    println(f as i64);
    println(g as i64);
    println(pv as i64);
    0
}
EOF
cat > "$work/05_ref_enum_struct_variant.expect" << 'EOF'
9
12
99
10
14
10
0
19
0
EOF
run_case 05_ref_enum_struct_variant

# ------------------------------------------------------------------ 6. Bug 4: Const generic parameters in value position (dot, Matrix, transpose, impl methods, multi-spec)
cat > "$work/06_const_generics_value_pos.glorious" << 'EOF'
struct Matrix<const R: usize, const C: usize> {
    data: [[f64; C]; R]
}

impl<const R: usize, const C: usize> Matrix<R, C> {
    fn rows(self: &Self) -> usize { R }
    fn cols(self: &Self) -> usize { C }
}

fn zeros<const R: usize, const C: usize>() -> Matrix<R, C> {
    Matrix { data: [[0.0; C]; R] }
}

fn transpose<const R: usize, const C: usize>(m: &Matrix<R, C>) -> Matrix<C, R> {
    let mut out = zeros::<C, R>();
    let mut r: usize = 0;
    while({ r < R }) {
        let mut c: usize = 0;
        while({ c < C }) {
            out.data[c][r] = m.data[r][c];
            c = c + 1
        };
        r = r + 1
    };
    out
}

fn dot<const N: usize>(a: &[f64; N], b: &[f64; N]) -> f64 {
    let mut sum: f64 = 0.0;
    let mut i: usize = 0;
    while({ i < N }) {
        sum = sum + a[i] * b[i];
        i = i + 1
    };
    sum
}

fn id_const<const N: usize>() -> usize { N }

fn main() -> i64 / Console {
    let mut m1 = zeros::<2, 3>();
    m1.data[0][1] = 5.0;
    m1.data[1][2] = 7.0;
    let t1 = transpose(&m1);

    // Second distinct Matrix specialization in the same program (must not collide!)
    let mut m2 = zeros::<3, 4>();
    m2.data[2][3] = 11.0;
    let t2 = transpose(&m2);

    let d3 = dot(&[1.0, 2.0, 3.0], &[4.0, 5.0, 6.0]);
    let d4 = dot(&[1.0, 2.0, 3.0, 4.0], &[1.0, 1.0, 1.0, 1.0]);

    println("t1[1][0]=" + to_string(&t1.data[1][0]).as_str() + " t1[2][1]=" + to_string(&t1.data[2][1]).as_str());
    println("t1.dims=" + to_string(&t1.rows()).as_str() + "x" + to_string(&t1.cols()).as_str());
    println("t2[3][2]=" + to_string(&t2.data[3][2]).as_str() + " t2.dims=" + to_string(&t2.rows()).as_str() + "x" + to_string(&t2.cols()).as_str());
    println("d3=" + to_string(&d3).as_str() + " d4=" + to_string(&d4).as_str());
    println(id_const::<7>() + id_const::<19>());
    0
}
EOF
cat > "$work/06_const_generics_value_pos.expect" << 'EOF'
t1[1][0]=5.0 t1[2][1]=7.0
t1.dims=3x2
t2[3][2]=11.0 t2.dims=4x3
d3=32.0 d4=10.0
26
0
EOF
run_case 06_const_generics_value_pos

echo "=== Summary: LLVM ${llvm_pass}/${total} PASS, C99-ASan+UBSan+LSan ${san_pass}/${total} PASS ==="
if [ "$llvm_fail" -ne 0 ] || [ "$san_fail" -ne 0 ]; then
    exit 1
fi
