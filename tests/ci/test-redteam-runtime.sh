#!/bin/sh
# End-to-end Red-Team Runtime, C99 UBSan, Closure Drop, Aborted-Fiber Drop,
# and Per-Thread LSan Leak Regression Suite (P0-12, P1-4, P2-1).
#
# Every test case is compiled and verified on BOTH:
#   1. Native LLVM backend (exact output & exit code)
#   2. C99 backend with Clang ASan + UBSan + LSan
#      (-fsanitize=address,undefined -fno-omit-frame-pointer,
#       ASAN_OPTIONS=detect_leaks=1:halt_on_error=1,
#       UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1)
#      verifying ZERO UBSan errors, ZERO ASan UAF/double-free, ZERO LSan leaks,
#      and exact created == dropped destructor counts!
#
# Respects GLORIOUS, GLORIOUS_LIBRARY, GLORIOUS_RT, and CC environment variables.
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

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-redteam-rt-XXXXXX")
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

# ------------------------------------------------------------------ 1. P0-12 + P2-1: Indirect/higher-order calls & OS threads under UBSan+LSan
cat > "$work/01_ubsan_indirect_and_os_thread.glorious" << 'EOF'
use std::thread::{spawn_os, join_os};

fn apply1(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
fn apply2(f: fn(i64, i64) -> i64, x: i64, y: i64) -> i64 { f(x, y) }

fn make_adder(k: i64) -> fn(i64) -> i64 {
    fn(x: i64) -> i64 { x + k }
}

fn main() -> i64 / Console {
    let base = 10i64;
    let f1 = fn(x: i64) -> i64 { x + base };
    let f2 = fn(x: i64, y: i64) -> i64 { x * base + y };
    let add5 = make_adder(5);
    println(apply1(f1, 32));
    println(apply2(f2, 4, 2));
    println(apply1(add5, 37));

    let t1 = spawn_os(fn() -> i64 / Console { 100 });
    let t2 = spawn_os(fn() -> i64 / Console { 200 });
    println(join_os(t1) + join_os(t2));
    0
}
EOF
cat > "$work/01_ubsan_indirect_and_os_thread.expect" << 'EOF'
42
42
42
300
0
EOF
run_case 01_ubsan_indirect_and_os_thread

# ------------------------------------------------------------------ 2. P1-4a: Uncalled & conditionally called closures capturing Spy/String/Vec
cat > "$work/02_uncalled_closure_drop_spy.glorious" << 'EOF'
use std::atomic::{AtomicI64, Ordering};
use std::sync::Arc;
use std::vec::Vec;

struct Tracker { created: AtomicI64, dropped: AtomicI64 }
struct Spy { tr: Arc<Tracker>, id: i64, s: String, xs: Vec<String> }
impl Drop for Spy {
    fn drop(self: &mut Spy) {
        let _ = AtomicI64::fetch_add(&Arc::as_ref(&self.tr).dropped, 1i64, Ordering::SeqCst);
    }
}
fn mk(tr: &Arc<Tracker>, id: i64) -> Spy {
    let _ = AtomicI64::fetch_add(&Arc::as_ref(tr).created, 1i64, Ordering::SeqCst);
    let mut xs: Vec<String> = Vec::new();
    xs.push(String::from("payload-string-in-closure-capture-0123456789"));
    Spy { tr: Arc::clone(tr), id: id, s: String::from("spy-heap-string-0123456789abcdef"), xs: xs }
}
fn eat(s: Spy) -> i64 { s.id + (s.s.len() as i64) + (s.xs.len() as i64) }

fn run_cond(tr: &Arc<Tracker>, call_it: Bool) -> i64 {
    let s = mk(tr, 10);
    let f = { => eat(s) };
    if(call_it) { f() } else { 0 }
}

fn main() -> i64 / Console {
    let tr = Arc::new(Tracker { created: AtomicI64::new(0i64), dropped: AtomicI64::new(0i64) });
    {
        // Case A: discarded with `let _ = f`
        let s1 = mk(&tr, 1);
        let f1 = { => let w = s1; w.id };
        let _ = f1;

        // Case B: uncalled local closure dropped at block exit
        let s2 = mk(&tr, 2);
        let _f2 = { => eat(s2) };

        // Case C: conditionally called (both true and false paths)
        let r1 = run_cond(&tr, true);
        let r2 = run_cond(&tr, false);
        println(r1 + r2)
    };
    let c = AtomicI64::load(&Arc::as_ref(&tr).created, Ordering::SeqCst);
    let d = AtomicI64::load(&Arc::as_ref(&tr).dropped, Ordering::SeqCst);
    println(c);
    println(d);
    if(c == d and { c == 4i64 }) { 0 } else { 1 }
}
EOF
cat > "$work/02_uncalled_closure_drop_spy.expect" << 'EOF'
43
4
4
0
EOF
run_case 02_uncalled_closure_drop_spy

# ------------------------------------------------------------------ 3. P1-4a: Vec<fn()>, Option<fn()>, and struct { f: fn() } dropped without calling
cat > "$work/03_vec_and_containers_of_closures_drop.glorious" << 'EOF'
use std::atomic::{AtomicI64, Ordering};
use std::sync::Arc;
use std::vec::Vec;

struct Tracker { created: AtomicI64, dropped: AtomicI64 }
struct Spy { tr: Arc<Tracker>, id: i64, s: String }
impl Drop for Spy {
    fn drop(self: &mut Spy) {
        let _ = AtomicI64::fetch_add(&Arc::as_ref(&self.tr).dropped, 1i64, Ordering::SeqCst);
    }
}
fn mk(tr: &Arc<Tracker>, id: i64) -> Spy {
    let _ = AtomicI64::fetch_add(&Arc::as_ref(tr).created, 1i64, Ordering::SeqCst);
    Spy { tr: Arc::clone(tr), id: id, s: String::from("vec-fn-heap-string-0123456789abcdef") }
}
fn eat(s: Spy) -> i64 { s.id }

struct OnceCb { cb: fn() -> i64 }
impl Use<[0, 1]> for OnceCb {}

fn main() -> i64 / Console {
    let tr = Arc::new(Tracker { created: AtomicI64::new(0i64), dropped: AtomicI64::new(0i64) });
    {
        // Vec<OnceCb> with 3 move-closures: pop+call 1, leave 2 uncalled to drop with Vec
        let mut fs: Vec<OnceCb> = Vec::new();
        let s1 = mk(&tr, 10);
        let s2 = mk(&tr, 20);
        let s3 = mk(&tr, 30);
        fs.push(OnceCb { cb: { => eat(s1) } });
        fs.push(OnceCb { cb: { => eat(s2) } });
        fs.push(OnceCb { cb: { => eat(s3) } });
        let called = match(Vec::pop(&mut fs)) { Some(w) => let f = w.cb; f(), None => 0 };
        println(called);

        // Option<OnceCb> dropped without calling
        let s4 = mk(&tr, 40);
        let _opt: Option<OnceCb> = Some(OnceCb { cb: { => eat(s4) } });

        // struct holding fn() dropped without calling
        let s5 = mk(&tr, 50);
        let _box = OnceCb { cb: { => eat(s5) } };
        ()
    };
    let c = AtomicI64::load(&Arc::as_ref(&tr).created, Ordering::SeqCst);
    let d = AtomicI64::load(&Arc::as_ref(&tr).dropped, Ordering::SeqCst);
    println(c);
    println(d);
    if(c == d and { c == 5i64 }) { 0 } else { 1 }
}
EOF
cat > "$work/03_vec_and_containers_of_closures_drop.expect" << 'EOF'
30
5
5
0
EOF
run_case 03_vec_and_containers_of_closures_drop

# ------------------------------------------------------------------ 4. P1-4b: Aborted algebraic effect fibers unwind all live Spy/String/Vec/defer cleanups
cat > "$work/04_aborted_fiber_drop_spy.glorious" << 'EOF'
use std::atomic::{AtomicI64, Ordering};
use std::sync::Arc;
use std::vec::Vec;

struct Tracker { created: AtomicI64, dropped: AtomicI64, defers: AtomicI64 }
struct Spy { tr: Arc<Tracker>, s: String, xs: Vec<i64> }
impl Drop for Spy {
    fn drop(self: &mut Spy) {
        let _ = AtomicI64::fetch_add(&Arc::as_ref(&self.tr).dropped, 1i64, Ordering::SeqCst);
    }
}
fn mk(tr: &Arc<Tracker>) -> Spy {
    let _ = AtomicI64::fetch_add(&Arc::as_ref(tr).created, 1i64, Ordering::SeqCst);
    let mut xs: Vec<i64> = Vec::new();
    xs.push(1); xs.push(2); xs.push(3);
    Spy { tr: Arc::clone(tr), s: String::from("aborted-fiber-heap-string-0123456789abcdef"), xs: xs }
}

effect Bail { bail() -> () }

fn deep(tr: &Arc<Tracker>) -> i64 / Bail {
    let s_deep = mk(tr);
    defer { let _ = AtomicI64::fetch_add(&Arc::as_ref(tr).defers, 1i64, Ordering::SeqCst); () };
    bail();
    (s_deep.s.len() + s_deep.xs.len()) as i64
}

fn inner(tr: &Arc<Tracker>) -> i64 / Bail {
    let s1 = mk(tr);
    let s2 = mk(tr);
    let r = deep(tr);
    r + (s1.s.len() + s2.s.len()) as i64
}

fn run_cond_handler(tr: &Arc<Tracker>, do_resume: Bool) -> i64 {
    handle inner(tr) {
        bail(k) => if(do_resume) { k(()) } else { 77 }
    }
}

fn main() -> i64 / Console {
    let tr = Arc::new(Tracker {
        created: AtomicI64::new(0i64),
        dropped: AtomicI64::new(0i64),
        defers: AtomicI64::new(0i64)
    });
    // 1. Named unused resumption `_k`
    let _ = handle inner(&tr) { bail(_k) => 0 };
    // 2. Wildcard resumption `_`
    let _ = handle inner(&tr) { bail(_) => 0 };
    // 3. Discarded `let _ = k`
    let _ = handle inner(&tr) { bail(k) => let _ = k; 0 };
    // 4. Conditional resume: abort branch
    let _ = run_cond_handler(&tr, false);
    // 5. Conditional resume: resume branch
    let _ = run_cond_handler(&tr, true);

    let c = AtomicI64::load(&Arc::as_ref(&tr).created, Ordering::SeqCst);
    let d = AtomicI64::load(&Arc::as_ref(&tr).dropped, Ordering::SeqCst);
    let df = AtomicI64::load(&Arc::as_ref(&tr).defers, Ordering::SeqCst);
    println(c);
    println(d);
    println(df);
    if(c == d and { c == 15i64 } and { df == 5i64 }) { 0 } else { 1 }
}
EOF
cat > "$work/04_aborted_fiber_drop_spy.expect" << 'EOF'
15
15
5
0
EOF
run_case 04_aborted_fiber_drop_spy

# ------------------------------------------------------------------ 5. P2-1 + P0-12: Multi-threaded spawn_os + console + fibers + Vec -> 0 bytes LSan leak
cat > "$work/05_multi_os_thread_zero_lsan_leak.glorious" << 'EOF'
use std::thread::{spawn_os, join_os, OsThread};
use std::vec::Vec;

effect Tick { tick(v: i64) -> i64 }
fn tick_work(base: i64) -> i64 / Tick {
    let a = tick(base);
    let b = tick(base + 1);
    a + b
}

fn main() -> i64 / Console {
    let mut hs: Vec<OsThread<i64>> = Vec::new();
    for(0..8) { i =>
        let k = (i as i64) + 1i64;
        hs.push(spawn_os(fn() -> i64 / Console {
            let mut v: Vec<String> = Vec::new();
            v.push(String::from("worker-thread-heap-string-0123456789"));
            let r = handle tick_work(k) {
                tick(x, res) => res(x * 2)
            };
            r + (v.len() as i64)
        }))
    };
    let mut total = 0i64;
    while({ hs.len() > 0 }) {
        match(Vec::pop(&mut hs)) {
            Some(h) => total = total + join_os(h),
            None => ()
        }
    };
    println(total);
    0
}
EOF
cat > "$work/05_multi_os_thread_zero_lsan_leak.expect" << 'EOF'
168
0
EOF
run_case 05_multi_os_thread_zero_lsan_leak

# ------------------------------------------------------------------ 6. P1-4a edge cases: Nested Drop-capturing closures & conditional move inside closure body
cat > "$work/06_nested_closure_and_body_cond_drop.glorious" << 'EOF'
use std::atomic::{AtomicI64, Ordering};
use std::sync::Arc;

struct Tracker { created: AtomicI64, dropped: AtomicI64 }
struct Spy { tr: Arc<Tracker>, id: i64, s: String }
impl Drop for Spy {
    fn drop(self: &mut Spy) {
        let _ = AtomicI64::fetch_add(&Arc::as_ref(&self.tr).dropped, 1i64, Ordering::SeqCst);
    }
}
fn mk(tr: &Arc<Tracker>, id: i64) -> Spy {
    let _ = AtomicI64::fetch_add(&Arc::as_ref(tr).created, 1i64, Ordering::SeqCst);
    Spy { tr: Arc::clone(tr), id: id, s: String::from("nested-clo-string-0123456789abcdef") }
}
fn eat(s: Spy) -> i64 { s.id }

fn main() -> i64 / Console {
    let tr = Arc::new(Tracker { created: AtomicI64::new(0i64), dropped: AtomicI64::new(0i64) });
    {
        // Nested closure capturing another Drop-capturing closure, never called
        let s1 = mk(&tr, 1);
        let f1 = { => eat(s1) };
        let _g1 = { => f1() };

        // Closure called where its body does NOT move its captured Spy on false branch
        let s2 = mk(&tr, 2);
        let f2 = { => if(false) { eat(s2) } else { 99 } };
        println(f2());

        // Closure called where its body DOES move its captured Spy on true branch
        let s3 = mk(&tr, 3);
        let f3 = { => if(true) { eat(s3) } else { 99 } };
        println(f3())
    };
    let c = AtomicI64::load(&Arc::as_ref(&tr).created, Ordering::SeqCst);
    let d = AtomicI64::load(&Arc::as_ref(&tr).dropped, Ordering::SeqCst);
    println(c);
    println(d);
    if(c == d and { c == 3i64 }) { 0 } else { 1 }
}
EOF
cat > "$work/06_nested_closure_and_body_cond_drop.expect" << 'EOF'
99
3
3
3
0
EOF
run_case 06_nested_closure_and_body_cond_drop

# ------------------------------------------------------------------ 7. P0-12: Same-TU #[export_name] extern "C" call + multi-arg c_callback under UBSan
cat > "$work/07_same_tu_export_and_callback_ubsan.glorious" << 'EOF'
#[export_name = "redteam_c_add"]
pub extern "C" fn redteam_c_add_impl(a: i64, b: i64) -> i64 {
    a + b
}

extern "C" {
    fn redteam_c_add(a: i64, b: i64) -> i64;
}

fn main() -> i64 / Console {
    let r = unsafe { redteam_c_add(19, 23) };
    println(r);
    0
}
EOF
cat > "$work/07_same_tu_export_and_callback_ubsan.expect" << 'EOF'
42
0
EOF
run_case 07_same_tu_export_and_callback_ubsan

# ------------------------------------------------------------------ 8. Borrowed heap String/Drop compared in closure + later move / multi-iter -> 0 double-free, 0 leak
cat > "$work/08_closure_cmp_borrow_string_no_double_free.glorious" << 'EOF'
use std::atomic::{AtomicI64, Ordering};
use std::sync::Arc;
use std::vec::Vec;

struct Tracker { created: AtomicI64, dropped: AtomicI64 }
struct Spy { tr: Arc<Tracker>, label: String }
impl Drop for Spy {
    fn drop(self: &mut Spy) {
        let _ = AtomicI64::fetch_add(&Arc::as_ref(&self.tr).dropped, 1i64, Ordering::SeqCst);
    }
}
impl Eq for Spy {
    fn eq(self: &Spy, other: &Spy) -> Bool { self.label == other.label }
}
fn mk(tr: &Arc<Tracker>, s: &str) -> Spy {
    let _ = AtomicI64::fetch_add(&Arc::as_ref(tr).created, 1i64, Ordering::SeqCst);
    Spy { tr: Arc::clone(tr), label: String::from(s) }
}

fn repro_param(txt: String) -> usize {
    let mut vs: Vec<String> = Vec::new();
    Vec::push(&mut vs, String::from("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"));
    let _ = find_idx(vs.len()) { i => vs[i] == txt };
    Vec::push(&mut vs, txt);
    vs.len()
}

fn call_once<F>(f: F) where F: Use<[0, 1]>, F: Fn<(), Output = ()> { f() }
fn ignore_once<F>(_f: F) where F: Use<[0, 1]>, F: Fn<(), Output = ()> {}

fn main() -> i64 / Console {
    let tr = Arc::new(Tracker { created: AtomicI64::new(0i64), dropped: AtomicI64::new(0i64) });
    {
        // 1. Exact String repro: cmp inside find_idx closure, then Vec::push(txt)
        let mut vs: Vec<String> = Vec::new();
        Vec::push(&mut vs, String::from("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"));
        let txt = String::from("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb");
        let _ = find_idx(vs.len()) { i => vs[i] == txt };
        Vec::push(&mut vs, txt);

        // 2. Multi-iteration cmp without later move
        let mut vs2: Vec<String> = Vec::new();
        Vec::push(&mut vs2, String::from("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"));
        Vec::push(&mut vs2, String::from("cccccccccccccccccccccccccccccc"));
        Vec::push(&mut vs2, String::from("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"));
        let txt2 = String::from("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb");
        let hit = find_idx(vs2.len()) { i => vs2[i] == txt2 };
        let pred = fn(i: usize) -> Bool { vs2[i] == txt2 };
        let hit2 = find_idx(vs2.len(), pred);

        // 3. Function parameter variant
        let plen = repro_param(String::from("dddddddddddddddddddddddddddddd"));

        // 4. Spy drop-count verification: cmp + push, multi-iter, called/uncalled/conditional Use<[0, 1]> closures
        let mut sv: Vec<Spy> = Vec::new();
        Vec::push(&mut sv, mk(&tr, "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"));
        let sp = mk(&tr, "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb");
        let _ = find_idx(sv.len()) { i => sv[i] == sp };
        Vec::push(&mut sv, sp);

        let sp2 = mk(&tr, "cccccccccccccccccccccccccccccc");
        call_once { let _x = sp2; () };
        let sp3 = mk(&tr, "dddddddddddddddddddddddddddddd");
        ignore_once { let _x = sp3; () };
        let sp4 = mk(&tr, "eeeeeeeeeeeeeeeeeeeeeeeeeeeeee");
        if(false) { call_once { let _x = sp4; () } };

        println(vs.len() as i64);
        println(match(hit) { Some(v) => v as i64, None => -1 });
        println(match(hit2) { Some(v) => v as i64, None => -1 });
        println(plen as i64);
    };
    let c = AtomicI64::load(&Arc::as_ref(&tr).created, Ordering::SeqCst);
    let d = AtomicI64::load(&Arc::as_ref(&tr).dropped, Ordering::SeqCst);
    println(c);
    println(d);
    if(c == d and { c == 5i64 }) { 0 } else { 1 }
}
EOF
cat > "$work/08_closure_cmp_borrow_string_no_double_free.expect" << 'EOF'
2
2
2
2
5
5
0
EOF
run_case 08_closure_cmp_borrow_string_no_double_free

echo "=== Summary: LLVM ${llvm_pass}/${total} PASS, C99-ASan+UBSan+LSan ${san_pass}/${total} PASS ==="
if [ "$llvm_fail" -ne 0 ] || [ "$san_fail" -ne 0 ]; then
    exit 1
fi
