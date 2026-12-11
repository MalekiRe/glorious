#!/bin/sh
# End-to-end CI test suite for zero-macro comptime default `Eq`, `Debug`, `Clone`, and `Hash`:
#   1. Empty `impl Debug / Eq / Clone / Hash for ... {}` (with ZERO `use std::comptime::*`!) on:
#      - Plain scalar struct (`Point`)
#      - `Drop` struct (`User` with `String` + `Vec<i64>`) — LLVM + C99 Clang ASan/LSan (0 leaks, 0 UAF)
#      - Tuple struct (`Pair(i64, String)`)
#      - Unit struct (`Marker {}`)
#      - Rich enum with unit, single-tuple, multi-tuple, and struct variants (`Shape`)
#      - Single-variant enum (`Solo`)
#      - Nested structs/enums (`Scene { name: String, shape: Shape }`)
#      - Generic struct & generic enum (`Wrapper<T>`, `Choice<A, B>`)
#   2. Empty-impl `Eq + Hash` structs and enums used directly as `HashMap` keys
#   3. Non-Copy `Drop` equality (`u1 == u2`, `u1 != u2`, temporaries) preserving operands (ASan/LSan clean)
#   4. Custom override preservation (`impl Eq` with only `==`, only `eq`, custom `Debug`/`Clone`/`Hash`)
#   5. Zero runtime reflection overhead verified in LLVM IR (no `for_fields`/`for_variants`/`comptime_clone`/`Reflect`)
#   6. Direct x86-64 backend parity
#   7. Clear diagnostics when a field lacks `Clone` / `Debug`
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS:-}" ]; then
    g2="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    g2=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
else
    g2="$root/build/bootstrap/glorious2"
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-comptime-defaults.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export XDG_CACHE_HOME="$tmp/cache"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export GLORIOUS_LIBRARY="$root/library"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
mkdir -p "$tmp/cache"

CC=${CC:-clang}

pass=0
fail=0

ok() {
    pass=$((pass + 1))
    printf '  PASS  %s\n' "$1"
}

bad() {
    fail=$((fail + 1))
    printf '  FAIL  %s: %s\n' "$1" "$2"
}

run_expect_out() {
    name=$1
    src=$2
    want=$3
    bin="$tmp/$name"
    if ! timeout 60s "$g2" native "$src" -o "$bin" > "$tmp/$name.build.log" 2>&1; then
        bad "$name" "compile failed: $(cat "$tmp/$name.build.log")"
        return
    fi
    got=$(timeout 30s "$bin" 2>&1) || {
        bad "$name" "runtime failed: $got"
        return
    }
    if [ "$got" = "$want" ]; then
        ok "$name"
    else
        bad "$name" "expected [$want], got [$got]"
    fi
}

run_expect_fail() {
    name=$1
    src=$2
    needle=$3
    out="$tmp/$name.err"
    if timeout 60s "$g2" native "$src" -o "$tmp/$name.bin" > "$out" 2>&1; then
        bad "$name" "expected compile failure containing '$needle', but succeeded"
        return
    fi
    if grep -Fq "$needle" "$out"; then
        ok "$name"
    else
        bad "$name" "error did not contain '$needle'; got: $(cat "$out")"
    fi
}

# Build C99 ASan+LSan runtime once for memory/leak verification.
has_asan=0
if command -v "$CC" >/dev/null 2>&1; then
    if timeout 60s "$g2" c --raw-rt "$root/compiler/runtime/rt.glorious" --library "$GLORIOUS_LIBRARY" > "$tmp/rt.c" 2>"$tmp/rt.c.err" \
        && "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$tmp/rt.c" -o "$tmp/rt_san.o" 2>"$tmp/rt.cc.err" \
        && "$CC" -c "$root/compiler/runtime/switch.S" -o "$tmp/switch.o" 2>>"$tmp/rt.cc.err" \
        && "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$root/compiler/runtime/abi_shims.c" -o "$tmp/abi_shims_san.o" 2>>"$tmp/rt.cc.err" \
        && "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer -c "$root/compiler/runtime/intrinsics.c" -o "$tmp/intrinsics_san.o" 2>>"$tmp/rt.cc.err"; then
        has_asan=1
    fi
fi

run_expect_asan() {
    name=$1
    src=$2
    want=$3
    if [ "$has_asan" -ne 1 ]; then
        bad "${name}_asan" "clang ASan runtime failed to build"
        return
    fi
    csrc="$tmp/$name.c"
    cbin="$tmp/${name}_san"
    if ! timeout 60s "$g2" c "$src" -o "$csrc" --library "$GLORIOUS_LIBRARY" > "$tmp/$name.c.log" 2>&1; then
        bad "${name}_asan" "c99 codegen failed: $(cat "$tmp/$name.c.log")"
        return
    fi
    if ! "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer \
        "$csrc" "$tmp/rt_san.o" "$tmp/switch.o" "$tmp/abi_shims_san.o" "$tmp/intrinsics_san.o" \
        -lpthread -ldl -lm -o "$cbin" > "$tmp/$name.asan.cc.log" 2>&1; then
        bad "${name}_asan" "clang ASan build failed: $(cat "$tmp/$name.asan.cc.log")"
        return
    fi
    got=$(ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 timeout 30s "$cbin" 2>&1) || {
        bad "${name}_asan" "ASan/LSan runtime failed: $got"
        return
    }
    if [ "$got" = "$want" ]; then
        ok "${name}_c99_asan_lsan"
    else
        bad "${name}_asan" "expected [$want], got [$got]"
    fi
}

echo "=== Glorious zero-macro comptime default traits suite ($g2) ==="

# ------------------------------------------------------------------ 1. All struct & enum shapes (ZERO `use std::comptime::*`!)
cat > "$tmp/t1_all_shapes.glorious" <<'EOF'
use std::host::{Console, println};
use std::vec::{Vec};
use std::hash::{Hash};

// Plain scalar struct
struct Point { x: i64, y: i64 }
impl Debug for Point {}
impl Eq for Point {}
impl Clone for Point {}
impl Hash for Point {}

// Struct with Drop fields (String + Vec<i64>)
struct User { id: i64, name: String, scores: Vec<i64> }
impl Debug for User {}
impl Eq for User {}
impl Clone for User {}
impl Hash for User {}

// Tuple struct
struct Pair(i64, String)
impl Debug for Pair {}
impl Eq for Pair {}
impl Clone for Pair {}
impl Hash for Pair {}

// Unit struct
struct Marker {}
impl Debug for Marker {}
impl Eq for Marker {}
impl Clone for Marker {}
impl Hash for Marker {}

// Rich enum: unit, single-tuple, multi-tuple, struct variant with Drop field
enum Shape {
    Empty,
    Circle(i64),
    Line(i64, i64),
    Rect { w: i64, h: i64, label: String }
}
impl Debug for Shape {}
impl Eq for Shape {}
impl Clone for Shape {}
impl Hash for Shape {}

// Single-variant enum with Drop field
enum Solo { Only(i64, String) }
impl Debug for Solo {}
impl Eq for Solo {}
impl Clone for Solo {}
impl Hash for Solo {}

// Nested struct containing Drop field + enum
struct Scene { name: String, shape: Shape }
impl Debug for Scene {}
impl Eq for Scene {}
impl Clone for Scene {}
impl Hash for Scene {}

fn main() / {Console} {
    // 1. Point
    let p1 = Point { x: 1, y: 2 };
    let p2 = p1.clone();
    let p3 = Point { x: 1, y: 9 };
    println(format_debug(&p1).as_str());
    let p_ok = (p1 == p2) and { p1 != p3 } and { Eq::eq(&p1, &p2) } and { Hash::hash(&p1) == Hash::hash(&p2) } and { Hash::hash(&p1) != Hash::hash(&p3) };

    // 2. User (Drop: String + Vec<i64>) — verify `==`, `!=`, `clone`, temp comparisons, and operands stay alive!
    let mut s1 = Vec::new(); Vec::push(&mut s1, 10); Vec::push(&mut s1, 20);
    let u1 = User { id: 7, name: String::from("ada lovelace long heap string"), scores: s1 };
    let u2 = u1.clone();
    let mut s3 = Vec::new(); Vec::push(&mut s3, 10); Vec::push(&mut s3, 99);
    let u3 = User { id: 7, name: String::from("ada lovelace long heap string"), scores: s3 };
    let u_eq1 = u1 == u2;
    let u_ne1 = u1 != u3;
    let u_tmp = User { id: 1, name: String::from("temp heap allocation A"), scores: Vec::new() }
        == User { id: 1, name: String::from("temp heap allocation A"), scores: Vec::new() };
    let u_h = Hash::hash(&u1) == Hash::hash(&u2) and { Hash::hash(&u1) != Hash::hash(&u3) };
    // u1 and u2 MUST still be valid after `u1 == u2` and `u1 != u3`!
    println(format_debug(&u1).as_str());
    println(format_debug(&u2).as_str());

    // 3. Tuple struct
    let pr1 = Pair(42, String::from("hello tuple heap string!"));
    let pr2 = clone(&pr1);
    let pr3 = Pair(42, String::from("other"));
    println(format_debug(&pr1).as_str());
    let pr_ok = (pr1 == pr2) and { pr1 != pr3 } and { Hash::hash(&pr1) == Hash::hash(&pr2) } and { Hash::hash(&pr1) != Hash::hash(&pr3) };

    // 4. Unit struct
    let m1 = Marker;
    let m2 = m1.clone();
    println(format_debug(&m1).as_str());
    let m_ok = (m1 == m2) and { not(m1 != m2) } and { Hash::hash(&m1) == Hash::hash(&m2) };

    // 5. Rich enum
    let sh0 = Shape::Empty;
    let sh1 = Shape::Circle(5);
    let sh2 = Shape::Line(1, 2);
    let sh3 = Shape::Rect { w: 3, h: 4, label: String::from("hero-rect-heap-allocated") };
    let sh0c = sh0.clone();
    let sh1c = sh1.clone();
    let sh2c = sh2.clone();
    let sh3c = sh3.clone();
    let sh3d = Shape::Rect { w: 3, h: 5, label: String::from("hero-rect-heap-allocated") };
    println(format_debug(&sh0).as_str());
    println(format_debug(&sh1).as_str());
    println(format_debug(&sh2).as_str());
    println(format_debug(&sh3).as_str());
    let sh_ok = (sh0 == sh0c) and { sh1 == sh1c } and { sh2 == sh2c } and { sh3 == sh3c }
        and { sh0 != sh1 } and { sh1 != sh2 } and { sh3 != sh3d }
        and { Hash::hash(&sh3) == Hash::hash(&sh3c) }
        and { Hash::hash(&sh0) != Hash::hash(&sh1) }
        and { Hash::hash(&sh3) != Hash::hash(&sh3d) };

    // 6. Single-variant enum
    let so1 = Solo::Only(9, String::from("solo-heap-string-data"));
    let so2 = so1.clone();
    println(format_debug(&so1).as_str());
    let so_ok = (so1 == so2) and { Hash::hash(&so1) == Hash::hash(&so2) };

    // 7. Nested struct + enum
    let sc1 = Scene { name: String::from("main-scene-heap-string"), shape: sh3c };
    let sc2 = sc1.clone();
    println(format_debug(&sc1).as_str());
    let sc_ok = (sc1 == sc2) and { Hash::hash(&sc1) == Hash::hash(&sc2) };

    let all_ok = p_ok and { u_eq1 } and { u_ne1 } and { u_tmp } and { u_h } and { pr_ok } and { m_ok } and { sh_ok } and { so_ok } and { sc_ok };
    println(format(&all_ok).as_str())
}
EOF

want_t1='Point { x: 1, y: 2 }
User { id: 7, name: "ada lovelace long heap string", scores: [10, 20] }
User { id: 7, name: "ada lovelace long heap string", scores: [10, 20] }
Pair(42, "hello tuple heap string!")
Marker
Empty
Circle(5)
Line(1, 2)
Rect { w: 3, h: 4, label: "hero-rect-heap-allocated" }
Only(9, "solo-heap-string-data")
Scene { name: "main-scene-heap-string", shape: Rect { w: 3, h: 4, label: "hero-rect-heap-allocated" } }
true'
run_expect_out "t1_all_shapes_llvm" "$tmp/t1_all_shapes.glorious" "$want_t1"
run_expect_asan "t1_all_shapes" "$tmp/t1_all_shapes.glorious" "$want_t1"

# Direct x86-64 parity on all shapes
if GLORIOUS_BACKEND=x86 timeout 60s "$g2" native "$tmp/t1_all_shapes.glorious" -o "$tmp/t1_all_shapes_x86" > "$tmp/t1_x86.log" 2>&1; then
    got_x86=$(timeout 30s "$tmp/t1_all_shapes_x86" 2>&1) || true
    if [ "$got_x86" = "$want_t1" ]; then
        ok "t1_all_shapes_x86_parity"
    else
        bad "t1_all_shapes_x86_parity" "x86 output differed: [$got_x86]"
    fi
else
    bad "t1_all_shapes_x86_parity" "x86 compile failed: $(cat "$tmp/t1_x86.log")"
fi

# ------------------------------------------------------------------ 2. Generics + HashMap keys + Custom overrides
cat > "$tmp/t2_generics_hashmap_overrides.glorious" <<'EOF'
use std::host::{Console, println};
use std::hash::{Hash, HashMap};

// Generic struct & generic enum with empty impls
struct Wrapper<T> { val: T }
impl<T: Debug> Debug for Wrapper<T> {}
impl<T: Eq> Eq for Wrapper<T> {}
impl<T: Clone> Clone for Wrapper<T> {}
impl<T: Hash> Hash for Wrapper<T> {}

enum Choice<A, B> { Left(A), Right(B) }
impl<A: Debug, B: Debug> Debug for Choice<A, B> {}
impl<A: Eq, B: Eq> Eq for Choice<A, B> {}
impl<A: Clone, B: Clone> Clone for Choice<A, B> {}
impl<A: Hash, B: Hash> Hash for Choice<A, B> {}

// Struct & enum keys for HashMap
struct CoordKey { x: i64, y: i64, tag: String }
impl Debug for CoordKey {}
impl Eq for CoordKey {}
impl Clone for CoordKey {}
impl Hash for CoordKey {}

enum RouteKey {
    Home,
    User(i64),
    Asset { dir: String, file: String }
}
impl Debug for RouteKey {}
impl Eq for RouteKey {}
impl Clone for RouteKey {}
impl Hash for RouteKey {}

// Custom Eq override: only `fn ==` defined (ignores `cached`) -> `Eq::eq` MUST still respect custom `==`!
struct CustomOp { id: i64, cached: i64 }
impl Eq for CustomOp {
    fn ==(a: CustomOp, b: CustomOp) -> Bool { a.id == b.id }
}

// Custom Eq override: only `fn eq` defined -> `==` MUST still respect custom `eq`!
struct CustomRef { id: i64, note: String }
impl Eq for CustomRef {
    fn eq(a: &CustomRef, b: &CustomRef) -> Bool { a.id == b.id }
}

fn main() / {Console} {
    // Generic Wrapper<i64> and Wrapper<String>
    let wi1 = Wrapper { val: 42i64 };
    let wi2 = wi1.clone();
    let ws1 = Wrapper { val: String::from("generic-string-heap-payload") };
    let ws2 = ws1.clone();
    println(format_debug(&wi1).as_str());
    println(format_debug(&ws1).as_str());

    // Generic Choice<i64, String>
    let cl: Choice<i64, String> = Choice::Left(10);
    let cr: Choice<i64, String> = Choice::Right(String::from("right-heap-payload"));
    let cl2 = cl.clone();
    let cr2 = cr.clone();
    println(format_debug(&cl).as_str());
    println(format_debug(&cr).as_str());

    // HashMap with empty-impl struct key
    let mut cmap: HashMap<CoordKey, i64> = HashMap::new();
    let k1 = CoordKey { x: 1, y: 2, tag: String::from("alpha-key-heap-buf") };
    let k2 = CoordKey { x: 3, y: 4, tag: String::from("beta-key-heap-buf") };
    HashMap::insert(&mut cmap, k1.clone(), 100);
    HashMap::insert(&mut cmap, k2.clone(), 200);
    let c_v1 = match(HashMap::get(&cmap, &k1)) { Some(v) => *v, None => -1 };
    let c_v2 = match(HashMap::get(&cmap, &k2)) { Some(v) => *v, None => -1 };
    let c_miss = match(HashMap::get(&cmap, &CoordKey { x: 1, y: 2, tag: String::from("other") })) { Some(v) => *v, None => -1 };

    // HashMap with empty-impl enum key
    let mut rmap: HashMap<RouteKey, String> = HashMap::new();
    let r0 = RouteKey::Home;
    let r1 = RouteKey::User(77);
    let r2 = RouteKey::Asset { dir: String::from("static/images"), file: String::from("logo.png") };
    HashMap::insert(&mut rmap, r0.clone(), String::from("index"));
    HashMap::insert(&mut rmap, r1.clone(), String::from("profile"));
    HashMap::insert(&mut rmap, r2.clone(), String::from("img"));
    let rv0 = match(HashMap::get(&rmap, &r0)) { Some(v) => v.clone(), None => String::from("miss") };
    let rv1 = match(HashMap::get(&rmap, &r1)) { Some(v) => v.clone(), None => String::from("miss") };
    let rv2 = match(HashMap::get(&rmap, &r2)) { Some(v) => v.clone(), None => String::from("miss") };
    let rv_miss = match(HashMap::get(&rmap, &RouteKey::User(88))) { Some(v) => v.clone(), None => String::from("miss") };

    // Custom overrides preserved
    let co1 = CustomOp { id: 5, cached: 1 };
    let co2 = CustomOp { id: 5, cached: 999 };
    let co3 = CustomOp { id: 6, cached: 1 };
    let co_ok = (co1 == co2) and { Eq::eq(&co1, &co2) } and { co1 != co3 } and { not(Eq::eq(&co1, &co3)) };

    let crf1 = CustomRef { id: 8, note: String::from("first heap note string") };
    let crf2 = CustomRef { id: 8, note: String::from("second heap note string") };
    let crf3 = CustomRef { id: 9, note: String::from("first heap note string") };
    let crf_ok = (crf1 == crf2) and { Eq::eq(&crf1, &crf2) } and { crf1 != crf3 };

    let gen_ok = (wi1 == wi2) and { ws1 == ws2 } and { cl == cl2 } and { cr == cr2 } and { cl != cr }
        and { Hash::hash(&ws1) == Hash::hash(&ws2) } and { Hash::hash(&cr) == Hash::hash(&cr2) };

    println(str_cat((
        c_v1, ",", c_v2, ",", c_miss, "|",
        rv0.as_str(), ",", rv1.as_str(), ",", rv2.as_str(), ",", rv_miss.as_str(), "|",
        format(&gen_ok).as_str(), ",", format(&co_ok).as_str(), ",", format(&crf_ok).as_str()
    )).as_str())
}
EOF

want_t2='Wrapper<i64> { val: 42 }
Wrapper<String> { val: "generic-string-heap-payload" }
Left(10)
Right("right-heap-payload")
100,200,-1|index,profile,img,miss|true,true,true'
run_expect_out "t2_generics_hashmap_overrides_llvm" "$tmp/t2_generics_hashmap_overrides.glorious" "$want_t2"
run_expect_asan "t2_generics_hashmap_overrides" "$tmp/t2_generics_hashmap_overrides.glorious" "$want_t2"

# ------------------------------------------------------------------ 3. Verify 100% monomorphized LLVM IR (ZERO runtime reflection calls!)
cat > "$tmp/t3_ir_check.glorious" <<'EOF'
use std::hash::{Hash};

struct Point { x: i64, y: i64 }
impl Debug for Point {}
impl Eq for Point {}
impl Clone for Point {}
impl Hash for Point {}

enum Shape {
    Empty,
    Circle(i64),
    Rect { w: i64, h: i64 }
}
impl Debug for Shape {}
impl Eq for Shape {}
impl Clone for Shape {}
impl Hash for Shape {}

fn main() -> i64 {
    let p1 = Point { x: 3, y: 4 };
    let p2 = p1.clone();
    let s1 = Shape::Rect { w: 5, h: 6 };
    let s2 = s1.clone();
    let d1 = format_debug(&p1);
    let d2 = format_debug(&s1);
    let h = Hash::hash(&p2) + Hash::hash(&s2);
    let ok = (p1 == p2) and { s1 == s2 };
    if(ok) { (d1.len() + d2.len()) as i64 + int_and(h, 1) } else { -1 }
}
EOF

if timeout 60s "$g2" ir "$tmp/t3_ir_check.glorious" -o "$tmp/t3_ir_check.bc" > "$tmp/t3_ir.log" 2>&1; then
    if command -v llvm-dis >/dev/null 2>&1; then
        llvm-dis "$tmp/t3_ir_check.bc" -o "$tmp/t3_ir_check.ll"
        if ! grep -Eq "for_fields|for_variants|comptime_clone|Reflect|Described|is_enum|is_struct|variant_tag" "$tmp/t3_ir_check.ll"; then
            ok "t3_llvm_ir_zero_runtime_reflection"
        else
            bad "t3_llvm_ir_zero_runtime_reflection" "found reflection/comptime symbol in LLVM IR: $(grep -E 'for_fields|for_variants|comptime_clone|Reflect|Described|is_enum|is_struct|variant_tag' "$tmp/t3_ir_check.ll" | head -n 5)"
        fi
    else
        # Fallback to SSA check if llvm-dis is not installed
        "$g2" ssa "$tmp/t3_ir_check.glorious" > "$tmp/t3_ir_check.ssa"
        if ! grep -Eq "for_fields|for_variants|comptime_clone|Reflect|Described" "$tmp/t3_ir_check.ssa"; then
            ok "t3_ssa_zero_runtime_reflection"
        else
            bad "t3_ssa_zero_runtime_reflection" "found reflection/comptime symbol in SSA"
        fi
    fi
else
    bad "t3_llvm_ir_zero_runtime_reflection" "ir compile failed: $(cat "$tmp/t3_ir.log")"
fi

# ------------------------------------------------------------------ 4. Clear error diagnostics when a field lacks required trait
cat > "$tmp/t4_missing_clone.glorious" <<'EOF'
struct NoClone { x: i64 }
struct Outer { inner: NoClone }
impl Clone for Outer {}
fn main() -> i64 {
    let o = Outer { inner: NoClone { x: 1 } };
    let o2 = o.clone();
    o2.inner.x
}
EOF
run_expect_fail "t4_error_missing_field_clone" "$tmp/t4_missing_clone.glorious" "NoClone"

cat > "$tmp/t4_missing_debug.glorious" <<'EOF'
struct NoDebug { x: i64 }
struct Outer { inner: NoDebug }
impl Debug for Outer {}
fn main() -> i64 {
    let o = Outer { inner: NoDebug { x: 1 } };
    let s = format_debug(&o);
    s.len() as i64
}
EOF
run_expect_fail "t4_error_missing_field_debug" "$tmp/t4_missing_debug.glorious" "unresolved"

echo "=== comptime-defaults suite summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
