#!/bin/sh
# End-to-end CI test suite for Zig-style zero-macro comptime enum reflection:
#   1. Type-level introspection: `is_enum`, `is_struct`, `variant_count`, `for_variants_of`, `variant_tag`
#      (runtime + `comptime { ... }` blocks + `const` items + Core/SSA dead-branch checks)
#   2. `for_variants` + nested `for_fields` on unit, tuple, struct (`Drop`: String/Vec),
#      generic (`Either<L, R>`), single-variant enums, generic payload helpers, and temp borrows
#   3. Killer zero-macro demo: ONE generic `debug_any<T>`, `hash_any<T>`, and `eq_any<T>`
#      working seamlessly on BOTH structs AND enums (Native LLVM + x86-64 + C99 Clang ASan/LSan)
#   4. `for_variants_mut` + `for_fields_mut` mutating payload fields in place (runtime + comptime)
#   5. Clear `E0502` diagnostics on non-enum `for_variants` / `for_variants_of` and enum `for_fields`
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

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-comptime-variants.XXXXXX")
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
    needle1=$3
    needle2=${4:-}
    out="$tmp/$name.err"
    if timeout 60s "$g2" native "$src" -o "$tmp/$name.bin" > "$out" 2>&1; then
        bad "$name" "expected compile failure containing '$needle1', but succeeded"
        return
    fi
    if grep -Fq "$needle1" "$out" && { [ -z "$needle2" ] || grep -Fq "$needle2" "$out"; }; then
        ok "$name"
    else
        bad "$name" "error did not contain '$needle1' '$needle2'; got: $(cat "$out")"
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

echo "=== Glorious comptime enum reflection suite ($g2) ==="

# ------------------------------------------------------------------ 1. Type-level introspection (runtime + comptime blocks)
cat > "$tmp/t1_introspect.glorious" <<'EOF'
use std::host::{Console, println};
use std::comptime::{
    comptime_assert, is_enum, is_struct, variant_count,
    is_enum_of, is_struct_of, variant_count_of, variant_tag,
    for_variants_of
};

enum Color { Red, Green, Blue }
enum Role {
    Guest,
    Mod(u8),
    Pair(i64, String),
    Admin { level: u8, tag: String }
}
enum Solo { Only(i64) }
enum Either<L, R> { Left(L), Right(R) }
struct Point { x: i64, y: i64 }

const ROLE_IS_ENUM: Bool = comptime { is_enum::<Role>() };
const ROLE_IS_STRUCT: Bool = comptime { is_struct::<Role>() };
const ROLE_VCOUNT: usize = comptime { variant_count::<Role>() };
const POINT_IS_ENUM: Bool = comptime { is_enum::<Point>() };
const POINT_IS_STRUCT: Bool = comptime { is_struct::<Point>() };
const BOOL_IS_ENUM: Bool = comptime { is_enum::<Bool>() };
const BOOL_IS_STRUCT: Bool = comptime { is_struct::<Bool>() };
const SOLO_IS_ENUM: Bool = comptime { is_enum::<Solo>() };
const SOLO_IS_STRUCT: Bool = comptime { is_struct::<Solo>() };

const ROLE_SUMMARY: String = comptime {
    let mut s = String::new();
    for_variants_of<Role>() { name, tag, fcnt =>
        when(tag > 0usize) { s.push_str(",") };
        s.push_str(name);
        s.push_str(":");
        if(tag == 0usize) { s.push_str("0") }
        else if(tag == 1usize) { s.push_str("1") }
        else if(tag == 2usize) { s.push_str("2") }
        else { s.push_str("3") };
        s.push_str("/");
        if(fcnt == 0usize) { s.push_str("0") }
        else if(fcnt == 1usize) { s.push_str("1") }
        else { s.push_str("2") }
    };
    s
};

const CT_TAG_CHECK: usize = comptime {
    let c = Color::Blue;
    variant_tag(&c)
};

fn main() / {Console} {
    comptime_assert(is_enum::<Color>(), "Color is enum");
    comptime_assert(is_enum::<Role>(), "Role is enum");
    comptime_assert(is_enum::<Solo>(), "Solo is enum");
    comptime_assert(is_enum::<Either<i64, String>>(), "Either is enum");
    comptime_assert(is_enum::<Option<i64>>(), "Option<i64> is enum");
    comptime_assert(not(is_enum::<Point>()), "Point is not enum");
    comptime_assert(not(is_enum::<(i64, u8)>()), "tuple is not enum");
    comptime_assert(not(is_enum::<i64>()), "i64 is not enum");
    comptime_assert(not(is_enum::<Bool>()), "Bool is not enum");

    comptime_assert(is_struct::<Point>(), "Point is struct");
    comptime_assert(is_struct::<(i64, u8)>(), "tuple is struct");
    comptime_assert(is_struct::<()>(), "unit is struct");
    comptime_assert(not(is_struct::<Role>()), "Role is not struct");
    comptime_assert(not(is_struct::<Solo>()), "Solo is not struct");
    comptime_assert(not(is_struct::<i64>()), "i64 is not struct");
    comptime_assert(not(is_struct::<Bool>()), "Bool is not struct");

    comptime_assert(variant_count::<Color>() == 3usize, "Color has 3 variants");
    comptime_assert(variant_count::<Role>() == 4usize, "Role has 4 variants");
    comptime_assert(variant_count::<Solo>() == 1usize, "Solo has 1 variant");
    comptime_assert(variant_count::<Either<i64, u8>>() == 2usize, "Either has 2 variants");
    comptime_assert(variant_count::<Point>() == 0usize, "Point has 0 variants");
    comptime_assert(variant_count::<i64>() == 0usize, "i64 has 0 variants");
    comptime_assert(variant_count::<Bool>() == 0usize, "Bool has 0 variants");

    let mut rt_desc = String::new();
    for_variants_of<Role>() { name, tag, fcnt =>
        when(tag > 0usize) { rt_desc.push_str(",") };
        push_parts(&mut rt_desc, (name, ":", tag, "/", fcnt))
    };

    let r0 = Role::Guest;
    let r1 = Role::Mod(3u8);
    let r2 = Role::Pair(9, String::from("hi"));
    let r3 = Role::Admin { level: 5u8, tag: String::from("ops") };
    let pt = Point { x: 1, y: 2 };

    let mut out = String::new();
    push_parts(&mut out, (
        format(&ROLE_IS_ENUM).as_str(), ",", format(&ROLE_IS_STRUCT).as_str(), ",", ROLE_VCOUNT, "|",
        format(&POINT_IS_ENUM).as_str(), ",", format(&POINT_IS_STRUCT).as_str(), "|",
        format(&BOOL_IS_ENUM).as_str(), ",", format(&BOOL_IS_STRUCT).as_str(), "|",
        format(&SOLO_IS_ENUM).as_str(), ",", format(&SOLO_IS_STRUCT).as_str(), "|",
        ROLE_SUMMARY.as_str(), "|", rt_desc.as_str(), "|",
        variant_tag(&r0), ",", variant_tag(&r1), ",", variant_tag(&r2), ",", variant_tag(&r3), ",", CT_TAG_CHECK, "|",
        format(&is_enum_of(&r1)).as_str(), ",", format(&is_struct_of(&pt)).as_str(), ",", variant_count_of(&r1)
    ));
    println(out.as_str())
}
EOF

want_t1='true,false,4|false,true|false,false|true,false|Guest:0/0,Mod:1/1,Pair:2/2,Admin:3/2|Guest:0/0,Mod:1/1,Pair:2/2,Admin:3/2|0,1,2,3,2|true,true,4'
run_expect_out "t1_introspect" "$tmp/t1_introspect.glorious" "$want_t1"
run_expect_asan "t1_introspect" "$tmp/t1_introspect.glorious" "$want_t1"

# Verify zero runtime reflection / dead-branch elimination for `if(is_enum::<T>())`
cat > "$tmp/t1_dead.glorious" <<'EOF'
use std::comptime::{is_enum, is_struct, variant_count};
enum E { A, B(i64) }
struct S { x: i64 }
fn pick<T>() -> i64 {
    if(is_enum::<T>()) { variant_count::<T>() as i64 }
    else if(is_struct::<T>()) { 100 }
    else { 999 }
}
fn main() -> i64 { pick::<E>() + pick::<S>() + pick::<i64>() }
EOF
"$g2" ssa "$tmp/t1_dead.glorious" > "$tmp/t1_dead.ssa"
if ! grep -Fq "%if_" "$tmp/t1_dead.ssa"; then
    ok "t1_is_enum_dead_branch_eliminated"
else
    bad "t1_is_enum_dead_branch_eliminated" "expected zero %if_ runtime branches in SSA for is_enum/is_struct"
fi

# ------------------------------------------------------------------ 2. for_variants + nested for_fields across all enum kinds
cat > "$tmp/t2_variants_all.glorious" <<'EOF'
use std::host::{Console, println};
use std::vec::{Vec};
use std::comptime::{for_variants, for_fields, field_count_of, type_name_of};

enum Color { Red, Green, Blue }
enum Shape { Dot, Circle(i64), Rect(i64, i64) }
enum Solo { Only(i64, String) }
enum Either<L, R> { Left(L), Right(R) }
enum Rich {
    Empty,
    Boxed(String),
    Meta { id: i64, tags: Vec<String> }
}

// Separate generic helper taking payload `&P` to prove distinct variant specializations don't collide.
fn format_payload<P>(p: &P, out: &mut String) {
    when(field_count_of(p) > 0usize) {
        out.push_str("(");
        let mut first = true;
        for_fields(p) { fname, fval =>
            when(not(first)) { out.push_str(", ") };
            first = false;
            out.push_str(fname);
            out.push_str(":");
            out.push_str(type_name_of(fval));
            out.push_str("=");
            out.push_str(format_debug(fval).as_str())
        };
        out.push_str(")")
    }
}

fn show_enum<T>(v: &T) -> String {
    let mut out = String::new();
    for_variants(v) { vname, payload =>
        out.push_str(vname);
        format_payload(payload, &mut out)
    };
    out
}

fn main() / {Console} {
    let c = Color::Green;
    let s0 = Shape::Dot;
    let s1 = Shape::Circle(7);
    let s2 = Shape::Rect(3, 4);
    let solo = Solo::Only(99, String::from("one"));
    let el: Either<i64, String> = Either::Left(42);
    let er: Either<i64, String> = Either::Right(String::from("ok"));
    let mut tags = Vec::new();
    Vec::push(&mut tags, String::from("a"));
    Vec::push(&mut tags, String::from("b"));
    let rich = Rich::Meta { id: 7, tags: tags };

    println(show_enum(&c).as_str());
    println(show_enum(&s0).as_str());
    println(show_enum(&s1).as_str());
    println(show_enum(&s2).as_str());
    println(show_enum(&solo).as_str());
    println(show_enum(&el).as_str());
    println(show_enum(&er).as_str());
    println(show_enum(&rich).as_str());
    // Temporary rvalue borrow with Drop payload
    println(show_enum(&Rich::Boxed(String::from("temp-drop"))).as_str())
}
EOF

want_t2='Green
Dot
Circle(0:i64=7)
Rect(0:i64=3, 1:i64=4)
Only(0:i64=99, 1:String="one")
Left(0:i64=42)
Right(0:String="ok")
Meta(id:i64=7, tags:Vec<String>=["a", "b"])
Boxed(0:String="temp-drop")'
run_expect_out "t2_variants_all_kinds" "$tmp/t2_variants_all.glorious" "$want_t2"
run_expect_asan "t2_variants_all_kinds" "$tmp/t2_variants_all.glorious" "$want_t2"

# ------------------------------------------------------------------ 3. Killer demo: ONE generic debug_any + hash_any + eq_any for structs AND enums!
cat > "$tmp/t3_killer_demo.glorious" <<'EOF'
use std::host::{Console, println};
use std::hash::{Hash, combine};
use std::comptime::{
    is_enum, type_name, field_count_of, variant_tag,
    for_fields, for_fields_pair, for_variants, for_variants_pair
};

enum Role {
    Guest,
    Mod(u8),
    Admin { level: u8, tag: String }
}

struct User {
    id: i64,
    name: String,
    role: Role
}

// ONE zero-macro generic Debug formatter for ANY struct OR enum!
fn debug_any<T>(x: &T, out: &mut String) {
    if(is_enum::<T>()) {
        for_variants(x) { vname, payload =>
            out.push_str(vname);
            when(field_count_of(payload) > 0usize) {
                out.push_str("(");
                let mut first = true;
                for_fields(payload) { fname, fval =>
                    when(not(first)) { out.push_str(", ") };
                    first = false;
                    out.push_str(fname);
                    out.push_str("=");
                    out.push_str(format_debug(fval).as_str())
                };
                out.push_str(")")
            }
        }
    } else {
        out.push_str(type_name::<T>());
        out.push_str("{");
        let mut first = true;
        for_fields(x) { fname, fval =>
            when(not(first)) { out.push_str(", ") };
            first = false;
            out.push_str(fname);
            out.push_str("=");
            out.push_str(format_debug(fval).as_str())
        };
        out.push_str("}")
    }
}

// ONE zero-macro generic Hash function for ANY struct OR enum!
fn hash_any<T>(x: &T) -> i64 {
    let mut h = 1469598103934665603i64;
    if(is_enum::<T>()) {
        h = combine(h, variant_tag(x) as i64);
        for_variants(x) { _, payload =>
            for_fields(payload) { _, fval =>
                h = combine(h, Hash::hash(fval))
            }
        }
    } else {
        for_fields(x) { _, fval =>
            h = combine(h, Hash::hash(fval))
        }
    };
    h
}

// ONE zero-macro generic Eq function for ANY struct OR enum!
fn eq_any<T>(a: &T, b: &T) -> Bool {
    if(is_enum::<T>()) {
        let mut same = false;
        for_variants_pair(a, b) { _, pa, pb =>
            same = true;
            for_fields_pair(pa, pb) { _, fa, fb =>
                when(same) { same = Eq::eq(fa, fb) }
            }
        };
        same
    } else {
        let mut same = true;
        for_fields_pair(a, b) { _, fa, fb =>
            when(same) { same = Eq::eq(fa, fb) }
        };
        same
    }
}

impl Debug for Role {
    fn fmt(self: &Role, f: &mut Formatter) {
        let mut s = String::new();
        debug_any(self, &mut s);
        Formatter::write_str(f, s.as_str())
    }
}

impl Hash for Role {
    fn hash(self: &Role) -> i64 { hash_any(self) }
}

impl Eq for Role {
    fn ==(a: Role, b: Role) -> Bool { eq_any(&a, &b) }
    fn eq(a: &Role, b: &Role) -> Bool { eq_any(a, b) }
}

impl Debug for User {
    fn fmt(self: &User, f: &mut Formatter) {
        let mut s = String::new();
        debug_any(self, &mut s);
        Formatter::write_str(f, s.as_str())
    }
}

impl Hash for User {
    fn hash(self: &User) -> i64 { hash_any(self) }
}

impl Eq for User {
    fn ==(a: User, b: User) -> Bool { eq_any(&a, &b) }
    fn eq(a: &User, b: &User) -> Bool { eq_any(a, b) }
}

fn main() / {Console} {
    let u1 = User { id: 1, name: String::from("ada"), role: Role::Guest };
    let u2 = User { id: 2, name: String::from("grace"), role: Role::Mod(4u8) };
    let u3 = User { id: 3, name: String::from("linus"), role: Role::Admin { level: 9u8, tag: String::from("kernel") } };
    let u3_dup = User { id: 3, name: String::from("linus"), role: Role::Admin { level: 9u8, tag: String::from("kernel") } };
    let u3_diff = User { id: 3, name: String::from("linus"), role: Role::Admin { level: 8u8, tag: String::from("kernel") } };

    let mut d1 = String::new(); debug_any(&u1, &mut d1);
    let mut d2 = String::new(); debug_any(&u2, &mut d2);
    let mut d3 = String::new(); debug_any(&u3, &mut d3);
    let mut dr = String::new(); debug_any(&u3.role, &mut dr);

    let h_same = hash_any(&u3) == hash_any(&u3_dup);
    let h_diff = hash_any(&u1) != hash_any(&u2) and { hash_any(&u3) != hash_any(&u3_diff) };
    let e_same = eq_any(&u3, &u3_dup) and { eq_any(&u3.role, &u3_dup.role) };
    let e_diff = not(eq_any(&u1, &u2)) and { not(eq_any(&u3, &u3_diff)) } and { not(eq_any(&u1.role, &u2.role)) };

    println(d1.as_str());
    println(d2.as_str());
    println(d3.as_str());
    println(dr.as_str());
    println(str_cat((format(&h_same).as_str(), "|", format(&h_diff).as_str(), "|", format(&e_same).as_str(), "|", format(&e_diff).as_str())).as_str())
}
EOF

want_t3='User{id=1, name="ada", role=Guest}
User{id=2, name="grace", role=Mod(0=4)}
User{id=3, name="linus", role=Admin(level=9, tag="kernel")}
Admin(level=9, tag="kernel")
true|true|true|true'
run_expect_out "t3_killer_demo_llvm" "$tmp/t3_killer_demo.glorious" "$want_t3"
run_expect_asan "t3_killer_demo" "$tmp/t3_killer_demo.glorious" "$want_t3"

# Verify zero runtime reflection overhead in SSA
"$g2" ssa "$tmp/t3_killer_demo.glorious" > "$tmp/t3_killer_demo.ssa"
if ! grep -Fq "Reflect" "$tmp/t3_killer_demo.ssa" && ! grep -Fq "Described" "$tmp/t3_killer_demo.ssa" && ! grep -Fq "for_variants" "$tmp/t3_killer_demo.ssa" && ! grep -Fq "for_fields" "$tmp/t3_killer_demo.ssa"; then
    ok "t3_zero_runtime_reflection_overhead"
else
    bad "t3_zero_runtime_reflection_overhead" "expected zero Reflect/Described/for_variants/for_fields calls in SSA"
fi

# Direct x86-64 parity on killer demo
if GLORIOUS_BACKEND=x86 timeout 60s "$g2" native "$tmp/t3_killer_demo.glorious" -o "$tmp/t3_killer_demo_x86" > "$tmp/t3_x86.log" 2>&1; then
    got_x86=$(timeout 30s "$tmp/t3_killer_demo_x86" 2>&1) || true
    if [ "$got_x86" = "$want_t3" ]; then
        ok "t3_killer_demo_x86_parity"
    else
        bad "t3_killer_demo_x86_parity" "x86 output differed: [$got_x86]"
    fi
else
    bad "t3_killer_demo_x86_parity" "x86 compile failed: $(cat "$tmp/t3_x86.log")"
fi

# ------------------------------------------------------------------ 4. for_variants_mut mutating payload fields in place (runtime + comptime)
cat > "$tmp/t4_variants_mut.glorious" <<'EOF'
use std::host::{Console, println};
use std::comptime::{for_variants_mut, for_fields_mut, for_variants, for_fields, type_name_of};

enum Packet {
    Ping,
    Count(i64, i64),
    Named { score: i64, label: String }
}

trait Bump {
    fn bump(&mut Self)
}
impl Bump for i64 {
    fn bump(x: &mut i64) { *x = *x + 10 }
}
impl Bump for String {
    fn bump(s: &mut String) { s.push_str("!") }
}

fn bump_packet(p: &mut Packet) {
    for_variants_mut(p) { _, payload =>
        for_fields_mut(payload) { _, fval =>
            Bump::bump(fval)
        }
    }
}

fn dump_packet(p: &Packet) -> String {
    let mut out = String::new();
    for_variants(p) { vname, payload =>
        out.push_str(vname);
        for_fields(payload) { fname, fval =>
            push_parts(&mut out, ("|", fname, "=", format_debug(fval).as_str()))
        }
    };
    out
}

const CT_VARIANT_INSPECT: String = comptime {
    let p = Packet::Named { score: 30, label: String::from("ok") };
    let mut s = String::new();
    for_variants(&p) { vname, payload =>
        s.push_str(vname);
        for_fields(payload) { fname, fval =>
            s.push_str(":");
            s.push_str(fname);
            s.push_str("=");
            s.push_str(type_name_of(fval))
        }
    };
    s
};

fn main() / {Console} {
    let mut p0 = Packet::Ping;
    let mut p1 = Packet::Count(1, 2);
    let mut p2 = Packet::Named { score: 30, label: String::from("ok") };
    bump_packet(&mut p0);
    bump_packet(&mut p1);
    bump_packet(&mut p2);
    println(dump_packet(&p0).as_str());
    println(dump_packet(&p1).as_str());
    println(dump_packet(&p2).as_str());
    println(CT_VARIANT_INSPECT.as_str())
}
EOF

want_t4='Ping
Count|0=11|1=12
Named|score=40|label="ok!"
Named:score=i64:label=String'
run_expect_out "t4_variants_mut" "$tmp/t4_variants_mut.glorious" "$want_t4"
run_expect_asan "t4_variants_mut" "$tmp/t4_variants_mut.glorious" "$want_t4"

# ------------------------------------------------------------------ 5. E0502 diagnostics on invalid targets
cat > "$tmp/t5_err_struct.glorious" <<'EOF'
use std::comptime::{for_variants};
struct Point { x: i64, y: i64 }
fn main() -> i64 {
    let p = Point { x: 1, y: 2 };
    for_variants(&p) { _, _ => () };
    0
}
EOF
run_expect_fail "t5_e0502_for_variants_on_struct" "$tmp/t5_err_struct.glorious" "E0502" "for_variants"

cat > "$tmp/t5_err_scalar.glorious" <<'EOF'
use std::comptime::{for_variants};
fn main() -> i64 {
    let x = 42;
    for_variants(&x) { _, _ => () };
    0
}
EOF
run_expect_fail "t5_e0502_for_variants_on_scalar" "$tmp/t5_err_scalar.glorious" "E0502" "for_variants"

cat > "$tmp/t5_err_variants_of_struct.glorious" <<'EOF'
use std::comptime::{for_variants_of};
struct Point { x: i64, y: i64 }
fn main() -> i64 {
    for_variants_of<Point>() { _, _, _ => () };
    0
}
EOF
run_expect_fail "t5_e0502_for_variants_of_on_struct" "$tmp/t5_err_variants_of_struct.glorious" "E0502" "for_variants_of"

cat > "$tmp/t5_err_for_fields_on_enum.glorious" <<'EOF'
use std::comptime::{for_fields};
enum Color { Red, Blue }
fn main() -> i64 {
    let c = Color::Red;
    for_fields(&c) { _, _ => () };
    0
}
EOF
run_expect_fail "t5_e0502_for_fields_on_enum" "$tmp/t5_err_for_fields_on_enum.glorious" "E0502" "for_fields"

echo "=== comptime-variants suite summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
