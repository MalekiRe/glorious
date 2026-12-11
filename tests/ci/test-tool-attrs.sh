#!/bin/sh
# End-to-end CI test suite for Open Namespaced Tool Attributes (`#[ns::attr(...)]`),
# Shared `front::attrs` API, `glorious2 metadata --json`, `glorious-fmt` idempotency,
# and zero-overhead Comptime Type/Field/Variant Attribute Reflection.
#
# Coverage:
#   1. Unqualified attribute typos (`#[inlien(always)]`, `#[bogus]`, `#![bogus]`,
#      unqualified field/variant attrs) STILL fail with crisp errors.
#   2. Namespaced attributes (`#[doc::hidden]`, `#[lint::allow(...)]`,
#      `#[verify::ensures(...)]`, `#[verify::spec(...)]`, `#[serde::rename = ...]`,
#      `#[serde::skip]`, `#[cli::order = 1]`, `#![mytool::strict = true]`, `#[a::b::c]`)
#      parse & compile cleanly on functions, structs, struct fields (record & tuple),
#      enum variants, traits, trait methods, effects, consts, and modules,
#      including stacked builtin + namespaced attributes.
#   3. Unbalanced delimiters inside namespaced attributes (`#[mytool::bad(a + (b)]`,
#      `#[mytool::bad(a + [b))]`, `#[mytool::bad = (1 + 2]`) are cleanly rejected.
#   4. `glorious2 metadata <file>` emits valid JSON (`python3 -m json.tool`) with exact
#      file_attrs, item kinds/names/modules/lines/cols/visibility/signatures/effects,
#      struct fields, enum variants, values, key-value args, and raw token payloads.
#   5. Zero-macro comptime attribute reflection: custom JSON serializer + CLI/enum tags
#      using `for_fields`, `for_variants`, `has_type_attr`, `type_attr`, `type_attr_kv`,
#      `has_field_attr`, `field_attr`, `field_attr_kv`, `has_variant_attr`,
#      `variant_attr`, `variant_attr_kv` — verified under LLVM native + C99 Clang
#      ASan/LSan (0 leaks) + LLVM IR check confirming zero runtime attribute strings
#      or skipped field names.
#   6. `glorious-fmt` idempotency on files with namespaced item, field, and variant attrs.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS:-}" ]; then
    g2="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
elif command -v glorious2-base >/dev/null 2>&1; then
    g2=$(command -v glorious2-base)
else
    g2="$root/build/bootstrap/glorious2"
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-tool-attrs.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export XDG_CACHE_HOME="$tmp/cache"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"
mkdir -p "$tmp/cache"

CC=${CC:-clang}
LLVM_DIS=${LLVM_DIS:-llvm-dis}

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
    if timeout 60s "$g2" check "$src" > "$out" 2>&1; then
        bad "$name" "expected check failure containing '$needle1', but succeeded"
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

echo "=== Glorious Open Namespaced Tool Attributes & Reflection Suite ($g2) ==="

# ------------------------------------------------------------------ 1. Unqualified typos STILL rejected
cat > "$tmp/e1_inlien.glorious" <<'EOF'
#[inlien(always)]
fn f() -> i64 { 1 }
fn main() { () }
EOF
run_expect_fail "reject_unqualified_inlien" "$tmp/e1_inlien.glorious" "is not known" "inlien"

cat > "$tmp/e2_bogus.glorious" <<'EOF'
#[bogus]
fn f() -> i64 { 1 }
fn main() { () }
EOF
run_expect_fail "reject_unqualified_bogus" "$tmp/e2_bogus.glorious" "is not known" "bogus"

cat > "$tmp/e3_inner_bogus.glorious" <<'EOF'
#![bogus]
fn main() { () }
EOF
run_expect_fail "reject_unqualified_inner_bogus" "$tmp/e3_inner_bogus.glorious" "is not known" "bogus"

cat > "$tmp/e4_field_unqualified.glorious" <<'EOF'
struct BadField {
    #[bogus]
    x: i64
}
fn main() { () }
EOF
run_expect_fail "reject_unqualified_field_attr" "$tmp/e4_field_unqualified.glorious" "must be namespaced" "bogus"

cat > "$tmp/e5_variant_unqualified.glorious" <<'EOF'
enum BadEnum {
    #[bogus]
    A
}
fn main() { () }
EOF
run_expect_fail "reject_unqualified_variant_attr" "$tmp/e5_variant_unqualified.glorious" "must be namespaced" "bogus"

# ------------------------------------------------------------------ 2. Namespaced attrs across all item/field/variant kinds
cat > "$tmp/t1_all_forms.glorious" <<'EOF'
#![mytool::strict = true]
#![lint::allow(GLINT001, GLINT003)]

use std::host::{run_host, println};

#[doc::hidden]
#[inline(always)]
#[verify::ensures(res => res >= a && res >= b)]
#[verify::spec(cert = "a.gproof", timeout = 5)]
pub fn max_val(a: i64, b: i64) -> i64 {
    if(a >= b) { a } else { b }
}

#[inline(never)]
#[a::b::c(flag = true, items = [1, 2, 3])]
fn add_one(x: i64) -> i64 { x + 1 }

#[doc::tag = "model"]
#[repr(C)]
pub struct Pair(#[cli::order = 1] pub i64, #[cli::order = 2] pub i64);

#[serde::container(deny_unknown = true)]
pub struct User {
    #[serde::rename = "user_id"]
    #[cli::flag(short = "u")]
    pub id: i64,
    #[serde::skip]
    pub secret: String,
    pub name: String
}

#[serde::tagged(field = "type")]
pub enum Msg {
    #[serde::tag = "ping"]
    Ping,
    #[doc::hidden]
    #[serde::tag = "data"]
    Data(#[serde::rename = "payload"] i64)
}

#[doc::group = "traits"]
pub trait Label {
    #[doc::hidden]
    fn label(self: &Self) -> i64;
}

impl Label for Pair {
    #[lint::allow(GLINT002)]
    fn label(self: &Pair) -> i64 { self.0 + self.1 }
}

#[doc::group = "effects"]
pub effect PingEff {
    ping() -> i64
}

#[doc::group = "consts"]
pub const LIMIT: i64 = 42;

#[mytool::section = "helpers"]
pub mod helpers {
    #![mytool::inner_flag = true]
    #[doc::hidden]
    pub fn triple(x: i64) -> i64 { x * 3 }
}

fn main() {
    run_host({
        let p = Pair(10, 20);
        let u = User { id: 7, secret: String::from("hush"), name: String::from("Ada") };
        let m = Msg::Data(5);
        let mv = match(m) { Msg::Ping => 0, Msg::Data(v) => v };
        let total = max_val(p.label(), add_one(u.id)) + mv + LIMIT + helpers::triple(2);
        println(total.to_string().as_str())
    })
}
EOF
run_expect_out "namespaced_all_forms" "$tmp/t1_all_forms.glorious" "83"

# ------------------------------------------------------------------ 3. Unbalanced brackets rejected cleanly
cat > "$tmp/e6_unbalanced_paren.glorious" <<'EOF'
#[mytool::bad(a + (b)]
fn f() -> i64 { 1 }
fn main() { () }
EOF
run_expect_fail "reject_unbalanced_paren" "$tmp/e6_unbalanced_paren.glorious" "unbalanced delimiter"

cat > "$tmp/e7_unbalanced_bracket.glorious" <<'EOF'
#[mytool::bad(a + [b))]
fn f() -> i64 { 1 }
fn main() { () }
EOF
run_expect_fail "reject_unbalanced_bracket" "$tmp/e7_unbalanced_bracket.glorious" "unbalanced delimiter"

cat > "$tmp/e8_unbalanced_eq.glorious" <<'EOF'
#[mytool::bad = (1 + 2]
fn f() -> i64 { 1 }
fn main() { () }
EOF
run_expect_fail "reject_unbalanced_eq" "$tmp/e8_unbalanced_eq.glorious" "unbalanced delimiter"

# ------------------------------------------------------------------ 4. glorious2 metadata --json
meta_json="$tmp/meta.json"
if timeout 60s "$g2" metadata --json "$tmp/t1_all_forms.glorious" --library "$GLORIOUS_LIBRARY" > "$meta_json" 2>"$tmp/meta.err"; then
    if python3 -m json.tool "$meta_json" > /dev/null 2>"$tmp/meta_parse.err"; then
        ok "metadata_valid_json"
    else
        bad "metadata_valid_json" "invalid JSON: $(cat "$tmp/meta_parse.err")"
    fi
    if python3 - "$meta_json" <<'PYEOF'
import json, sys

with open(sys.argv[1], "r", encoding="utf-8") as f:
    data = json.load(f)

fattrs = {a["path"]: a for a in data["file_attrs"]}
assert "mytool::strict" in fattrs, f"missing mytool::strict in {fattrs}"
assert fattrs["mytool::strict"]["inner"] is True
assert fattrs["mytool::strict"]["namespace"] == "mytool"
assert fattrs["mytool::strict"]["name"] == "strict"
assert fattrs["mytool::strict"]["value"] == "true"
assert fattrs["mytool::strict"]["raw"] == "true"

assert "lint::allow" in fattrs
assert [arg["value"] for arg in fattrs["lint::allow"]["args"]] == ["GLINT001", "GLINT003"]

by_name = {(it["kind"], it["name"]): it for it in data["items"]}

fn_max = by_name[("fn", "max_val")]
assert fn_max["visibility"] == "pub"
assert fn_max["line"] > 0 and fn_max["col"] > 0
assert "fn max_val(a: i64, b: i64) -> i64" in fn_max["signature"]
fn_attrs = {a["path"]: a for a in fn_max["attrs"]}
assert "doc::hidden" in fn_attrs
assert fn_attrs["verify::ensures"]["raw"] == "res => res >= a && res >= b"
spec_kv = {a["key"]: a["value"] for a in fn_attrs["verify::spec"]["args"]}
assert spec_kv == {"cert": "a.gproof", "timeout": "5"}, spec_kv

st_user = by_name[("struct", "User")]
user_fields = {fl["name"]: fl for fl in st_user["fields"]}
assert list(user_fields.keys()) == ["id", "secret", "name"]
id_attrs = {a["path"]: a for a in user_fields["id"]["attrs"]}
assert id_attrs["serde::rename"]["value"] == "user_id"
assert id_attrs["serde::rename"]["raw"] == '"user_id"'
assert id_attrs["cli::flag"]["args"] == [{"key": "short", "value": "u"}]
assert any(a["path"] == "serde::skip" for a in user_fields["secret"]["attrs"])

en_msg = by_name[("enum", "Msg")]
variants = {v["name"]: v for v in en_msg["variants"]}
assert list(variants.keys()) == ["Ping", "Data"]
assert any(a["path"] == "serde::tag" and a["value"] == "ping" for a in variants["Ping"]["attrs"])
assert any(a["path"] == "doc::hidden" for a in variants["Data"]["attrs"])
assert any(a["path"] == "serde::tag" and a["value"] == "data" for a in variants["Data"]["attrs"])
assert variants["Data"]["fields"][0]["attrs"][0]["path"] == "serde::rename"
assert variants["Data"]["fields"][0]["attrs"][0]["value"] == "payload"

assert ("trait", "Label") in by_name
assert ("effect", "PingEff") in by_name
assert ("const", "LIMIT") in by_name
assert ("mod", "helpers") in by_name
assert any(a["path"] == "mytool::inner_flag" and a["value"] == "true" for a in by_name[("mod", "helpers")]["inner_attrs"])
PYEOF
    then
        ok "metadata_json_schema_and_values"
    else
        bad "metadata_json_schema_and_values" "JSON assertion failed; payload: $(cat "$meta_json")"
    fi
else
    bad "metadata_command" "glorious2 metadata failed: $(cat "$tmp/meta.err")"
fi

# ------------------------------------------------------------------ 5. Comptime attribute reflection + LLVM IR + C99 ASan/LSan
cat > "$tmp/t2_comptime_reflect.glorious" <<'EOF'
use std::host::{run_host, println};
use std::comptime::{
    comptime_assert, for_fields, for_variants,
    has_type_attr, type_attr, type_attr_kv,
    has_field_attr, field_attr, field_attr_kv,
    has_variant_attr, variant_attr, variant_attr_kv
};

#[serde::container = "user_v1"]
#[cli::group(name = "accounts")]
struct User {
    #[serde::rename = "user_id"]
    #[cli::flag(short = "u", help = "numeric id")]
    pub id: i64,
    #[serde::skip]
    pub secret_token_xyz: String,
    #[cli::flag(short = "n")]
    pub name: String
}

#[serde::tagged = "kind"]
enum Msg {
    #[serde::tag = "ping"]
    #[cli::cmd(alias = "p")]
    Ping,
    #[serde::tag = "data"]
    Data(i64),
    Plain
}

trait JsonVal {
    fn push_json(self: &Self, out: &mut String);
}
impl JsonVal for i64 {
    fn push_json(self: &i64, out: &mut String) { out.push_str((*self).to_string().as_str()) }
}
impl JsonVal for String {
    fn push_json(self: &String, out: &mut String) {
        out.push('"'); out.push_str(self.as_str()); out.push('"')
    }
}

fn to_json_struct<T>(val: &T) -> String {
    let mut out = String::from("{");
    let mut first = true;
    for_fields(val) { fname, fval =>
        when(not(has_field_attr::<T>(fname, "serde::skip"))) {
            when(not(first)) { out.push(',') };
            first = false;
            let renamed = field_attr::<T>(fname, "serde::rename");
            let key = if(renamed.len() > 0) { renamed } else { fname };
            out.push('"');
            out.push_str(key);
            out.push_str("\":");
            JsonVal::push_json(fval, &mut out)
        }
    };
    out.push('}');
    out
}

fn enum_tag_of<T>(val: &T) -> &'static str {
    let mut out: &'static str = "";
    for_variants(val) { vname, _payload =>
        let tag = variant_attr::<T>(vname, "serde::tag");
        out = if(tag.len() > 0) { tag } else { vname }
    };
    out
}

const CT_OK: Bool = comptime {
    has_type_attr::<User>("serde::container")
        and { type_attr::<User>("serde::container") == "user_v1" }
        and { type_attr_kv::<User>("cli::group", "name") == "accounts" }
        and { has_field_attr::<User>("secret_token_xyz", "serde::skip") }
        and { not(has_field_attr::<User>("name", "serde::skip")) }
        and { field_attr::<User>("id", "serde::rename") == "user_id" }
        and { field_attr_kv::<User>("id", "cli::flag", "short") == "u" }
        and { field_attr_kv::<User>("id", "cli::flag", "help") == "numeric id" }
        and { has_variant_attr::<Msg>("Ping", "serde::tag") }
        and { variant_attr::<Msg>("Ping", "serde::tag") == "ping" }
        and { variant_attr_kv::<Msg>("Ping", "cli::cmd", "alias") == "p" }
        and { variant_attr::<Msg>("Data", "serde::tag") == "data" }
        and { not(has_variant_attr::<Msg>("Plain", "serde::tag")) }
        and { variant_attr::<Msg>("Plain", "serde::tag") == "" }
};

fn main() {
    comptime_assert(CT_OK, "comptime attribute reflection must hold");
    run_host({
        let u = User { id: 42, secret_token_xyz: String::from("DO_NOT_LEAK"), name: String::from("Ada") };
        let j = to_json_struct(&u);
        let m1 = Msg::Ping;
        let m2 = Msg::Data(9);
        let m3 = Msg::Plain;
        let short_id = field_attr_kv::<User>("id", "cli::flag", "short");
        let short_name = field_attr_kv::<User>("name", "cli::flag", "short");
        let cont = type_attr::<User>("serde::container");
        let out = str_cat((
            j.as_str(), "|",
            enum_tag_of(&m1), ",", enum_tag_of(&m2), ",", enum_tag_of(&m3), "|",
            short_id, ",", short_name, "|", cont
        ));
        println(out.as_str())
    })
}
EOF
want_reflect='{"user_id":42,"name":"Ada"}|ping,data,Plain|u,n|user_v1'
run_expect_out "comptime_attr_reflection_native" "$tmp/t2_comptime_reflect.glorious" "$want_reflect"
run_expect_asan "comptime_attr_reflection" "$tmp/t2_comptime_reflect.glorious" "$want_reflect"

# LLVM IR zero-runtime-overhead check: skipped field name and attribute path strings must NOT appear in IR!
if timeout 60s "$g2" ir "$tmp/t2_comptime_reflect.glorious" -o "$tmp/t2_reflect.bc" --library "$GLORIOUS_LIBRARY" > "$tmp/t2_ir.log" 2>&1; then
    if command -v "$LLVM_DIS" >/dev/null 2>&1; then
        "$LLVM_DIS" "$tmp/t2_reflect.bc" -o "$tmp/t2_reflect.ll"
        ir_ok=1
        for forbidden in "secret_token_xyz" "serde::skip" "serde::rename" "serde::tag" "cli::flag" "serde::container"; do
            if grep -Fq "$forbidden" "$tmp/t2_reflect.ll"; then
                bad "llvm_ir_zero_overhead" "found forbidden runtime string '$forbidden' in LLVM IR"
                ir_ok=0
            fi
        done
        if [ "$ir_ok" -eq 1 ]; then
            if grep -Fq "user_id" "$tmp/t2_reflect.ll" && grep -Fq "user_v1" "$tmp/t2_reflect.ll"; then
                ok "llvm_ir_zero_overhead_and_folded_constants"
            else
                bad "llvm_ir_zero_overhead_and_folded_constants" "expected folded constants user_id/user_v1 in LLVM IR"
            fi
        fi
    else
        ok "llvm_ir_emitted_no_llvm_dis"
    fi
else
    bad "llvm_ir_emit" "glorious2 ir failed: $(cat "$tmp/t2_ir.log")"
fi

# ------------------------------------------------------------------ 6. glorious-fmt idempotency on namespaced attrs
fmt_bin="$tmp/glorious-fmt"
if GLORIOUS="$g2" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" GLORIOUS_RT="$GLORIOUS_RT" \
    timeout 120s sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/fmt" fmt "$fmt_bin" > "$tmp/fmt_build.log" 2>&1; then
    cat > "$tmp/fmt_in.glorious" <<'EOF'
#![mytool::strict=true]
#![lint::allow(GLINT001,GLINT003)]

#[doc::hidden]
#[verify::ensures(res => (res >= a) && (res >= b))]
pub fn max_val(a: i64, b: i64) -> i64 { if(a >= b) { a } else { b } }

#[serde::container(deny_unknown = true)]
pub struct User {
    #[serde::rename="user_id"]
    #[cli::flag(short="u")]
    pub id: i64,
    #[serde::skip]
    secret: String,
    pub name: String
}

pub enum Msg {
    #[doc::hidden]
    #[serde::tag="ping"]
    Ping,
    #[serde::tag="data"]
    Data(#[serde::rename="val"] i64)
}
EOF
    if timeout 30s "$fmt_bin" - < "$tmp/fmt_in.glorious" > "$tmp/fmt_pass1.glorious" 2>"$tmp/fmt_p1.err" \
        && timeout 30s "$fmt_bin" - < "$tmp/fmt_pass1.glorious" > "$tmp/fmt_pass2.glorious" 2>"$tmp/fmt_p2.err"; then
        if cmp -s "$tmp/fmt_pass1.glorious" "$tmp/fmt_pass2.glorious" \
            && timeout 30s "$fmt_bin" --check "$tmp/fmt_pass1.glorious" > /dev/null 2>&1; then
            if grep -Fq '#[serde::rename = "user_id"]' "$tmp/fmt_pass1.glorious" \
                && grep -Fq '#[verify::ensures(res => (res >= a) && (res >= b))]' "$tmp/fmt_pass1.glorious" \
                && grep -Fq '#![mytool::strict = true]' "$tmp/fmt_pass1.glorious"; then
                ok "glorious_fmt_idempotent_namespaced_attrs"
            else
                bad "glorious_fmt_idempotent_namespaced_attrs" "unexpected formatted output:\n$(cat "$tmp/fmt_pass1.glorious")"
            fi
        else
            bad "glorious_fmt_idempotent_namespaced_attrs" "not idempotent: $(diff -u "$tmp/fmt_pass1.glorious" "$tmp/fmt_pass2.glorious" || true)"
        fi
    else
        bad "glorious_fmt_run" "glorious-fmt failed: $(cat "$tmp/fmt_p1.err" "$tmp/fmt_p2.err")"
    fi
else
    bad "glorious_fmt_build" "failed to build glorious-fmt: $(cat "$tmp/fmt_build.log")"
fi

echo "=== Summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
