#!/bin/sh
# End-to-end verification suite for `glorious-bindgen` (Zero-Boilerplate C Header Importer):
#   1. Build pure-Glorious `glorious-bindgen` with `glorious2-base`
#   2. Test 1: Comprehensive custom C library round-trip (compile, link, execute & verify all ABI features)
#   3. Test 2: Real Linux system header round-trips (`/usr/include/math.h`, `/usr/include/zlib.h`, `/usr/include/time.h`)
#   4. Test 3: CLI robustness (`--allowlist`, `--blocklist`, `-I`/`-D`/`--include-header`, determinism, error diagnostics)
set -eu

ulimit -c 0 2>/dev/null || true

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
if [ ! -x "$g2" ]; then
    echo "FAIL: glorious2 compiler not found at $g2" >&2
    exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-bindgen-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export XDG_CACHE_HOME="$tmp/cache"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export GLORIOUS_LIBRARY="$root/library"
mkdir -p "$tmp/cache"

# Locate or build libglorious_rt.a into $tmp without touching runtime/
if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    rt="$GLORIOUS_RT"
elif [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    rt="$root/compiler/runtime/libglorious_rt.a"
else
    rt="$tmp/libglorious_rt.a"
    nice -n 19 ionice -c 3 env GLORIOUS2="$g2" GLORIOUS_LIBRARY="$root/library" sh "$root/compiler/runtime/build.sh" "$rt" > "$tmp/rt.build.log" 2>&1 || {
        echo "FAIL: could not build runtime archive:" >&2
        cat "$tmp/rt.build.log" >&2
        exit 1
    }
fi
export GLORIOUS_RT="$rt"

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

echo "=== glorious-bindgen end-to-end test suite ==="

# ------------------------------------------------------------------ 0. Build glorious-bindgen
bindgen="$tmp/glorious-bindgen"
if nice -n 19 ionice -c 3 "$g2" native "$root/packages/tools/bindgen/main.glorious" -o "$bindgen" > "$tmp/bindgen.build.log" 2>&1; then
    ok "build_glorious_bindgen"
else
    bad "build_glorious_bindgen" "compile failed: $(cat "$tmp/bindgen.build.log")"
    exit 1
fi

if "$bindgen" --help > "$tmp/help.txt" 2>&1 && grep -Fq "glorious-bindgen" "$tmp/help.txt"; then
    ok "cli_help"
else
    bad "cli_help" "unexpected --help output"
fi

# ------------------------------------------------------------------ 1. Full Custom C Library Round-Trip
t1="$tmp/t1"
mkdir -p "$t1"

cat > "$t1/custom_lib.h" <<'EOF'
#ifndef CUSTOM_LIB_H
#define CUSTOM_LIB_H

#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

#define API_VERSION 42
#define NEG_OFFSET (-17)
#define FLAG_MASK 0xFF00U
#define SCALE_PI 3.14159
#define MAGIC_CHAR 'Z'
#define LIB_BANNER "glorious-ffi-ok"
#define IGNORED_FN_MACRO(a, b) ((a) + (b))

typedef struct Counter Counter;

typedef struct Vec3 {
    float x;
    float y;
    float z;
} Vec3;

typedef struct MixedRecord {
    uint8_t tag;
    int64_t id;
    float scale;
    double value;
    int32_t arr[4];
    Vec3 pos;
    struct MixedRecord *next;
} MixedRecord;

typedef struct KeywordFields {
    int32_t type;
    int32_t match;
    int32_t in;
    int32_t effect;
} KeywordFields;

typedef union PayloadUnion {
    int32_t as_i32;
    double as_f64;
    uint8_t raw[12];
} PayloadUnion;

typedef struct PackedBits {
    unsigned int low : 3;
    unsigned int high : 5;
    int32_t value;
} PackedBits;

typedef enum StatusCode {
    STATUS_FATAL = -5,
    STATUS_ERR = -1,
    STATUS_OK = 0,
    STATUS_HEX = 0x20,
    STATUS_AFTER_HEX
} StatusCode;

typedef uint32_t FlagBits;
typedef FlagBits FlagBitsAlias;
typedef int32_t (*transform_cb_t)(int32_t);

void vec3_add(const Vec3 *a, const Vec3 *b, Vec3 *out);
int64_t mixed_checksum(const MixedRecord *m);
Counter *counter_create(int64_t initial);
void counter_add(Counter *c, int64_t delta);
int64_t counter_get(const Counter *c);
void counter_destroy(Counter *c);
int32_t apply_cb(int32_t x, transform_cb_t cb);
transform_cb_t get_glorious_cb_addr(void);
int32_t kw_combine(int32_t type, int32_t match, int32_t in, int32_t effect);
int32_t kw_struct_sum(const KeywordFields *k);
int32_t check_flags_and_bool(FlagBitsAlias f, bool active);
int32_t read_ptr_ptr(const int32_t *const *pp);
size_t void_ptr_sum_bytes(const void *buf, size_t len);
int32_t get_magic_number(void);
int variadic_ignored(const char *fmt, ...);

#endif
EOF

cat > "$t1/custom_lib.c" <<'EOF'
#include "custom_lib.h"
#include <stdlib.h>

struct Counter {
    int64_t val;
};

void vec3_add(const Vec3 *a, const Vec3 *b, Vec3 *out) {
    out->x = a->x + b->x;
    out->y = a->y + b->y;
    out->z = a->z + b->z;
}

int64_t mixed_checksum(const MixedRecord *m) {
    int64_t s = (int64_t)m->tag + m->id + (int64_t)(m->scale * 10.0f) + (int64_t)(m->value * 10.0);
    s += (int64_t)m->arr[0] + (int64_t)m->arr[1] + (int64_t)m->arr[2] + (int64_t)m->arr[3];
    s += (int64_t)m->pos.x + (int64_t)m->pos.y + (int64_t)m->pos.z;
    if (m->next != NULL) {
        s += m->next->id;
    }
    return s;
}

Counter *counter_create(int64_t initial) {
    Counter *c = (Counter *)malloc(sizeof(Counter));
    c->val = initial;
    return c;
}

void counter_add(Counter *c, int64_t delta) {
    c->val += delta;
}

int64_t counter_get(const Counter *c) {
    return c->val;
}

void counter_destroy(Counter *c) {
    free(c);
}

int32_t apply_cb(int32_t x, transform_cb_t cb) {
    return cb(x) + 7;
}

extern int32_t glorious_quadruple(int32_t x);
transform_cb_t get_glorious_cb_addr(void) {
    return glorious_quadruple;
}

int32_t kw_combine(int32_t type, int32_t match, int32_t in, int32_t effect) {
    return type * 1000 + match * 100 + in * 10 + effect;
}

int32_t kw_struct_sum(const KeywordFields *k) {
    return k->type + k->match + k->in + k->effect;
}

int32_t check_flags_and_bool(FlagBitsAlias f, bool active) {
    return active ? (int32_t)(f & 0xFFFFU) : -1;
}

int32_t read_ptr_ptr(const int32_t *const *pp) {
    return **pp;
}

size_t void_ptr_sum_bytes(const void *buf, size_t len) {
    const uint8_t *p = (const uint8_t *)buf;
    size_t sum = 0;
    for (size_t i = 0; i < len; i++) sum += p[i];
    return sum;
}

int32_t get_magic_number(void) {
    return 1337;
}
EOF

nice -n 19 ionice -c 3 clang -std=c11 -O2 -c "$t1/custom_lib.c" -o "$t1/custom_lib.o"
ar rcs "$t1/libcustom_test.a" "$t1/custom_lib.o"

if "$bindgen" "$t1/custom_lib.h" --verify-layout --link custom_test --module-doc "Test 1 custom C bindings" -o "$t1/bindings.glorious" > "$t1/bg.log" 2>&1; then
    ok "t1_generate_bindings"
else
    bad "t1_generate_bindings" "$(cat "$t1/bg.log")"
fi

# Verify variadic annotation and comptime_assert emission exist in generated bindings
if grep -Fq "comptime_assert" "$t1/bindings.glorious" && grep -Fq "Skipped variadic C function: variadic_ignored" "$t1/bindings.glorious"; then
    ok "t1_verify_layout_and_variadic_annotation"
else
    bad "t1_verify_layout_and_variadic_annotation" "missing comptime_assert or variadic skip comment"
fi

cat > "$t1/main.glorious" <<'EOF'
mod bindings;
use bindings::*;
use std::intrinsics::*;
use std::host::{Console, println};

pub extern "C" fn glorious_quadruple(x: i32) -> i32 { x * 4i32 }

fn main() / {Console} {
    let layout_ok = verify_layouts();
    unsafe {
        // 1. Struct mutation: vec3_add
        let a: *mut Vec3 = alloc_of(1usize);
        let b: *mut Vec3 = alloc_of(1usize);
        let out: *mut Vec3 = alloc_of(1usize);
        ptr_store(a, Vec3 { x: 1.0f32, y: 2.0f32, z: 3.0f32 });
        ptr_store(b, Vec3 { x: 4.0f32, y: 5.0f32, z: 6.0f32 });
        vec3_add(ptr_const(a), ptr_const(b), out);
        let v: Vec3 = ptr_load(ptr_const(out));
        free_of(a); free_of(b); free_of(out);

        // 2. Mixed nested struct + self-referential pointer
        let m2: *mut MixedRecord = alloc_of(1usize);
        ptr_store(m2, MixedRecord {
            tag: 0u8, id: 500i64, scale: 0.0f32, value: 0.0,
            arr: [0i32, 0i32, 0i32, 0i32],
            pos: Vec3 { x: 0.0f32, y: 0.0f32, z: 0.0f32 },
            next: ptr_mut_at(0usize)
        });
        let m1: *mut MixedRecord = alloc_of(1usize);
        ptr_store(m1, MixedRecord {
            tag: 3u8, id: 100i64, scale: 1.5f32, value: 2.5,
            arr: [10i32, 20i32, 30i32, 40i32],
            pos: v,
            next: m2
        });
        // 3 + 100 + 15 + 25 + (10+20+30+40) + (5+7+9) + 500 = 764
        let csum = mixed_checksum(ptr_const(m1));
        free_of(m1); free_of(m2);

        // 3. Opaque handle lifecycle
        let c = counter_create(10i64);
        counter_add(c, 32i64);
        counter_add(c, -2i64);
        let cval = counter_get(ptr_const(c));
        counter_destroy(c);

        // 4. Function pointer callback into Glorious `extern "C" fn`
        let cb_addr = get_glorious_cb_addr();
        let cb_out = apply_cb(10i32, cb_addr);

        // 5. Escaped keyword parameters & struct fields
        let kw_p = kw_combine(1i32, 2i32, 3i32, 4i32);
        let ks: *mut KeywordFields = alloc_of(1usize);
        ptr_store(ks, KeywordFields { type_: 10i32, match_: 20i32, in_: 30i32, effect_: 40i32 });
        let kw_s = kw_struct_sum(ptr_const(ks));
        free_of(ks);

        // 6. Typedef chain, bool, multi-level ptr, void ptr, void fn
        let fl_on = check_flags_and_bool(FLAG_MASK, 1u8);
        let fl_off = check_flags_and_bool(FLAG_MASK, 0u8);

        let inner_val: *mut i32 = alloc_of(1usize);
        ptr_store(inner_val, 777i32);
        let outer_ptr: *mut *const i32 = alloc_of(1usize);
        ptr_store(outer_ptr, ptr_const(inner_val));
        let pp_res = read_ptr_ptr(ptr_const(outer_ptr));
        free_of(outer_ptr); free_of(inner_val);

        let raw_buf = [1u8, 2u8, 3u8, 4u8, 5u8];
        let vsum = void_ptr_sum_bytes(ptr_const(fixed_ptr(&raw_buf)), 5usize);
        let magic = get_magic_number();

        let mut line = String::new();
        push_parts(&mut line, (if(layout_ok) { "L1" } else { "L0" }, "|", v.x as i64, ",", v.y as i64, ",", v.z as i64));
        push_parts(&mut line, ("|", csum, "|", cval, "|", cb_out as i64, "|", kw_p as i64, ",", kw_s as i64));
        push_parts(&mut line, ("|", fl_on as i64, ",", fl_off as i64, "|", pp_res as i64, "|", vsum, "|", magic as i64));
        push_parts(&mut line, ("|", API_VERSION as i64, ",", NEG_OFFSET as i64, ",", FLAG_MASK as i64, ",", (SCALE_PI * 100.0) as i64, ",", MAGIC_CHAR as i64, ",", LIB_BANNER));
        push_parts(&mut line, ("|", STATUS_FATAL as i64, ",", STATUS_ERR as i64, ",", STATUS_OK as i64, ",", STATUS_HEX as i64, ",", STATUS_AFTER_HEX as i64));
        push_parts(&mut line, ("|", size_of<PayloadUnion>(), ",", align_of<PayloadUnion>(), ",", size_of<PackedBits>(), ",", align_of<PackedBits>()));
        println(line.as_str())
    }
}
EOF

if nice -n 19 ionice -c 3 env LIBRARY_PATH="$t1" "$g2" native "$t1/main.glorious" -o "$t1/t1_bin" > "$t1/compile.log" 2>&1; then
    got=$("$t1/t1_bin" 2>&1) || got="RUNTIME_ERROR"
    want="L1|5,7,9|764|40|47|1234,100|65280,-1|777|15|1337|42,-17,65280,314,90,glorious-ffi-ok|-5,-1,0,32,33|16,8,8,4"
    if [ "$got" = "$want" ]; then
        ok "t1_custom_c_library_roundtrip"
    else
        bad "t1_custom_c_library_roundtrip" "expected [$want], got [$got]"
    fi
else
    bad "t1_custom_c_library_roundtrip" "compile failed: $(cat "$t1/compile.log")"
fi

# ------------------------------------------------------------------ 2a. System Header Round-Trip: /usr/include/math.h
t2m="$tmp/t2_math"
mkdir -p "$t2m"

if "$bindgen" /usr/include/math.h \
    --allowlist sin --allowlist cos --allowlist hypot --allowlist fma \
    --blocklist sinf --blocklist sinl --blocklist sinh \
    --blocklist cosf --blocklist cosl --blocklist cosh \
    --blocklist hypotf --blocklist hypotl \
    --blocklist fmaf --blocklist fmal --blocklist fmax \
    --link m -o "$t2m/math_ffi.glorious" > "$t2m/bg.log" 2>&1; then
    ok "t2a_generate_math_h"
else
    bad "t2a_generate_math_h" "$(cat "$t2m/bg.log")"
fi

cat > "$t2m/main.glorious" <<'EOF'
mod math_ffi;
use math_ffi::*;
use std::host::{Console, println};

fn main() / {Console} {
    unsafe {
        let h = hypot(3.0, 4.0);
        let f = fma(2.5, 4.0, 7.0);
        let s0 = sin(0.0);
        let c0 = cos(0.0);
        println(("" + (h * 10.0) as i64 + "|" + (f * 10.0) as i64 + "|" + (s0 * 10.0) as i64 + "|" + (c0 * 10.0) as i64).as_str())
    }
}
EOF

if nice -n 19 ionice -c 3 "$g2" native "$t2m/main.glorious" -o "$t2m/math_bin" > "$t2m/compile.log" 2>&1; then
    got=$("$t2m/math_bin" 2>&1) || got="RUNTIME_ERROR"
    want="50|170|0|10"
    if [ "$got" = "$want" ]; then
        ok "t2a_math_h_roundtrip"
    else
        bad "t2a_math_h_roundtrip" "expected [$want], got [$got]"
    fi
else
    bad "t2a_math_h_roundtrip" "compile failed: $(cat "$t2m/compile.log")"
fi

# ------------------------------------------------------------------ 2b. System Header Round-Trip: /usr/include/zlib.h
t2z="$tmp/t2_zlib"
mkdir -p "$t2z"

if [ -f /usr/include/zlib.h ]; then
    if "$bindgen" /usr/include/zlib.h \
        --allowlist zlibVersion --allowlist crc32 --allowlist compress --allowlist uncompress \
        --allowlist Z_OK --allowlist ZLIB_VERSION \
        --blocklist crc32_ --blocklist compress2 --blocklist compressBound --blocklist compress_z \
        --blocklist uncompress2 --blocklist uncompress_z \
        --link z -o "$t2z/zlib_ffi.glorious" > "$t2z/bg.log" 2>&1; then
        ok "t2b_generate_zlib_h"
    else
        bad "t2b_generate_zlib_h" "$(cat "$t2z/bg.log")"
    fi

    cat > "$t2z/main.glorious" <<'EOF'
mod zlib_ffi;
use zlib_ffi::*;
use std::intrinsics::*;
use std::host::{Console, println};
use std::c::{text_at};

fn main() / {Console} {
    unsafe {
        let ver = text_at(ptr_address(zlibVersion())).unwrap();
        let ver_match = ver.as_str() == ZLIB_VERSION;
        // Standard IEEE 802.3 CRC-32 of "123456789" == 0xCBF43926 (3421780262)
        let msg = "123456789";
        let c = crc32(0u64, ptr_at(msg.address()), msg.len() as u32);
        // Compress & uncompress round-trip
        let src = "glorious-bindgen zero-boilerplate C FFI round-trip payload!";
        let dst_cap: *mut u64 = alloc_of(1usize);
        ptr_store(dst_cap, 256u64);
        let cbuf: *mut u8 = alloc_of(256usize);
        let rc1 = compress(cbuf, dst_cap, ptr_at(src.address()), src.len() as u64);
        let clen = ptr_load(ptr_const(dst_cap));

        let out_cap: *mut u64 = alloc_of(1usize);
        ptr_store(out_cap, 256u64);
        let obuf: *mut u8 = alloc_of(256usize);
        let rc2 = uncompress(obuf, out_cap, ptr_const(cbuf), clen);
        let olen = ptr_load(ptr_const(out_cap));
        let mut ok_bytes = olen == (src.len() as u64);
        let sb = src.as_bytes();
        let mut i = 0usize;
        while({ ok_bytes and { i < sb.len() } }) {
            let b = ptr_read<u8>(ptr_mut_address(obuf) + i, -8);
            if(b != sb[i]) { ok_bytes = false };
            i = i + 1
        };
        free_of(dst_cap); free_of(cbuf); free_of(out_cap); free_of(obuf);
        println(("" + (if(ver_match) { "V1" } else { "V0" }) + "|" + c as i64 + "|" + (if(rc1 == Z_OK and { rc2 == Z_OK } and { ok_bytes }) { "ZOK" } else { "ZBAD" })).as_str())
    }
}
EOF

    if nice -n 19 ionice -c 3 "$g2" native "$t2z/main.glorious" -o "$t2z/zlib_bin" > "$t2z/compile.log" 2>&1; then
        got=$("$t2z/zlib_bin" 2>&1) || got="RUNTIME_ERROR"
        want="V1|3421780262|ZOK"
        if [ "$got" = "$want" ]; then
            ok "t2b_zlib_h_roundtrip"
        else
            bad "t2b_zlib_h_roundtrip" "expected [$want], got [$got]"
        fi
    else
        bad "t2b_zlib_h_roundtrip" "compile failed: $(cat "$t2z/compile.log")"
    fi
fi

# ------------------------------------------------------------------ 2c. System Header Round-Trip: /usr/include/time.h
t2t="$tmp/t2_time"
mkdir -p "$t2t"

if "$bindgen" /usr/include/time.h -D_POSIX_C_SOURCE=200809L \
    --allowlist nanosleep --allowlist time --blocklist timer --blocklist timespec_get \
    --verify-layout -o "$t2t/time_ffi.glorious" > "$t2t/bg.log" 2>&1; then
    ok "t2c_generate_time_h"
else
    bad "t2c_generate_time_h" "$(cat "$t2t/bg.log")"
fi

cat > "$t2t/main.glorious" <<'EOF'
mod time_ffi;
use time_ffi::*;
use std::intrinsics::*;
use std::host::{Console, println};

fn main() / {Console} {
    let lay = verify_layouts();
    unsafe {
        let now = time(ptr_mut_at(0usize));
        let req: *mut timespec = alloc_of(1usize);
        ptr_store(req, timespec::new(0i64, 1000000i64));
        let rc = nanosleep(ptr_const(req), ptr_mut_at(0usize));
        free_of(req);
        println(("" + (if(lay) { "T1" } else { "T0" }) + "|" + (if(now > 1700000000i64) { "EPOCH_OK" } else { "EPOCH_BAD" }) + "|" + rc as i64).as_str())
    }
}
EOF

if nice -n 19 ionice -c 3 "$g2" native "$t2t/main.glorious" -o "$t2t/time_bin" > "$t2t/compile.log" 2>&1; then
    got=$("$t2t/time_bin" 2>&1) || got="RUNTIME_ERROR"
    want="T1|EPOCH_OK|0"
    if [ "$got" = "$want" ]; then
        ok "t2c_time_h_roundtrip"
    else
        bad "t2c_time_h_roundtrip" "expected [$want], got [$got]"
    fi
else
    bad "t2c_time_h_roundtrip" "compile failed: $(cat "$t2t/compile.log")"
fi

# ------------------------------------------------------------------ 3. CLI Robustness: Filtering, -I/-D/--include-header, Determinism, Error Diagnostics
t3="$tmp/t3"
mkdir -p "$t3/inc"

cat > "$t3/inc/extra_types.h" <<'EOF'
#define EXTRA_TAG 99
typedef struct ExtraPoint { int x; int y; } ExtraPoint;
EOF

cat > "$t3/filter.h" <<'EOF'
#include "extra_types.h"
#ifdef ENABLE_BONUS
#define BONUS_CONST 777
#endif
int keep_alpha(int x);
int keep_beta(int x);
int drop_gamma(int x);
int keep_blocked_secret(int x);
EOF

# 3a. --allowlist, --blocklist, -I, -D, --include-header
if "$bindgen" "$t3/filter.h" -I "$t3/inc" -D ENABLE_BONUS=1 \
    --include-header extra_types.h \
    --allowlist keep_ --allowlist BONUS_ --allowlist EXTRA_ --allowlist ExtraPoint \
    --blocklist keep_blocked \
    -o "$t3/out1.glorious" > "$t3/bg1.log" 2>&1; then
    if grep -Fq "fn keep_alpha(" "$t3/out1.glorious" \
        && grep -Fq "fn keep_beta(" "$t3/out1.glorious" \
        && grep -Fq "BONUS_CONST: i32 = 777i32;" "$t3/out1.glorious" \
        && grep -Fq "EXTRA_TAG: i32 = 99i32;" "$t3/out1.glorious" \
        && grep -Fq "pub struct ExtraPoint" "$t3/out1.glorious" \
        && ! grep -Fq "drop_gamma" "$t3/out1.glorious" \
        && ! grep -Fq "keep_blocked_secret" "$t3/out1.glorious"; then
        ok "t3a_allowlist_blocklist_inc_define"
    else
        bad "t3a_allowlist_blocklist_inc_define" "filtering mismatch: $(cat "$t3/out1.glorious")"
    fi
else
    bad "t3a_allowlist_blocklist_inc_define" "$(cat "$t3/bg1.log")"
fi

# 3b. Deterministic idempotent output (two independent runs produce byte-identical .glorious)
"$bindgen" "$t1/custom_lib.h" --verify-layout --link custom_test -o "$t3/det1.glorious"
"$bindgen" "$t1/custom_lib.h" --verify-layout --link custom_test -o "$t3/det2.glorious"
if cmp -s "$t3/det1.glorious" "$t3/det2.glorious"; then
    ok "t3b_deterministic_idempotent_output"
else
    bad "t3b_deterministic_idempotent_output" "two runs differed"
fi

# 3c. Missing header -> clean non-zero error diagnostic
if "$bindgen" "$t3/does_not_exist.h" > "$t3/miss.out" 2> "$t3/miss.err"; then
    bad "t3c_missing_header_error" "expected non-zero exit for missing header"
else
    if grep -Fq "cannot read header" "$t3/miss.err"; then
        ok "t3c_missing_header_error"
    else
        bad "t3c_missing_header_error" "unexpected stderr: $(cat "$t3/miss.err")"
    fi
fi

# 3d. Syntax error in C header -> clean non-zero error diagnostic
cat > "$t3/broken.h" <<'EOF'
int broken_fn(int x, ;;;
EOF
if "$bindgen" "$t3/broken.h" > "$t3/syn.out" 2> "$t3/syn.err"; then
    bad "t3d_syntax_error_diagnostic" "expected non-zero exit for broken C header"
else
    if grep -Fq "clang failed" "$t3/syn.err"; then
        ok "t3d_syntax_error_diagnostic"
    else
        bad "t3d_syntax_error_diagnostic" "unexpected stderr: $(cat "$t3/syn.err")"
    fi
fi

# 3e. Unknown CLI flag -> clean non-zero error diagnostic
if "$bindgen" --bogus-flag "$t3/filter.h" > "$t3/arg.out" 2> "$t3/arg.err"; then
    bad "t3e_unknown_flag_error" "expected non-zero exit for unknown option"
else
    if grep -Fq "unknown option" "$t3/arg.err"; then
        ok "t3e_unknown_flag_error"
    else
        bad "t3e_unknown_flag_error" "unexpected stderr: $(cat "$t3/arg.err")"
    fi
fi

# ------------------------------------------------------------------ 4. Real-World C99/C11 + --pkg-config + --link-lib End-to-End
t4="$tmp/t4"
mkdir -p "$t4/include" "$t4/lib" "$t4/pkgconfig"

cat > "$t4/include/mathkit.h" <<'EOF'
#ifndef MATHKIT_H
#define MATHKIT_H

#include <stdint.h>
#include <stddef.h>

#define MK_BASE 100
#define MK_DERIVED (MK_BASE + 7)
#define MK_SHIFT_FLAG (1U << 4)
#define MK_MASK (0x0F | 0x30)
#define MK_PREFIX "mathkit"
#define MK_SUFFIX "v2"
#define MK_FULL_TAG MK_PREFIX "_" MK_SUFFIX

#ifdef MATHKIT_ENABLED
#define MK_PC_DEFINED 1
#endif

typedef enum OpMode {
    OP_NONE = 0,
    OP_ADD = 1,
    OP_SCALE = 1 << 2,
    OP_COMBINED = OP_ADD | OP_SCALE
} OpMode;

typedef enum {
    SEV_INFO = 10,
    SEV_WARN = 20,
    SEV_ERR = -3
} Severity;

typedef union NumberUnion {
    int32_t as_i32;
    double as_f64;
    uint8_t bytes[8];
} NumberUnion;

typedef struct MatrixBlock {
    struct InnerBounds {
        int32_t rows;
        int32_t cols;
    } bounds;
    struct {
        uint16_t id;
        uint16_t flags;
    } meta;
    int32_t grid[2][3];
} MatrixBlock;

typedef int32_t (*ctx_cb_t)(int32_t, void *);
typedef int32_t (raw_ctx_fn)(int32_t, void *);

int32_t mk_apply_mode(OpMode mode, int32_t a, int32_t b);
int32_t mk_severity_code(Severity s);
int32_t mk_union_read_i32(const NumberUnion *restrict u);
double mk_union_read_f64(const NumberUnion *restrict u);
int32_t mk_matrix_sum(const MatrixBlock *restrict m);
int32_t mk_invoke_cb(int32_t val, void *user, ctx_cb_t cb);
int32_t mk_invoke_raw_fn(int32_t val, void *user, raw_ctx_fn *cb);
int32_t mk_read_volatile(const volatile int32_t *restrict p);
ctx_cb_t mk_get_glorious_ctx_cb(void);
void mk_store_cb_ptr(ctx_cb_t *out_cb);

#endif
EOF

cat > "$t4/mathkit.c" <<'EOF'
#include "mathkit.h"

int32_t mk_apply_mode(OpMode mode, int32_t a, int32_t b) {
    if (mode == OP_ADD) return a + b;
    if (mode == OP_SCALE) return a * b;
    if (mode == OP_COMBINED) return (a + b) * 10;
    return 0;
}

int32_t mk_severity_code(Severity s) {
    return (int32_t)s * 2;
}

int32_t mk_union_read_i32(const NumberUnion *restrict u) {
    return u->as_i32;
}

double mk_union_read_f64(const NumberUnion *restrict u) {
    return u->as_f64;
}

int32_t mk_matrix_sum(const MatrixBlock *restrict m) {
    int32_t total = m->bounds.rows * 100 + m->bounds.cols * 10 + (int32_t)m->meta.id + (int32_t)m->meta.flags;
    for (int r = 0; r < 2; r++) {
        for (int c = 0; c < 3; c++) {
            total += m->grid[r][c];
        }
    }
    return total;
}

int32_t mk_invoke_cb(int32_t val, void *user, ctx_cb_t cb) {
    return cb(val, user);
}

int32_t mk_invoke_raw_fn(int32_t val, void *user, raw_ctx_fn *cb) {
    return cb(val + 1, user);
}

int32_t mk_read_volatile(const volatile int32_t *restrict p) {
    return *p + 3;
}

extern int32_t glorious_ctx_transform(int32_t v, void *user);

ctx_cb_t mk_get_glorious_ctx_cb(void) {
    return glorious_ctx_transform;
}

void mk_store_cb_ptr(ctx_cb_t *out_cb) {
    *out_cb = glorious_ctx_transform;
}
EOF

nice -n 19 ionice -c 3 clang -std=c99 -O2 -I"$t4/include" -DMATHKIT_ENABLED=1 -c "$t4/mathkit.c" -o "$t4/mathkit.o"
ar rcs "$t4/lib/libmathkit.a" "$t4/mathkit.o"

cat > "$t4/pkgconfig/mathkit.pc" <<EOF
prefix=$t4
includedir=\${prefix}/include
libdir=\${prefix}/lib

Name: mathkit
Description: Test C99/C11 library for glorious-bindgen --pkg-config
Version: 2.0.0
Cflags: -I\${includedir} -DMATHKIT_ENABLED=1
Libs: -L\${libdir} -lmathkit
EOF

# 4a. Generate bindings using ONLY relative header name + --pkg-config mathkit!
if PKG_CONFIG_PATH="$t4/pkgconfig" "$bindgen" mathkit.h --pkg-config mathkit --c-std c99 --verify-layout -o "$t4/mathkit_ffi.glorious" > "$t4/bg.log" 2>&1; then
    ok "t4a_pkg_config_generate"
else
    bad "t4a_pkg_config_generate" "$(cat "$t4/bg.log")"
fi

# 4b. Verify linkage metadata, enums, unions, nested/inline structs, 2D arrays, fn-ptrs, and #define exprs
if grep -Fq "// pkg-config: mathkit" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "// link-search: -L$t4/lib" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "// link: -lmathkit" "$t4/mathkit_ffi.glorious" \
    && grep -Fq '#[link(name = "mathkit")]' "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub const MK_DERIVED: i32 = 107i32;" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub const MK_SHIFT_FLAG: u32 = 16u32;" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub const MK_MASK: i32 = 63i32;" "$t4/mathkit_ffi.glorious" \
    && grep -Fq 'pub const MK_FULL_TAG: &'\''static str = "mathkit_v2";' "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub const MK_PC_DEFINED: i32 = 1i32;" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub type OpMode = i32;" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub const OP_COMBINED: OpMode = 5i32;" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub type Severity = i32;" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub fn as_i32_mut(self: &mut Self) -> *mut i32" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub struct InnerBounds" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub struct MatrixBlock_meta" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub grid: [[i32; 3]; 2]" "$t4/mathkit_ffi.glorious" \
    && grep -Fq "pub type ctx_cb_t = usize;" "$t4/mathkit_ffi.glorious"; then
    ok "t4b_verify_c99_c11_and_metadata"
else
    bad "t4b_verify_c99_c11_and_metadata" "missing expected C99/C11 bindings in:\n$(cat "$t4/mathkit_ffi.glorious")"
fi

# 4c. Real C99/C11 compile + link + execute round-trip using generated bindings
cat > "$t4/main.glorious" <<'EOF'
mod mathkit_ffi;
use mathkit_ffi::*;
use std::intrinsics::*;
use std::host::{Console, println};

pub extern "C" fn glorious_ctx_transform(v: i32, user: *mut u8) -> i32 {
    unsafe {
        let bias: *const i32 = ptr_at(ptr_mut_address(user));
        v * 3i32 + ptr_load(bias)
    }
}

fn main() / {Console} {
    let lay = verify_layouts();
    unsafe {
        // 1. Typed C enums
        let e1 = mk_apply_mode(OP_ADD, 10i32, 20i32);
        let e2 = mk_apply_mode(OP_COMBINED, 2i32, 3i32);
        let s1 = mk_severity_code(SEV_ERR);

        // 2. C union read/write via generated typed accessors
        let mut u = NumberUnion { _storage: [0u64] };
        ptr_store(u.as_i32_mut(), 9876i32);
        let u_ptr: *mut NumberUnion = alloc_of(1usize);
        ptr_store(u_ptr, u);
        let u_i32 = mk_union_read_i32(ptr_const(u_ptr));
        let mut u2 = NumberUnion { _storage: [0u64] };
        ptr_store(u2.as_f64_mut(), 12.5);
        ptr_store(u_ptr, u2);
        let u_f64 = mk_union_read_f64(ptr_const(u_ptr));
        free_of(u_ptr);

        // 3. Nested struct + inline anonymous struct + 2D fixed array
        let mb: *mut MatrixBlock = alloc_of(1usize);
        let mb_addr = ptr_mut_address(mb);
        ptr_store(ptr_mut_at(mb_addr), MatrixBlock {
            bounds: InnerBounds { rows: 2i32, cols: 3i32 },
            meta: MatrixBlock_meta { id: 5u16, flags: 7u16 },
            grid: [[1i32, 2i32, 3i32], [4i32, 5i32, 6i32]]
        });
        // 200 + 30 + 5 + 7 + (1+2+3+4+5+6) = 263
        let msum = mk_matrix_sum(ptr_at(mb_addr));
        let mb_free: *mut MatrixBlock = ptr_mut_at(mb_addr);
        free_of(mb_free);

        // 4. Typedef fn pointer + bare fn type pointer + const volatile restrict
        let bias_p: *mut i32 = alloc_of(1usize);
        ptr_store(bias_p, 11i32);
        let user_p: *mut u8 = ptr_mut_at(ptr_mut_address(bias_p));
        let cb1 = mk_get_glorious_ctx_cb();
        let r1 = mk_invoke_cb(5i32, user_p, cb1);       // 5*3 + 11 = 26
        let r2 = mk_invoke_raw_fn(5i32, user_p, cb1);   // 6*3 + 11 = 29
        let cb_slot: *mut ctx_cb_t = alloc_of(1usize);
        ptr_store(cb_slot, 0usize);
        mk_store_cb_ptr(cb_slot);
        let cb2 = ptr_load(ptr_const(cb_slot));
        let r3 = mk_invoke_cb(2i32, user_p, cb2);       // 2*3 + 11 = 17
        let vr = mk_read_volatile(ptr_const(bias_p));   // 11 + 3 = 14
        free_of(cb_slot);
        free_of(bias_p);

        let mut line = String::new();
        push_parts(&mut line, (if(lay) { "L1" } else { "L0" }, "|", e1 as i64, ",", e2 as i64, ",", s1 as i64));
        push_parts(&mut line, ("|", u_i32 as i64, ",", (u_f64 * 10.0) as i64, "|", msum as i64));
        push_parts(&mut line, ("|", r1 as i64, ",", r2 as i64, ",", r3 as i64, ",", vr as i64));
        push_parts(&mut line, ("|", MK_DERIVED as i64, ",", MK_SHIFT_FLAG as i64, ",", MK_MASK as i64, ",", MK_PC_DEFINED as i64, ",", MK_FULL_TAG));
        println(line.as_str())
    }
}
EOF

if nice -n 19 ionice -c 3 env LIBRARY_PATH="$t4/lib" "$g2" native "$t4/main.glorious" -o "$t4/t4_bin" > "$t4/compile.log" 2>&1; then
    got=$(timeout 30s "$t4/t4_bin" 2>&1) || got="RUNTIME_ERROR"
    want="L1|30,50,-6|9876,125|263|26,29,17,14|107,16,63,1,mathkit_v2"
    if [ "$got" = "$want" ]; then
        ok "t4c_c99_c11_pkg_config_roundtrip"
    else
        bad "t4c_c99_c11_pkg_config_roundtrip" "expected [$want], got [$got]"
    fi
else
    bad "t4c_c99_c11_pkg_config_roundtrip" "compile failed: $(cat "$t4/compile.log")"
fi

# 4d. --link-lib alias + clean error on missing --pkg-config package
if "$bindgen" "$t4/include/mathkit.h" --link-lib mathkit -o "$t4/linklib.glorious" > "$t4/ll.log" 2>&1 \
    && grep -Fq "// link: -lmathkit" "$t4/linklib.glorious" \
    && grep -Fq '#[link(name = "mathkit")]' "$t4/linklib.glorious"; then
    ok "t4d_link_lib_alias"
else
    bad "t4d_link_lib_alias" "missing --link-lib metadata"
fi

if PKG_CONFIG_PATH="$t4/pkgconfig" "$bindgen" "$t4/include/mathkit.h" --pkg-config does_not_exist_pc > "$t4/pc_err.out" 2> "$t4/pc_err.err"; then
    bad "t4e_missing_pkg_config_error" "expected non-zero exit for missing pkg-config package"
else
    if grep -Fq "pkg-config failed for \`does_not_exist_pc\`" "$t4/pc_err.err"; then
        ok "t4e_missing_pkg_config_error"
    else
        bad "t4e_missing_pkg_config_error" "unexpected stderr: $(cat "$t4/pc_err.err")"
    fi
fi

echo "=== glorious-bindgen suite summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
