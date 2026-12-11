#!/bin/sh
# End-to-end test suite for Glorious compile-time asset embedding
# (`embed_bytes`, `embed_str`, `static_bytes`, `static_str`):
#   1. `embed_str`: const, runtime, comptime, UTF-8 multi-byte, newlines, empty file
#   2. `embed_bytes`: NUL/high bytes, empty file, 32 KB binary blob fidelity & speed
#   3. StreamShare XOR obfuscation at comptime (static_bytes, fixed array, Vec<u8>)
#      + proof that plaintext sentinel is absent from compiled binary & Core IR
#   4. Relative path resolution from subdirectory modules + absolute paths + `@glorious-source-dir`
#   5. Backend parity: Native LLVM, Direct x86-64, C99 (Clang ASan/LSan), and WASM (Node WASI)
#   6. Compile-time diagnostics: missing file, invalid UTF-8, non-constant path, empty path
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS:-}" ]; then
    g2="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
else
    g2="$root/build/bootstrap/glorious2"
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-embed-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export XDG_CACHE_HOME="$tmp/cache"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export GLORIOUS_LIBRARY="$root/library"
export GLORIOUS_RT="$root/compiler/runtime/libglorious_rt.a"
mkdir -p "$tmp/cache" "$tmp/data" "$tmp/watermark" "$tmp/sub" "$tmp/staged"

CC=${CC:-clang}
NODE=${NODE:-$(command -v node 2>/dev/null || true)}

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

run_expect_c99_asan() {
    name=$1
    src=$2
    want=$3
    if [ "$has_asan" -ne 1 ]; then
        bad "${name}_c99" "clang ASan runtime failed to build"
        return
    fi
    csrc="$tmp/$name.c"
    cbin="$tmp/${name}_san"
    if ! timeout 60s "$g2" c "$src" -o "$csrc" --library "$GLORIOUS_LIBRARY" > "$tmp/$name.c.log" 2>&1; then
        bad "${name}_c99" "c99 codegen failed: $(cat "$tmp/$name.c.log")"
        return
    fi
    if ! "$CC" -O1 -std=c99 -w -g -fsanitize=address,undefined -fno-omit-frame-pointer \
        "$csrc" "$tmp/rt_san.o" "$tmp/switch.o" "$tmp/abi_shims_san.o" "$tmp/intrinsics_san.o" \
        -lpthread -ldl -lm -o "$cbin" > "$tmp/$name.cc.log" 2>&1; then
        bad "${name}_c99" "clang ASan build failed: $(cat "$tmp/$name.cc.log")"
        return
    fi
    got=$(ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 timeout 30s "$cbin" 2>&1) || {
        bad "${name}_c99" "ASan/LSan runtime failed: $got"
        return
    }
    if [ "$got" = "$want" ]; then
        ok "${name}_c99_asan_lsan"
    else
        bad "${name}_c99" "expected [$want], got [$got]"
    fi
}

if [ -n "$NODE" ]; then
cat > "$tmp/wasi_run.mjs" <<'EOF'
import fs from "node:fs";
import { WASI } from "node:wasi";
const wasmPath = process.argv[2];
const wasi = new WASI({ version: "preview1", args: [wasmPath], env: process.env, returnOnExit: true });
const mod = await WebAssembly.compile(fs.readFileSync(wasmPath));
const inst = await WebAssembly.instantiate(mod, wasi.getImportObject());
const code = wasi.start(inst);
if (code) process.exit(code);
EOF
fi

run_expect_wasm() {
    name=$1
    src=$2
    want=$3
    if [ -z "$NODE" ]; then
        return
    fi
    wout="$tmp/$name.wasm"
    if ! timeout 60s "$g2" wasm "$src" -o "$wout" --library "$GLORIOUS_LIBRARY" > "$tmp/$name.wasm.log" 2>&1; then
        bad "${name}_wasm" "wasm codegen failed: $(cat "$tmp/$name.wasm.log")"
        return
    fi
    got=$(timeout 30s "$NODE" --no-warnings "$tmp/wasi_run.mjs" "$wout" 2>&1) || {
        bad "${name}_wasm" "wasi runtime failed: $got"
        return
    }
    if [ "$got" = "$want" ]; then
        ok "${name}_wasm_parity"
    else
        bad "${name}_wasm" "expected [$want], got [$got]"
    fi
}

echo "=== Glorious comptime embed_bytes & embed_str suite ($g2) ==="

# ------------------------------------------------------------------ Fixture assets
printf 'Hello, café 世界 🚀!\nLine 2\n' > "$tmp/data/hello.txt"
: > "$tmp/data/empty.txt"
: > "$tmp/data/empty.bin"
printf '\x00\x01\x7f\x80\xfe\xff\x00\x42' > "$tmp/data/binary.bin"
printf '\xff\xfe\x80\xc0\xaf' > "$tmp/data/invalid_utf8.bin"
printf 'export const WATERMARK = "STREAMSHARE_SECRET_WATERMARK_SENTINEL_2026";\n' > "$tmp/watermark/watermark.ts"
printf 'sub-local-asset' > "$tmp/sub/local.txt"

# Generate deterministic 32 KB binary blob containing all byte values 0x00..0xFF
python3 -c '
import sys
data = bytes(((i * 73 + 19) & 0xFF) for i in range(32768))
open(sys.argv[1], "wb").write(data)
' "$tmp/data/blob32k.bin"

# ------------------------------------------------------------------ 1. embed_str (const, runtime, comptime, UTF-8, empty)
cat > "$tmp/t1_embed_str.glorious" <<'EOF'
use std::host::{Console, println};
use std::comptime::{embed_str, static_str};

const HELLO: &str = embed_str("data/hello.txt");
const EMPTY: &'static str = embed_str("data/empty.txt");
const HELLO_LEN: usize = comptime { embed_str("data/hello.txt").len() };
const FIRST_BYTE: u8 = comptime { embed_str("data/hello.txt").as_bytes()[0] };
const TAGGED: &'static str = comptime {
    let mut s = String::from("[");
    s.push_str(embed_str("data/hello.txt"));
    s.push(']');
    static_str(s)
};

fn main() / {Console} {
    let rt = embed_str("data/hello.txt");
    let same = rt == HELLO;
    let mut out = String::new();
    push_parts(&mut out, (HELLO.len(), "|", HELLO_LEN, "|", EMPTY.len(), "|", format(&EMPTY.is_empty()).as_str(), "|", FIRST_BYTE as usize, "|", format(&same).as_str(), "|", TAGGED.len(), "|", HELLO));
    println(out.as_str())
}
EOF

want_t1=$(printf '33|33|0|true|72|true|35|Hello, café 世界 🚀!\nLine 2\n')
run_expect_out "t1_embed_str" "$tmp/t1_embed_str.glorious" "$want_t1"

# ------------------------------------------------------------------ 2. embed_bytes (NUL/high bytes, empty, 32 KB blob)
cat > "$tmp/t2_embed_bytes.glorious" <<'EOF'
use std::host::{Console, println};

const BIN: &[u8] = embed_bytes("data/binary.bin");
const EMPTY: &'static [u8] = embed_bytes("data/empty.bin");
const BLOB32K: &[u8] = embed_bytes("data/blob32k.bin");
const CT_BIN_SUM: usize = comptime {
    let b = embed_bytes("data/binary.bin");
    let mut s = 0usize;
    for(0..b.len()) { i => s = s + (b[i] as usize) };
    s
};

fn main() / {Console} {
    let mut ok32k = BLOB32K.len() == 32768usize;
    let mut csum = 0u64;
    for(0..BLOB32K.len()) { i =>
        let expect = ((i * 73 + 19) % 256) as u8;
        if(BLOB32K[i] != expect) { ok32k = false };
        csum = csum + (BLOB32K[i] as u64)
    };
    let mut out = String::new();
    push_parts(&mut out, (
        BIN.len(), "|",
        BIN[0] as usize, ",", BIN[3] as usize, ",", BIN[5] as usize, ",", BIN[6] as usize, ",", BIN[7] as usize, "|",
        CT_BIN_SUM, "|",
        EMPTY.len(), ",", format(&EMPTY.is_empty()).as_str(), "|",
        BLOB32K.len(), ",", format(&ok32k).as_str(), ",", csum
    ));
    println(out.as_str())
}
EOF

# BIN = [0x00, 0x01, 0x7f, 0x80, 0xfe, 0xff, 0x00, 0x42] -> sum = 0+1+127+128+254+255+0+66 = 831
# BLOB32K sum: 32768 = 128 * 256, 73 is odd -> full bijection mod 256 -> 128 * (255*256/2) = 4177920
want_t2="8|0,128,255,0,66|831|0,true|32768,true,4177920"
run_expect_out "t2_embed_bytes_32k" "$tmp/t2_embed_bytes.glorious" "$want_t2"

# ------------------------------------------------------------------ 3. StreamShare comptime XOR obfuscation
cat > "$tmp/t3_streamshare_xor.glorious" <<'EOF'
use std::host::{Console, println};
use std::comptime::{static_bytes};

const XOR_KEY: u8 = 0x5Au8;
const RAW_WATERMARK: &[u8] = embed_bytes("watermark/watermark.ts");

fn xor_encode_vec(raw: &[u8], key: u8) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::with_capacity(raw.len());
    for(0..raw.len()) { i =>
        out.push(int_xor(raw[i], key))
    };
    out
}

fn xor_first_16(raw: &[u8], key: u8) -> [u8; 16] {
    let mut out = [0u8; 16];
    for(0..16) { i => out[i] = int_xor(raw[i], key) };
    out
}

// 1) Arbitrary-length zero-allocation static slice in .rodata (no hardcoded N!)
const OBF_STATIC: &'static [u8] = comptime {
    static_bytes(xor_encode_vec(RAW_WATERMARK, XOR_KEY))
};

// 2) Fixed-size comptime array
const OBF_FIXED: [u8; 16] = comptime {
    xor_first_16(RAW_WATERMARK, XOR_KEY)
};

fn decode_to_string(enc: &[u8], key: u8) -> String {
    let mut out: Vec<u8> = Vec::with_capacity(enc.len());
    for(0..enc.len()) { i => out.push(int_xor(enc[i], key)) };
    match(String::from_utf8(out)) {
        Ok(s) => s,
        Err(_) => String::from("<bad utf8>")
    }
}

fn main() / {Console} {
    // 3) Owned Vec<u8> computed at comptime & materialized from .rodata
    let obf_vec: Vec<u8> = comptime {
        xor_encode_vec(embed_bytes("watermark/watermark.ts"), XOR_KEY)
    };
    let s1 = decode_to_string(OBF_STATIC, XOR_KEY);
    let s2 = decode_to_string(obf_vec.as_slice(), XOR_KEY);
    let mut fixed_ok = true;
    for(0..16) { i =>
        if(int_xor(OBF_FIXED[i], XOR_KEY) != s1.as_bytes()[i]) { fixed_ok = false };
    };
    let same = s1.as_str() == s2.as_str();
    let mut out = String::new();
    push_parts(&mut out, (
        OBF_STATIC.len(), "|",
        format(&same).as_str(), "|",
        format(&fixed_ok).as_str(), "|",
        s1.as_str()
    ));
    println(out.as_str())
}
EOF

want_t3=$(printf '71|true|true|export const WATERMARK = "STREAMSHARE_SECRET_WATERMARK_SENTINEL_2026";\n')
run_expect_out "t3_streamshare_xor" "$tmp/t3_streamshare_xor.glorious" "$want_t3"

# Verify plaintext sentinel is NOT present in the compiled binary!
if [ ! -f "$tmp/t3_streamshare_xor" ]; then
    bad "t3_no_plaintext_in_binary" "binary was not built"
elif grep -Fqa "STREAMSHARE_SECRET_WATERMARK_SENTINEL_2026" "$tmp/t3_streamshare_xor"; then
    bad "t3_no_plaintext_in_binary" "plaintext sentinel leaked into compiled binary!"
else
    ok "t3_no_plaintext_in_binary"
fi

# Verify Core IR has zero runtime calls to xor_encode_vec / xor_first_16 / RAW_WATERMARK!
"$g2" core "$tmp/t3_streamshare_xor.glorious" --library "$GLORIOUS_LIBRARY" > "$tmp/t3.core"
if ! grep -Fq "xor_encode_vec" "$tmp/t3.core" && ! grep -Fq "xor_first_16" "$tmp/t3.core" && ! grep -Fq "RAW_WATERMARK" "$tmp/t3.core"; then
    ok "t3_core_zero_runtime_xor"
else
    bad "t3_core_zero_runtime_xor" "expected comptime XOR helpers and RAW_WATERMARK absent from Core IR"
fi

# ------------------------------------------------------------------ 4. Subdirectory relative paths + absolute path + @glorious-source-dir
cat > "$tmp/sub/sub.glorious" <<'EOF'
pub const LOCAL_TXT: &str = embed_str("local.txt");
pub const PARENT_BYTES: &[u8] = embed_bytes("../data/binary.bin");
pub fn local_len_ct() -> usize { comptime { embed_bytes("local.txt").len() } }
EOF

cat > "$tmp/t4_subdirs.glorious" <<EOF
pub mod sub;
use std::host::{Console, println};

const ABS_TXT: &str = embed_str("$tmp/sub/local.txt");

fn main() / {Console} {
    let mut out = String::new();
    push_parts(&mut out, (
        sub::LOCAL_TXT, "|",
        sub::local_len_ct(), "|",
        sub::PARENT_BYTES.len(), "|",
        sub::PARENT_BYTES[7] as usize, "|",
        format(&(ABS_TXT == sub::LOCAL_TXT)).as_str()
    ));
    println(out.as_str())
}
EOF

want_t4="sub-local-asset|15|8|66|true"
run_expect_out "t4_subdir_and_abs_paths" "$tmp/t4_subdirs.glorious" "$want_t4"

# Test @glorious-source-dir marker (how glorious-build resolves paths in target/src/...)
cat > "$tmp/staged/main.glorious" <<EOF
use std::host::{Console, println};
const S: &str = embed_str("local.txt");
fn main() / {Console} { println(S) }
// @glorious-source-dir: $tmp/sub
EOF
run_expect_out "t4_glorious_source_dir_marker" "$tmp/staged/main.glorious" "sub-local-asset"

# ------------------------------------------------------------------ 5. Backend parity (x86-64, C99 ASan/LSan, WASM)
for tc in t1_embed_str t2_embed_bytes t3_streamshare_xor t4_subdirs; do
    case "$tc" in
        t1_embed_str) want="$want_t1" ;;
        t2_embed_bytes) want="$want_t2" ;;
        t3_streamshare_xor) want="$want_t3" ;;
        t4_subdirs) want="$want_t4" ;;
    esac
    # Direct x86-64 parity
    if GLORIOUS_BACKEND=x86 timeout 60s "$g2" native "$tmp/$tc.glorious" -o "$tmp/${tc}_x86" > "$tmp/${tc}_x86.log" 2>&1; then
        got_x86=$(timeout 30s "$tmp/${tc}_x86" 2>&1) || true
        if [ "$got_x86" = "$want" ]; then
            ok "t5_x86_parity_$tc"
        else
            bad "t5_x86_parity_$tc" "x86 output differed: [$got_x86] vs [$want]"
        fi
    else
        bad "t5_x86_parity_$tc" "x86 compile failed: $(cat "$tmp/${tc}_x86.log")"
    fi
done

# C99 + ASan/LSan parity (covers binary, 32KB, comptime XOR, subdirs)
run_expect_c99_asan "t5_t1_embed_str" "$tmp/t1_embed_str.glorious" "$want_t1"
run_expect_c99_asan "t5_t2_embed_bytes" "$tmp/t2_embed_bytes.glorious" "$want_t2"
run_expect_c99_asan "t5_t3_streamshare_xor" "$tmp/t3_streamshare_xor.glorious" "$want_t3"
run_expect_c99_asan "t5_t4_subdirs" "$tmp/t4_subdirs.glorious" "$want_t4"

# WASM WASI parity
run_expect_wasm "t5_t1_embed_str" "$tmp/t1_embed_str.glorious" "$want_t1"
run_expect_wasm "t5_t2_embed_bytes" "$tmp/t2_embed_bytes.glorious" "$want_t2"
run_expect_wasm "t5_t3_streamshare_xor" "$tmp/t3_streamshare_xor.glorious" "$want_t3"
run_expect_wasm "t5_t4_subdirs" "$tmp/t4_subdirs.glorious" "$want_t4"

# ------------------------------------------------------------------ 6. Compile-time error diagnostics
cat > "$tmp/e1_missing_bytes.glorious" <<'EOF'
const X: &[u8] = embed_bytes("data/no_such_file.bin");
fn main() -> usize { X.len() }
EOF
run_expect_fail "e1_missing_file_bytes" "$tmp/e1_missing_bytes.glorious" "no_such_file.bin" "file not found"

cat > "$tmp/e2_missing_str.glorious" <<'EOF'
fn main() -> usize { embed_str("data/missing_text.txt").len() }
EOF
run_expect_fail "e2_missing_file_str" "$tmp/e2_missing_str.glorious" "missing_text.txt" "file not found"

cat > "$tmp/e3_invalid_utf8.glorious" <<'EOF'
const BAD: &str = embed_str("data/invalid_utf8.bin");
fn main() -> usize { BAD.len() }
EOF
run_expect_fail "e3_invalid_utf8_str" "$tmp/e3_invalid_utf8.glorious" "not valid UTF-8" "invalid_utf8.bin"

cat > "$tmp/e4_non_const_path.glorious" <<'EOF'
fn load(p: &str) -> &[u8] { embed_bytes(p) }
fn main() -> usize { load("data/binary.bin").len() }
EOF
run_expect_fail "e4_non_const_path_bytes" "$tmp/e4_non_const_path.glorious" "not known at compile time"

cat > "$tmp/e5_non_const_path_str.glorious" <<'EOF'
fn load(p: &str) -> &str { embed_str(p) }
fn main() -> usize { load("data/hello.txt").len() }
EOF
run_expect_fail "e5_non_const_path_str" "$tmp/e5_non_const_path_str.glorious" "not known at compile time"

cat > "$tmp/e6_empty_path.glorious" <<'EOF'
fn main() -> usize { embed_bytes("").len() }
EOF
run_expect_fail "e6_empty_path" "$tmp/e6_empty_path.glorious" "cannot be empty"

echo "=== Summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
