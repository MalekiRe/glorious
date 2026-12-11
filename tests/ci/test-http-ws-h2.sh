#!/usr/bin/env bash
# End-to-End Verification Suite for `packages/http` Hardening:
#   - Pure-Glorious WebSocket (RFC 6455) client & server (handshake vector,
#     masking enforcement §5.1, control frame checks §5.5, 7/16/64-bit lengths,
#     fragmented reassembly + interleaved Ping, automatic Ping->Pong, Close)
#   - Full HTTP/2 RFC 7541 HPACK (Huffman encode & decode, static + dynamic
#     table eviction, dynamic table size updates, ALL Appendix C.1-C.6 vectors)
#   - Full HTTP/2 RFC 7540 multiplexing & flow control over real loopback TCP
#     (concurrent interleaved streams 1/3/5, >64KB WINDOW_UPDATE flow control,
#     SETTINGS/ACK, PING/ACK, RST_STREAM, GOAWAY)
#   - HTTP/1.1 chunked transfer-encoding & streaming bodies over real loopback TCP
# Runs under Native LLVM and C99 Clang ASan/LSan. Strictly CPU-only.
set -euo pipefail

ulimit -c 0 2>/dev/null || true

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
if [ -n "${GLORIOUS:-}" ]; then
    :
elif [ -x "$ROOT/build/bootstrap/glorious2" ]; then
    GLORIOUS="$ROOT/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    GLORIOUS="$(command -v glorious2-base)"
elif command -v glorious2 >/dev/null 2>&1; then
    GLORIOUS="$(command -v glorious2)"
else
    GLORIOUS="$ROOT/build/bootstrap/glorious2"
fi
LIB="${GLORIOUS_LIBRARY:-$ROOT/library}"
CC="${CC:-clang}"

if [ ! -x "$GLORIOUS" ]; then
    echo "FAIL: glorious2 compiler not found at $GLORIOUS" >&2
    exit 1
fi

TMPDIR_WORK="$(mktemp -d "${TMPDIR:-/tmp}/glo-http-ws-h2-XXXXXX")"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

export XDG_CACHE_HOME="$TMPDIR_WORK/cache"
export GLORIOUS_CACHE_DIR="$TMPDIR_WORK/cache"
export GLORIOUS_LIBRARY="$LIB"
export SKIP_GPU=1
mkdir -p "$TMPDIR_WORK/cache"

# Locate or build libglorious_rt.a in temp dir without modifying compiler/runtime/
if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    RT="$GLORIOUS_RT"
elif [ -f "$ROOT/compiler/runtime/libglorious_rt.a" ]; then
    RT="$ROOT/compiler/runtime/libglorious_rt.a"
else
    RT="$TMPDIR_WORK/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUS2="$GLORIOUS" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT") > "$TMPDIR_WORK/rt.build.log" 2>&1 || {
            echo "FAIL: could not build libglorious_rt.a:" >&2
            cat "$TMPDIR_WORK/rt.build.log" >&2
            exit 1
        }
fi
export GLORIOUS_RT="$RT"

PASS=0
FAIL=0

ok() {
    PASS=$((PASS + 1))
    printf '  PASS  %s\n' "$1"
}

bad() {
    FAIL=$((FAIL + 1))
    printf '  FAIL  %s: %s\n' "$1" "$2" >&2
}

echo "=== [1] Modern Effect Row Syntax & Type-Checks ==="
if grep -rnE '\{[^{}]*\|[^{}]*\}' "$ROOT/packages/http" > "$TMPDIR_WORK/legacy_syntax.txt" 2>&1; then
    bad "no_legacy_effect_row_syntax" "found legacy effect row syntax: $(cat "$TMPDIR_WORK/legacy_syntax.txt")"
else
    ok "no_legacy_effect_row_syntax"
fi

if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" check --lib --library "$LIB" "$ROOT/packages/http/lib.glorious") > "$TMPDIR_WORK/check_lib.log" 2>&1; then
    ok "check_lib_packages_http"
else
    bad "check_lib_packages_http" "$(cat "$TMPDIR_WORK/check_lib.log")"
fi

if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" check --library "$LIB" "$ROOT/packages/http/ws_h2_tests.glorious") > "$TMPDIR_WORK/check_suite.log" 2>&1; then
    ok "check_packages_http_ws_h2_tests"
else
    bad "check_packages_http_ws_h2_tests" "$(cat "$TMPDIR_WORK/check_suite.log")"
fi

echo "=== [2] Native LLVM: packages/http/ws_h2_tests.glorious ==="
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" "$ROOT/packages/http/ws_h2_tests.glorious" -o "$TMPDIR_WORK/ws_h2_llvm") > "$TMPDIR_WORK/llvm_comp.log" 2>&1; then
    if timeout 30s "$TMPDIR_WORK/ws_h2_llvm" | tee "$TMPDIR_WORK/llvm_run.out"; then
        if grep -qF "WS/H2/CHUNKED SUITE: 21 passed, 0 failed" "$TMPDIR_WORK/llvm_run.out"; then
            ok "native_llvm_ws_h2_chunked_21_tests"
        else
            bad "native_llvm_ws_h2_chunked_21_tests" "unexpected summary output"
        fi
    else
        bad "native_llvm_ws_h2_chunked_21_tests" "runtime failure"
    fi
else
    bad "native_llvm_ws_h2_chunked_21_tests" "compile failure: $(cat "$TMPDIR_WORK/llvm_comp.log")"
fi

echo "=== [3] Native LLVM: packages/http/tests.glorious (Regression) ==="
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" "$ROOT/packages/http/tests.glorious" -o "$TMPDIR_WORK/http_llvm") > "$TMPDIR_WORK/http_comp.log" 2>&1; then
    if timeout 30s "$TMPDIR_WORK/http_llvm" > "$TMPDIR_WORK/http_run.out"; then
        if grep -qF "HTTP SUITE: 30 passed, 0 failed" "$TMPDIR_WORK/http_run.out"; then
            ok "native_llvm_http_regression_30_tests"
        else
            bad "native_llvm_http_regression_30_tests" "$(cat "$TMPDIR_WORK/http_run.out")"
        fi
    else
        bad "native_llvm_http_regression_30_tests" "runtime failure"
    fi
else
    bad "native_llvm_http_regression_30_tests" "compile failure: $(cat "$TMPDIR_WORK/http_comp.log")"
fi

echo "=== [4] C99 + Clang ASan (Full 21-test TCP + Codec Suite) & LSan (0-Leak Codec Check) ==="
if command -v "$CC" >/dev/null 2>&1; then
    (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" c --raw-rt --library "$LIB" "$ROOT/compiler/runtime/rt.glorious" > "$TMPDIR_WORK/rt.c")
    (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O0 -std=c99 -w -fsanitize=address -fno-omit-frame-pointer -c "$TMPDIR_WORK/rt.c" -o "$TMPDIR_WORK/rt_asan.o")
    (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -c "$ROOT/compiler/runtime/switch.S" -o "$TMPDIR_WORK/switch.o")
    (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O0 -std=c99 -w -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/abi_shims.c" -o "$TMPDIR_WORK/abi_shims_asan.o")
    (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O0 -std=c99 -w -fsanitize=address -fno-omit-frame-pointer -c "$ROOT/compiler/runtime/intrinsics.c" -o "$TMPDIR_WORK/intrinsics_asan.o")

    # 4a. Full 21-test suite (including real multi-threaded loopback TCP) under AddressSanitizer
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" c --library "$LIB" "$ROOT/packages/http/ws_h2_tests.glorious" -o "$TMPDIR_WORK/ws_h2.c") > "$TMPDIR_WORK/c99_gen.log" 2>&1; then
        bad "c99_asan_ws_h2_codegen" "$(head -n 30 "$TMPDIR_WORK/c99_gen.log")"
    elif ! (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O0 -std=c99 -w -fsanitize=address -fno-omit-frame-pointer \
        "$TMPDIR_WORK/ws_h2.c" "$TMPDIR_WORK/rt_asan.o" "$TMPDIR_WORK/switch.o" \
        "$TMPDIR_WORK/abi_shims_asan.o" "$TMPDIR_WORK/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$TMPDIR_WORK/ws_h2_asan") > "$TMPDIR_WORK/c99_cc.log" 2>&1; then
        bad "c99_asan_ws_h2_compile" "$(head -n 30 "$TMPDIR_WORK/c99_cc.log")"
    else
        set +e
        ASAN_OPTIONS="detect_leaks=0:halt_on_error=1" timeout 30s "$TMPDIR_WORK/ws_h2_asan" > "$TMPDIR_WORK/asan.out" 2> "$TMPDIR_WORK/asan.err"
        rc_asan=$?
        set -e
        if [ "$rc_asan" -eq 0 ] && grep -qF "WS/H2/CHUNKED SUITE: 21 passed, 0 failed" "$TMPDIR_WORK/asan.out" && ! grep -qE "ERROR: AddressSanitizer|SUMMARY: AddressSanitizer" "$TMPDIR_WORK/asan.err"; then
            ok "c99_asan_ws_h2_chunked_21_tests"
        else
            bad "c99_asan_ws_h2_chunked_21_tests" "rc=$rc_asan $(cat "$TMPDIR_WORK/asan.out" "$TMPDIR_WORK/asan.err" | head -n 40)"
        fi
    fi

    # 4b. Single-threaded codec & in-memory suite under ASan + LSan (strict 0 leaks!)
    ln -sf "$ROOT/packages/http/http.glorious" "$TMPDIR_WORK/http.glorious"
    ln -sf "$ROOT/packages/http/ws.glorious" "$TMPDIR_WORK/ws.glorious"
    ln -sf "$ROOT/packages/http/h2.glorious" "$TMPDIR_WORK/h2.glorious"
    cat > "$TMPDIR_WORK/lsan_codecs.glorious" <<'EOF'
pub mod http;
pub mod ws;
pub mod h2;

use std::vec::{Vec};
use std::bytes::{hex_encode};
use std::host::{Console, Process, run_host, println, exit};
use http::{encode_chunked, decode_chunked, ChunkedDecoder};
use ws::{WsFrame, WsOpcode, ws_accept_key};
use h2::{HpackTable, hpack_huffman_encode, hpack_huffman_decode, hpack_encode_block, hpack_decode_block, h2_window_update, h2_encode_frame, h2_decode_frame};

fn main() / {Console} {
    run_host(fn() / {Console, Process} {
        let ok1 = String::as_str(&ws_accept_key("dGhlIHNhbXBsZSBub25jZQ==")) == "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=";
        let wf = WsFrame::text("Hello", true, [0x37u8, 0xfau8, 0x21u8, 0x3du8]);
        let ww = WsFrame::encode(&wf);
        let ok2 = WsFrame::decode_checked(Vec::as_slice(&ww), true, false).is_ok();

        let mut enc = HpackTable::new(256usize);
        let mut dec = HpackTable::new(256usize);
        let mut h: Vec<(String, String)> = Vec::new();
        Vec::push(&mut h, (String::from(":method"), String::from("GET")));
        Vec::push(&mut h, (String::from(":authority"), String::from("www.example.com")));
        Vec::push(&mut h, (String::from("custom-key"), String::from("custom-value")));
        let blk = hpack_encode_block(&mut enc, &h, true);
        let ok3 = match(hpack_decode_block(&mut dec, Vec::as_slice(&blk))) {
            Ok(out) => Vec::len(&out) == 3usize,
            Err(_) => false
        };
        let he = hpack_huffman_encode("www.example.com".as_bytes());
        let ok4 = String::as_str(&hex_encode(Vec::as_slice(&he))) == "f1e3c2e5f23a6ba0ab90f4ff"
            and { match(hpack_huffman_decode(Vec::as_slice(&he))) { Ok(b) => Vec::len(&b) == 15usize, Err(_) => false } };

        let wu = h2_window_update(1u32, 65536u32);
        let wuw = h2_encode_frame(&wu);
        let ok5 = h2_decode_frame(Vec::as_slice(&wuw)).is_ok();

        let cw = encode_chunked("streaming chunked payload!".as_bytes(), 5usize);
        let mut cdec = ChunkedDecoder::new();
        let mut cout = Vec::new();
        let ok6 = decode_chunked(Vec::as_slice(&cw)).is_ok()
            and { ChunkedDecoder::feed(&mut cdec, Vec::as_slice(&cw), &mut cout).is_ok() }
            and { ChunkedDecoder::is_done(&cdec) };

        if(ok1 and { ok2 } and { ok3 } and { ok4 } and { ok5 } and { ok6 }) {
            println("LSAN_CODECS_0LEAKS_OK")
        } else {
            exit(1i32)
        }
    })
}
EOF
    if ! (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" c --library "$LIB" "$TMPDIR_WORK/lsan_codecs.glorious" -o "$TMPDIR_WORK/lsan_codecs.c") > "$TMPDIR_WORK/lsan_gen.log" 2>&1; then
        bad "c99_lsan_codecs_codegen" "$(head -n 25 "$TMPDIR_WORK/lsan_gen.log")"
    elif ! (ulimit -c 0; nice -n 19 ionice -c 3 "$CC" -O0 -std=c99 -w -fsanitize=address -fno-omit-frame-pointer \
        "$TMPDIR_WORK/lsan_codecs.c" "$TMPDIR_WORK/rt_asan.o" "$TMPDIR_WORK/switch.o" \
        "$TMPDIR_WORK/abi_shims_asan.o" "$TMPDIR_WORK/intrinsics_asan.o" \
        -lpthread -ldl -lm -o "$TMPDIR_WORK/lsan_codecs_asan") > "$TMPDIR_WORK/lsan_cc.log" 2>&1; then
        bad "c99_lsan_codecs_compile" "$(head -n 25 "$TMPDIR_WORK/lsan_cc.log")"
    else
        set +e
        ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" timeout 30s "$TMPDIR_WORK/lsan_codecs_asan" > "$TMPDIR_WORK/lsan.out" 2> "$TMPDIR_WORK/lsan.err"
        rc_lsan=$?
        set -e
        if [ "$rc_lsan" -eq 0 ] && grep -qF "LSAN_CODECS_0LEAKS_OK" "$TMPDIR_WORK/lsan.out" && ! grep -qE "ERROR: AddressSanitizer|ERROR: LeakSanitizer|SUMMARY: AddressSanitizer" "$TMPDIR_WORK/lsan.err"; then
            ok "c99_asan_lsan_codecs_0leaks"
        else
            bad "c99_asan_lsan_codecs_0leaks" "rc=$rc_lsan $(cat "$TMPDIR_WORK/lsan.out" "$TMPDIR_WORK/lsan.err" | head -n 40)"
        fi
    fi
fi

echo "============================================================"
echo "HTTP WS + HTTP/2 + CHUNKED VERIFICATION: $PASS passed, $FAIL failed"
echo "============================================================"
[ "$FAIL" -eq 0 ]
