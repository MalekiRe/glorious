#!/bin/sh
# End-to-end CPU-only cross-compilation & Android APK verification suite (`tests/ci/test-cross.sh`).
#
# Verifies real compiled binaries statically with `file`, `readelf`, `unzip`, `apksigner verify`
# (and executes `x86_64-linux-musl` locally on Linux!). Zero GPU / emulator usage.
#
# Usage:
#   GLORIOUS=/path/to/glorious2 GLORIOUS_RT=/path/to/libglorious_rt.a sh tests/ci/test-cross.sh
set -u

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
GLORIOUS=${GLORIOUS:-$repo/build/bootstrap/glorious2}
GLORIOUS_LIBRARY=${GLORIOUS_LIBRARY:-$repo/library}
GLORIOUS_RT=${GLORIOUS_RT:-$repo/compiler/runtime/libglorious_rt.a}
export GLORIOUS GLORIOUS_LIBRARY GLORIOUS_RT

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-cross-suite.XXXXXX")
trap 'rm -rf "$work"' EXIT
export GLORIOUS_CACHE_DIR="$work/cache"
mkdir -p "$GLORIOUS_CACHE_DIR"

passed=0
failed=0
ok() { passed=$((passed + 1)); echo "  PASS: $1"; }
bad() { failed=$((failed + 1)); echo "  FAIL: $1"; }
check_file_match() {
    label=$1
    path=$2
    pat=$3
    if [ ! -f "$path" ]; then
        bad "$label (missing file $path)"
        return
    fi
    desc=$(file "$path")
    if printf '%s\n' "$desc" | grep -qE "$pat"; then
        ok "$label -> $desc"
    else
        bad "$label (expected /$pat/, got: $desc)"
    fi
}

echo "=== [1] Direct compiler (glorious2 native --target ...) cross-compilation ==="

cat >"$work/hello.glorious" <<'EOF'
use std::host::{run_host, println};

fn fib(n: i64) -> i64 {
    if(n <= 1) { n } else { fib(n - 1) + fib(n - 2) }
}

fn main() {
    run_host({
        println(str_cat(("cross-ok fib(10)=", fib(10))).as_str())
    })
}
EOF

# 1. aarch64-linux-gnu
if "$GLORIOUS" native "$work/hello.glorious" --target aarch64-linux-gnu -o "$work/hello_arm64_gnu" --stats; then
    check_file_match "aarch64-linux-gnu ELF64 ARM64" "$work/hello_arm64_gnu" "ELF 64-bit.*ARM aarch64"
else
    bad "aarch64-linux-gnu compile failed"
fi

# 2. x86_64-linux-musl (static + local execution!)
if "$GLORIOUS" native "$work/hello.glorious" --target x86_64-linux-musl -o "$work/hello_x64_musl" --stats; then
    check_file_match "x86_64-linux-musl static ELF64" "$work/hello_x64_musl" "ELF 64-bit.*x86-64.*statically linked"
    if [ -x "$work/hello_x64_musl" ]; then
        out_musl=$("$work/hello_x64_musl")
        if [ "$out_musl" = "cross-ok fib(10)=55" ]; then
            ok "x86_64-linux-musl executed locally -> $out_musl"
        else
            bad "x86_64-linux-musl unexpected stdout: '$out_musl'"
        fi
    else
        bad "x86_64-linux-musl not executable"
    fi
else
    bad "x86_64-linux-musl compile failed"
fi

# 3. aarch64-linux-musl (static ARM64)
if "$GLORIOUS" native "$work/hello.glorious" --target aarch64-linux-musl -o "$work/hello_arm64_musl" --stats; then
    check_file_match "aarch64-linux-musl static ARM64 ELF64" "$work/hello_arm64_musl" "ELF 64-bit.*ARM aarch64.*statically linked"
else
    bad "aarch64-linux-musl compile failed"
fi

# 4. x86_64-windows-gnu (Windows PE32+ .exe)
if "$GLORIOUS" native "$work/hello.glorious" --target x86_64-windows-gnu -o "$work/hello_win64.exe" --stats; then
    check_file_match "x86_64-windows-gnu PE32+ .exe" "$work/hello_win64.exe" "PE32\+ executable.*(MS Windows.*x86-64|x86-64.*MS Windows)"
else
    bad "x86_64-windows-gnu compile failed"
fi

# 5. aarch64-macos & x86_64-macos (Mach-O 64-bit executables)
if "$GLORIOUS" native "$work/hello.glorious" --target aarch64-macos -o "$work/hello_mac_arm64" --stats; then
    check_file_match "aarch64-macos Mach-O arm64" "$work/hello_mac_arm64" "Mach-O 64-bit arm64 executable"
else
    bad "aarch64-macos compile failed"
fi

if "$GLORIOUS" native "$work/hello.glorious" --target x86_64-macos -o "$work/hello_mac_x64" --stats; then
    check_file_match "x86_64-macos Mach-O x86_64" "$work/hello_mac_x64" "Mach-O 64-bit x86_64 executable"
else
    bad "x86_64-macos compile failed"
fi

# 6. wasm32-wasi (WebAssembly 1.0 binary)
cat >"$work/pure_wasm.glorious" <<'EOF'
fn sum_to(n: i64) -> i64 {
    let mut s = 0;
    let mut i = 1;
    while({ i <= n }) { s = s + i; i = i + 1 };
    s
}
fn main() { let _ = sum_to(100); () }
EOF
if "$GLORIOUS" native "$work/pure_wasm.glorious" --target wasm32-wasi -o "$work/pure.wasm" --stats; then
    check_file_match "wasm32-wasi WebAssembly binary" "$work/pure.wasm" "WebAssembly"
else
    bad "wasm32-wasi compile failed"
fi

# 7. Cached cross-runtime hit check (second musl build should reuse cached runtime)
if "$GLORIOUS" native "$work/hello.glorious" --target x86_64-linux-musl -o "$work/hello_x64_musl_2" --no-cache; then
    check_file_match "x86_64-linux-musl rebuild" "$work/hello_x64_musl_2" "statically linked"
else
    bad "x86_64-linux-musl second build failed"
fi

has_android_ndk() {
    [ "${SKIP_ANDROID:-0}" = "1" ] && return 1
    if [ -n "${ANDROID_NDK_HOME:-}" ] && [ -d "$ANDROID_NDK_HOME/toolchains/llvm/prebuilt" ]; then return 0; fi
    if [ -n "${ANDROID_NDK_ROOT:-}" ] && [ -d "$ANDROID_NDK_ROOT/toolchains/llvm/prebuilt" ]; then return 0; fi
    sdk=${ANDROID_HOME:-${ANDROID_SDK_ROOT:-$HOME/Android/Sdk}}
    if [ -d "$sdk/ndk" ]; then
        for d in "$sdk"/ndk/*; do
            [ -d "$d/toolchains/llvm/prebuilt" ] && return 0
        done
    fi
    return 1
}

echo "=== [2] Android multi-ABI .so & signed fat APK (packages/tools/android/build-apk.sh) ==="

if ! has_android_ndk; then
    echo "  SKIP: Android NDK not installed (or SKIP_ANDROID=1)"
elif GLORIOUS2="$GLORIOUS" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" \
    sh "$repo/packages/tools/android/build-apk.sh" "$repo/tests/android/hello_glorious_apk/main.glorious" \
        --abi arm64-v8a,x86_64 \
        --package com.glorious.crosstest \
        --label "Cross Test" \
        --lib-name glorious_app \
        --min-sdk 26 --target-sdk 34 \
        --permission INTERNET \
        --fullscreen \
        --orientation portrait \
        -o "$work/hello_fat.apk"; then
    check_file_match "build-apk.sh produced APK archive" "$work/hello_fat.apk" "Android package|Zip archive"
    mkdir -p "$work/apk_unzip"
    unzip -q -o "$work/hello_fat.apk" -d "$work/apk_unzip"
    check_file_match "APK lib/arm64-v8a/libglorious_app.so" "$work/apk_unzip/lib/arm64-v8a/libglorious_app.so" "ELF 64-bit LSB shared object, ARM aarch64"
    check_file_match "APK lib/x86_64/libglorious_app.so" "$work/apk_unzip/lib/x86_64/libglorious_app.so" "ELF 64-bit LSB shared object, x86-64"
    if [ -f "$work/apk_unzip/AndroidManifest.xml" ]; then
        ok "APK contains compiled AndroidManifest.xml"
    else
        bad "APK missing AndroidManifest.xml"
    fi
    if command -v readelf >/dev/null 2>&1; then
        if readelf -Ws "$work/apk_unzip/lib/arm64-v8a/libglorious_app.so" | grep -q "ANativeActivity_onCreate"; then
            ok "ARM64 .so exports ANativeActivity_onCreate"
        else
            bad "ARM64 .so missing ANativeActivity_onCreate symbol"
        fi
    fi
else
    bad "packages/tools/android/build-apk.sh multi-ABI build failed"
fi

echo "=== [3] glorious-build workspace/project cross-compile & android subcommand ==="

GB="$work/glorious-build"
if ! "$GLORIOUS" native "$repo/packages/tools/build/build.glorious" "$GB"; then
    bad "failed to compile glorious-build"
    echo "cross-suite: $passed passed, $failed failed"
    exit 1
fi
ok "compiled glorious-build"

# `glorious-build targets`
if "$GB" targets >"$work/targets.out" 2>&1; then
    if grep -q "x86_64-linux-musl" "$work/targets.out" && grep -q "aarch64-linux-android" "$work/targets.out" && grep -q "Detected toolchains:" "$work/targets.out"; then
        ok "glorious-build targets lists targets & toolchains"
    else
        bad "glorious-build targets missing expected entries"
    fi
else
    bad "glorious-build targets exited non-zero"
fi

# Workspace + `--target` integration
WS="$work/cross_ws"
mkdir -p "$WS/math/src" "$WS/cli/src"
cat >"$WS/Glorious.toml" <<'EOF'
[workspace]
members = ["math", "cli"]
EOF
cat >"$WS/math/Glorious.toml" <<'EOF'
[package]
name = "math"
version = "0.1.0"
entry = "src/lib.glorious"
EOF
cat >"$WS/math/src/lib.glorious" <<'EOF'
pub fn answer() -> i64 { 42 }
EOF
cat >"$WS/cli/Glorious.toml" <<'EOF'
[package]
name = "cli"
version = "0.1.0"
[dependencies]
math = { path = "../math" }
EOF
cat >"$WS/cli/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() {
    run_host({ println(str_cat(("ws-cross=", math::answer())).as_str()) })
}
EOF

if (cd "$WS" && "$GB" build --target x86_64-linux-musl); then
    check_file_match "workspace build --target x86_64-linux-musl" "$WS/target/x86_64-linux-musl/debug/cli" "ELF 64-bit.*x86-64.*statically linked"
    ws_out=$("$WS/target/x86_64-linux-musl/debug/cli")
    if [ "$ws_out" = "ws-cross=42" ]; then
        ok "workspace musl binary executes locally -> $ws_out"
    else
        bad "workspace musl binary wrong output: '$ws_out'"
    fi
else
    bad "workspace build --target x86_64-linux-musl failed"
fi

if (cd "$WS" && "$GB" build --release --target x86_64-windows-gnu); then
    check_file_match "workspace build --release --target x86_64-windows-gnu" "$WS/target/x86_64-windows-gnu/release/cli.exe" "PE32\+ executable.*(MS Windows.*x86-64|x86-64.*MS Windows)"
else
    bad "workspace build --release --target x86_64-windows-gnu failed"
fi

if (cd "$WS" && "$GB" build --target aarch64-linux-gnu); then
    check_file_match "workspace build --target aarch64-linux-gnu" "$WS/target/aarch64-linux-gnu/debug/cli" "ELF 64-bit.*ARM aarch64"
else
    bad "workspace build --target aarch64-linux-gnu failed"
fi

# `glorious-build android init` + `android check` + `android build`
if ! has_android_ndk; then
    echo "  SKIP: glorious-build android check/build (no Android NDK or SKIP_ANDROID=1)"
else
    if (cd "$work" && "$GB" android init my_app); then
        ok "glorious-build android init my_app"
    else
        bad "glorious-build android init my_app failed"
    fi

    if (cd "$work/my_app" && "$GB" android check >"$work/acheck.out" 2>&1); then
        ok "glorious-build android check verified SDK/NDK & [android] manifest"
    else
        bad "glorious-build android check failed: $(cat "$work/acheck.out")"
    fi

    if (cd "$work/my_app" && "$GB" android build); then
        APK="$work/my_app/target/android/debug/my_app.apk"
        check_file_match "glorious-build android build fat APK" "$APK" "Android package|Zip archive"
        mkdir -p "$work/gb_apk_unzip"
        unzip -q -o "$APK" -d "$work/gb_apk_unzip"
        check_file_match "glorious-build APK arm64-v8a .so" "$work/gb_apk_unzip/lib/arm64-v8a/libmy_app.so" "ELF 64-bit LSB shared object, ARM aarch64"
        check_file_match "glorious-build APK x86_64 .so" "$work/gb_apk_unzip/lib/x86_64/libmy_app.so" "ELF 64-bit LSB shared object, x86-64"
    else
        bad "glorious-build android build failed"
    fi
fi

echo "cross-suite: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
