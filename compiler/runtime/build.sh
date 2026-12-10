#!/bin/sh
# Build the pure-Glorious native runtime (`runtime/libglorious_rt.a` by default,
# or Android cross-compiled `runtime/libglorious_rt_android_<arch>.a` when
# `TARGET=x86_64-linux-android` or `TARGET=aarch64-linux-android` is set)
# from `runtime/rt.glorious` + `runtime/switch.S` (zero Rust, zero C).
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
compiler=${GLORIOUSC:-${GLORIOUS2:-$root/build/bootstrap/gloriousc}}
if [ ! -x "$compiler" ] && [ -x "$root/build/bootstrap/glorious2" ]; then
    compiler=$root/build/bootstrap/glorious2
fi
if [ ! -x "$compiler" ] && command -v gloriousc >/dev/null 2>&1; then
    compiler=$(command -v gloriousc)
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
target=${TARGET:-}

find_android_ndk() {
    if [ -n "${ANDROID_NDK_HOME:-}" ] && [ -d "$ANDROID_NDK_HOME/toolchains/llvm/prebuilt" ]; then
        printf '%s\n' "$ANDROID_NDK_HOME"
        return 0
    fi
    if [ -n "${ANDROID_NDK_ROOT:-}" ] && [ -d "$ANDROID_NDK_ROOT/toolchains/llvm/prebuilt" ]; then
        printf '%s\n' "$ANDROID_NDK_ROOT"
        return 0
    fi
    sdk=${ANDROID_HOME:-${ANDROID_SDK_ROOT:-$HOME/Android/Sdk}}
    if [ -d "$sdk/ndk" ]; then
        best=""
        for d in "$sdk"/ndk/*; do
            if [ -d "$d/toolchains/llvm/prebuilt" ]; then
                best=$d
            fi
        done
        if [ -n "$best" ]; then
            printf '%s\n' "$best"
            return 0
        fi
    fi
    return 1
}

cc="clang"
ar_bin="ar"
extra_cflags=""
default_out="$root/compiler/runtime/libglorious_rt.a"

if [ -n "$target" ]; then
    case "$target" in
        x86_64-linux-android*)
            arch="x86_64"
            api=${target#x86_64-linux-android}
            ;;
        aarch64-linux-android*)
            arch="aarch64"
            api=${target#aarch64-linux-android}
            ;;
        *)
            echo "runtime/build.sh: unsupported TARGET '$target' (expected x86_64-linux-android[API] or aarch64-linux-android[API])" >&2
            exit 1
            ;;
    esac
    api=${api:-${ANDROID_API:-35}}
    ndk=$(find_android_ndk) || {
        echo "runtime/build.sh: Android NDK not found (set ANDROID_NDK_HOME or ANDROID_HOME)" >&2
        exit 1
    }
    ndk_bin="$ndk/toolchains/llvm/prebuilt/linux-x86_64/bin"
    cc="$ndk_bin/${arch}-linux-android${api}-clang"
    if [ ! -x "$cc" ]; then
        echo "runtime/build.sh: NDK compiler not found at $cc" >&2
        exit 1
    fi
    if [ -x "$ndk_bin/llvm-ar" ]; then
        ar_bin="$ndk_bin/llvm-ar"
    fi
    extra_cflags="-fPIC"
    default_out="$root/compiler/runtime/libglorious_rt_android_${arch}.a"
fi

out=${1:-$default_out}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-rt-XXXXXX")
trap 'rm -rf "$tmp"' EXIT

"$compiler" ir "$root/compiler/runtime/rt.glorious" --raw-rt -o "$tmp/rt.bc" --library "$lib"
# shellcheck disable=SC2086
"$cc" -O2 $extra_cflags -ffunction-sections -fdata-sections -c -Wno-override-module "$tmp/rt.bc" -o "$tmp/rt.o"
# shellcheck disable=SC2086
"$cc" -O2 $extra_cflags -c "$root/compiler/runtime/switch.S" -o "$tmp/switch.o"
# shellcheck disable=SC2086
"$cc" -O2 $extra_cflags -ffunction-sections -fdata-sections -c "$root/compiler/runtime/intrinsics.c" -o "$tmp/intrinsics.o"
# shellcheck disable=SC2086
"$cc" -O2 $extra_cflags -ffunction-sections -fdata-sections -c "$root/compiler/runtime/abi_shims.c" -o "$tmp/abi_shims.o"
"$ar_bin" rcs "$tmp/libglorious_rt.a" "$tmp/rt.o" "$tmp/switch.o" "$tmp/intrinsics.o" "$tmp/abi_shims.o"
mv -f "$tmp/libglorious_rt.a" "$out"
