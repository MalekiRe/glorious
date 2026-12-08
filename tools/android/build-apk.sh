#!/bin/sh
# Build a signed, aligned Android APK from a pure-Glorious `NativeActivity` entry file.
#
# Usage:
#   tools/android/build-apk.sh ENTRY.glorious [-o OUT.apk]
#       [--abi x86_64|arm64-v8a|all] [--package PKG] [--label LABEL]
#       [--lib-name NAME] [--api LEVEL] [--library DIR]
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
compiler=${GLORIOUS2:-$root/build/bootstrap/glorious2}
if [ ! -x "$compiler" ] && command -v glorious2 >/dev/null 2>&1; then
    compiler=$(command -v glorious2)
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
sdk=${ANDROID_HOME:-${ANDROID_SDK_ROOT:-$HOME/Android/Sdk}}

entry=""
out=""
abi="x86_64"
pkg="com.glorious.hello"
label="Hello Glorious"
lib_name="glorious_app"
api="${ANDROID_API:-35}"

usage() {
    echo "usage: $0 ENTRY.glorious [-o OUT.apk] [--abi x86_64|arm64-v8a|all] [--package PKG] [--label LABEL] [--lib-name NAME] [--api LEVEL] [--library DIR]" >&2
    exit 64
}

while [ "$#" -gt 0 ]; do
    case "$1" in
        -o)
            [ "$#" -ge 2 ] || usage
            out=$2
            shift 2
            ;;
        --abi)
            [ "$#" -ge 2 ] || usage
            abi=$2
            shift 2
            ;;
        --package)
            [ "$#" -ge 2 ] || usage
            pkg=$2
            shift 2
            ;;
        --label)
            [ "$#" -ge 2 ] || usage
            label=$2
            shift 2
            ;;
        --lib-name)
            [ "$#" -ge 2 ] || usage
            lib_name=$2
            shift 2
            ;;
        --api)
            [ "$#" -ge 2 ] || usage
            api=$2
            shift 2
            ;;
        --library)
            [ "$#" -ge 2 ] || usage
            lib=$2
            shift 2
            ;;
        -h|--help)
            usage
            ;;
        -*)
            echo "build-apk.sh: unknown option '$1'" >&2
            usage
            ;;
        *)
            if [ -z "$entry" ]; then
                entry=$1
            else
                echo "build-apk.sh: unexpected argument '$1'" >&2
                usage
            fi
            shift
            ;;
    esac
done

[ -n "$entry" ] || usage
[ -f "$entry" ] || { echo "build-apk.sh: entry file not found: $entry" >&2; exit 1; }
[ -x "$compiler" ] || { echo "build-apk.sh: glorious2 compiler not found at $compiler" >&2; exit 1; }

if [ -z "$out" ]; then
    base=$(basename "$entry" .glorious)
    out="$(pwd)/${base}.apk"
fi
case "$out" in
    /*) ;;
    *) out="$(pwd)/$out" ;;
esac

# Locate Android platform jar (`android.jar`)
android_jar="$sdk/platforms/android-${api}/android.jar"
if [ ! -f "$android_jar" ]; then
    for d in "$sdk"/platforms/android-*; do
        if [ -f "$d/android.jar" ]; then
            android_jar="$d/android.jar"
        fi
    done
fi
[ -f "$android_jar" ] || { echo "build-apk.sh: android.jar not found under $sdk/platforms" >&2; exit 1; }

# Locate Android build-tools (`aapt2`, `zipalign`, `apksigner`)
bt_dir=""
if [ -x "$sdk/build-tools/35.0.1/aapt2" ]; then
    bt_dir="$sdk/build-tools/35.0.1"
else
    for d in "$sdk"/build-tools/*; do
        if [ -x "$d/aapt2" ] && [ -x "$d/zipalign" ] && [ -x "$d/apksigner" ]; then
            bt_dir="$d"
        fi
    done
fi
[ -n "$bt_dir" ] || { echo "build-apk.sh: Android build-tools (aapt2/zipalign/apksigner) not found under $sdk/build-tools" >&2; exit 1; }

aapt2="$bt_dir/aapt2"
zipalign="$bt_dir/zipalign"
apksigner="$bt_dir/apksigner"

# Validate requested ABI
case "$abi" in
    x86_64|arm64-v8a|all) ;;
    *)
        echo "build-apk.sh: unsupported --abi '$abi' (expected x86_64, arm64-v8a, or all)" >&2
        exit 1
        ;;
esac

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-apk-XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# Compile shared library `lib/<abi>/lib<lib_name>.so` for each requested ABI
for a in x86_64 arm64-v8a; do
    if [ "$abi" != "all" ] && [ "$abi" != "$a" ]; then
        continue
    fi
    case "$a" in
        x86_64)    arch="x86_64" ;;
        arm64-v8a) arch="aarch64" ;;
        *)         exit 1 ;;
    esac
    triple="${arch}-linux-android${api}"
    rt_android="$root/runtime/libglorious_rt_android_${arch}.a"
    if [ ! -f "$rt_android" ]; then
        echo "build-apk.sh: building Android runtime $rt_android..." >&2
        GLORIOUS2="$compiler" GLORIOUS_LIBRARY="$lib" TARGET="$triple" sh "$root/runtime/build.sh" "$rt_android"
    fi
    mkdir -p "$tmp/pkg/lib/$a"
    so_out="$tmp/pkg/lib/$a/lib${lib_name}.so"
    GLORIOUS_LIBRARY="$lib" GLORIOUS_ANDROID_RT="$rt_android" \
        "$compiler" native "$entry" --target "$triple" --shared -o "$so_out" --library "$lib"
done

# Generate AndroidManifest.xml for NativeActivity
cat > "$tmp/AndroidManifest.xml" <<EOF
<?xml version="1.0" encoding="utf-8"?>
<manifest xmlns:android="http://schemas.android.com/apk/res/android"
    package="${pkg}"
    android:versionCode="1"
    android:versionName="1.0">
    <uses-sdk android:minSdkVersion="24" android:targetSdkVersion="${api}" />
    <application
        android:label="${label}"
        android:hasCode="false"
        android:extractNativeLibs="true">
        <activity
            android:name="android.app.NativeActivity"
            android:label="${label}"
            android:exported="true"
            android:configChanges="orientation|keyboardHidden|screenSize">
            <meta-data
                android:name="android.app.lib_name"
                android:value="${lib_name}" />
            <intent-filter>
                <action android:name="android.intent.action.MAIN" />
                <category android:name="android.intent.category.LAUNCHER" />
            </intent-filter>
        </activity>
    </application>
</manifest>
EOF

# Package manifest & resources with aapt2
"$aapt2" link \
    -I "$android_jar" \
    --manifest "$tmp/AndroidManifest.xml" \
    --min-sdk-version 24 \
    --target-sdk-version "$api" \
    -o "$tmp/unaligned.apk"

# Store native shared libraries uncompressed in the APK
(cd "$tmp/pkg" && zip -0 -q -r "$tmp/unaligned.apk" lib)

# Align APK (page-aligned for Android 11+/15 native library loading)
"$zipalign" -f -p 4 "$tmp/unaligned.apk" "$tmp/aligned.apk"

# Ensure debug keystore exists
keystore="${ANDROID_DEBUG_KEYSTORE:-$HOME/.android/debug.keystore}"
if [ ! -f "$keystore" ]; then
    mkdir -p "$(dirname "$keystore")"
    keytool -genkeypair -v \
        -keystore "$keystore" \
        -storepass android \
        -alias androiddebugkey \
        -keypass android \
        -keyalg RSA \
        -keysize 2048 \
        -validity 10000 \
        -dname "CN=Android Debug,O=Android,C=US" >/dev/null 2>&1
fi

# Sign and verify final APK
mkdir -p "$(dirname "$out")"
"$apksigner" sign \
    --ks "$keystore" \
    --ks-key-alias androiddebugkey \
    --ks-pass pass:android \
    --key-pass pass:android \
    --out "$out" \
    "$tmp/aligned.apk"

"$apksigner" verify "$out"
echo "build-apk.sh: built signed APK -> $out"
