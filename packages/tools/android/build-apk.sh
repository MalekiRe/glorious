#!/bin/sh
# Build a signed, aligned (single-ABI or multi-ABI fat) Android APK from a
# pure-Glorious `NativeActivity` entry file (or prebuilt per-ABI `.so` files).
#
# Usage:
#   tools/android/build-apk.sh ENTRY.glorious [-o OUT.apk]
#       [--abi x86_64|arm64-v8a|all|arm64-v8a,x86_64]
#       [--package PKG] [--label LABEL] [--lib-name NAME]
#       [--min-sdk N] [--target-sdk N] [--api LEVEL]
#       [--version-code N] [--version-name VER]
#       [--permission PERM]... [--fullscreen] [--orientation ORIENT]
#       [--icon PATH.png] [--keystore PATH] [--key-alias ALIAS]
#       [--ks-pass PASS] [--key-pass PASS] [--release]
#       [--so ABI:PATH.so]... [--library DIR]
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
compiler=${GLORIOUS2:-${GLORIOUS:-$root/build/bootstrap/glorious2}}
if [ ! -x "$compiler" ] && command -v glorious2 >/dev/null 2>&1; then
    compiler=$(command -v glorious2)
fi
lib=${GLORIOUS_LIBRARY:-$root/library}

entry=""
out=""
abi="arm64-v8a,x86_64"
pkg="com.glorious.hello"
label="Hello Glorious"
lib_name="glorious_app"
min_sdk="26"
target_sdk="${ANDROID_API:-34}"
version_code="1"
version_name="1.0"
permissions=""
fullscreen="0"
orientation=""
icon=""
keystore=""
key_alias=""
ks_pass="${ANDROID_KEYSTORE_PASS:-}"
key_pass="${ANDROID_KEY_PASS:-}"
release_mode="0"
prebuilt_sos=""

usage() {
    cat >&2 <<'EOF'
usage: build-apk.sh ENTRY.glorious [-o OUT.apk] [OPTIONS]

Options:
  -o, --out PATH              output APK path (default: ./<stem>.apk)
  --abi ABIS                  arm64-v8a | x86_64 | all | arm64-v8a,x86_64 (default: arm64-v8a,x86_64)
  --package PKG               Android application ID (default: com.glorious.hello)
  --label LABEL               Launcher app name (default: Hello Glorious)
  --lib-name NAME             Native library base name (default: glorious_app -> libglorious_app.so)
  --min-sdk LEVEL             minSdkVersion (default: 26)
  --target-sdk LEVEL          targetSdkVersion (default: 34)
  --api LEVEL                 alias for --target-sdk
  --version-code N            android:versionCode (default: 1)
  --version-name VER          android:versionName (default: 1.0)
  --permission PERM           add <uses-permission> (e.g. INTERNET; repeatable)
  --fullscreen                use Theme.NoTitleBar.Fullscreen
  --orientation ORIENT        portrait | landscape | sensor | unspecified
  --icon PATH.png             app launcher icon PNG (packaged via aapt2)
  --keystore PATH             signing keystore (default: ~/.android/debug.keystore)
  --key-alias ALIAS           keystore key alias (default: androiddebugkey)
  --ks-pass PASS              keystore password (or ANDROID_KEYSTORE_PASS env)
  --key-pass PASS             key password (or ANDROID_KEY_PASS env)
  --release                   compile with GLORIOUS_OPT=3
  --so ABI:PATH.so            package prebuilt .so for ABI (repeatable; skips compile)
  --library DIR               Glorious stdlib directory
EOF
    exit 64
}

while [ "$#" -gt 0 ]; do
    case "$1" in
        -o|--out)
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
        --min-sdk)
            [ "$#" -ge 2 ] || usage
            min_sdk=$2
            shift 2
            ;;
        --target-sdk|--api)
            [ "$#" -ge 2 ] || usage
            target_sdk=$2
            shift 2
            ;;
        --version-code)
            [ "$#" -ge 2 ] || usage
            version_code=$2
            shift 2
            ;;
        --version-name)
            [ "$#" -ge 2 ] || usage
            version_name=$2
            shift 2
            ;;
        --permission)
            [ "$#" -ge 2 ] || usage
            permissions="${permissions}${permissions:+ }$2"
            shift 2
            ;;
        --fullscreen)
            fullscreen="1"
            shift
            ;;
        --orientation)
            [ "$#" -ge 2 ] || usage
            orientation=$2
            shift 2
            ;;
        --icon)
            [ "$#" -ge 2 ] || usage
            icon=$2
            shift 2
            ;;
        --keystore)
            [ "$#" -ge 2 ] || usage
            keystore=$2
            shift 2
            ;;
        --key-alias)
            [ "$#" -ge 2 ] || usage
            key_alias=$2
            shift 2
            ;;
        --ks-pass)
            [ "$#" -ge 2 ] || usage
            ks_pass=$2
            shift 2
            ;;
        --key-pass)
            [ "$#" -ge 2 ] || usage
            key_pass=$2
            shift 2
            ;;
        --release)
            release_mode="1"
            shift
            ;;
        --so)
            [ "$#" -ge 2 ] || usage
            prebuilt_sos="${prebuilt_sos}${prebuilt_sos:+ }$2"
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

if [ -z "$prebuilt_sos" ]; then
    [ -n "$entry" ] || usage
    [ -f "$entry" ] || { echo "build-apk.sh: entry file not found: $entry" >&2; exit 1; }
    [ -x "$compiler" ] || { echo "build-apk.sh: glorious2 compiler not found at $compiler (set GLORIOUS2=/path/to/glorious2)" >&2; exit 1; }
fi

if [ -z "$out" ]; then
    if [ -n "$entry" ]; then
        base=$(basename "$entry" .glorious)
    else
        base="$lib_name"
    fi
    out="$(pwd)/${base}.apk"
fi
case "$out" in
    /*) ;;
    *) out="$(pwd)/$out" ;;
esac

# Auto-detect Android SDK across standard paths
sdk=""
searched_sdks=""
for cand in "${ANDROID_HOME:-}" "${ANDROID_SDK_ROOT:-}" "$HOME/Android/Sdk" "/opt/android-sdk"; do
    [ -n "$cand" ] || continue
    searched_sdks="${searched_sdks}${searched_sdks:+, }$cand"
    if [ -d "$cand/build-tools" ] && [ -d "$cand/platforms" ]; then
        sdk="$cand"
        break
    fi
done
if [ -z "$sdk" ]; then
    echo "build-apk.sh: Android SDK not found (searched: ${searched_sdks:-none})" >&2
    echo "  Install Android SDK build-tools & platforms and set ANDROID_HOME (e.g. export ANDROID_HOME=\$HOME/Android/Sdk)" >&2
    echo "  Example: sdkmanager \"platforms;android-34\" \"build-tools;35.0.1\" \"ndk;27.0.12077973\"" >&2
    exit 1
fi

# Locate Android platform jar (`android.jar`)
android_jar="$sdk/platforms/android-${target_sdk}/android.jar"
if [ ! -f "$android_jar" ]; then
    android_jar=""
    for d in "$sdk"/platforms/android-*; do
        if [ -f "$d/android.jar" ]; then
            android_jar="$d/android.jar"
        fi
    done
fi
if [ -z "$android_jar" ] || [ ! -f "$android_jar" ]; then
    echo "build-apk.sh: android.jar not found under $sdk/platforms" >&2
    echo "  Install with: sdkmanager \"platforms;android-${target_sdk}\"" >&2
    exit 1
fi

# Locate newest Android build-tools (`aapt2`, `zipalign`, `apksigner`)
bt_dir=""
for d in "$sdk"/build-tools/*; do
    if [ -x "$d/aapt2" ] && [ -x "$d/zipalign" ] && [ -x "$d/apksigner" ]; then
        bt_dir="$d"
    fi
done
if [ -z "$bt_dir" ]; then
    echo "build-apk.sh: Android build-tools (aapt2/zipalign/apksigner) not found under $sdk/build-tools" >&2
    echo "  Install with: sdkmanager \"build-tools;35.0.1\"" >&2
    exit 1
fi

aapt2="$bt_dir/aapt2"
zipalign="$bt_dir/zipalign"
apksigner="$bt_dir/apksigner"

# Parse requested ABIs (supports `all`, single ABI, or comma-separated list)
abi_list=""
if [ "$abi" = "all" ]; then
    abi_list="arm64-v8a x86_64"
else
    old_ifs=$IFS
    IFS=','
    for a in $abi; do
        case "$a" in
            x86_64|arm64-v8a)
                abi_list="${abi_list}${abi_list:+ }$a"
                ;;
            *)
                IFS=$old_ifs
                echo "build-apk.sh: unsupported --abi '$a' (expected arm64-v8a, x86_64, all, or arm64-v8a,x86_64)" >&2
                exit 1
                ;;
        esac
    done
    IFS=$old_ifs
fi
[ -n "$abi_list" ] || { echo "build-apk.sh: no ABIs selected" >&2; exit 1; }

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-apk-XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# Populate `lib/<abi>/lib<lib_name>.so` from prebuilt `--so` args or by compiling
if [ -n "$prebuilt_sos" ]; then
    for pair in $prebuilt_sos; do
        a=${pair%%:*}
        so_src=${pair#*:}
        [ -f "$so_src" ] || { echo "build-apk.sh: prebuilt .so not found: $so_src" >&2; exit 1; }
        mkdir -p "$tmp/pkg/lib/$a"
        cp -f "$so_src" "$tmp/pkg/lib/$a/lib${lib_name}.so"
    done
else
    for a in $abi_list; do
        case "$a" in
            x86_64)    arch="x86_64" ;;
            arm64-v8a) arch="aarch64" ;;
            *)         exit 1 ;;
        esac
        triple="${arch}-linux-android${target_sdk}"
        mkdir -p "$tmp/pkg/lib/$a"
        so_out="$tmp/pkg/lib/$a/lib${lib_name}.so"
        opt_val="${GLORIOUS_OPT:-2}"
        if [ "$release_mode" = "1" ]; then
            opt_val="3"
        fi
        # `glorious2` now auto-compiles & caches per-target Android runtimes seamlessly!
        GLORIOUS_LIBRARY="$lib" GLORIOUS_OPT="$opt_val" \
            "$compiler" native "$entry" --target "$triple" --shared -o "$so_out" --library "$lib"
    done
fi

# Optional launcher icon compilation via aapt2
flat_icon=""
icon_attr=""
if [ -n "$icon" ]; then
    [ -f "$icon" ] || { echo "build-apk.sh: icon file not found: $icon" >&2; exit 1; }
    mkdir -p "$tmp/res/mipmap-xxxhdpi" "$tmp/res_compiled"
    cp -f "$icon" "$tmp/res/mipmap-xxxhdpi/ic_launcher.png"
    "$aapt2" compile "$tmp/res/mipmap-xxxhdpi/ic_launcher.png" -o "$tmp/res_compiled"
    flat_icon="$tmp/res_compiled/mipmap-xxxhdpi_ic_launcher.png.flat"
    icon_attr='        android:icon="@mipmap/ic_launcher"'
fi

# Generate AndroidManifest.xml for NativeActivity
{
    cat <<EOF
<?xml version="1.0" encoding="utf-8"?>
<manifest xmlns:android="http://schemas.android.com/apk/res/android"
    package="${pkg}"
    android:versionCode="${version_code}"
    android:versionName="${version_name}">
    <uses-sdk android:minSdkVersion="${min_sdk}" android:targetSdkVersion="${target_sdk}" />
EOF
    for perm in $permissions; do
        case "$perm" in
            *.*) full_perm="$perm" ;;
            *)   full_perm="android.permission.${perm}" ;;
        esac
        printf '    <uses-permission android:name="%s" />\n' "$full_perm"
    done
    cat <<EOF
    <application
        android:label="${label}"
EOF
    if [ -n "$icon_attr" ]; then
        printf '%s\n' "$icon_attr"
    fi
    cat <<EOF
        android:hasCode="false"
        android:extractNativeLibs="true">
        <activity
            android:name="android.app.NativeActivity"
            android:label="${label}"
EOF
    if [ "$fullscreen" = "1" ]; then
        printf '            android:theme="@android:style/Theme.NoTitleBar.Fullscreen"\n'
    fi
    if [ -n "$orientation" ]; then
        printf '            android:screenOrientation="%s"\n' "$orientation"
    fi
    cat <<EOF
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
} > "$tmp/AndroidManifest.xml"

# Package manifest & optional resources with aapt2
if [ -n "$flat_icon" ]; then
    "$aapt2" link \
        -I "$android_jar" \
        --manifest "$tmp/AndroidManifest.xml" \
        --min-sdk-version "$min_sdk" \
        --target-sdk-version "$target_sdk" \
        "$flat_icon" \
        -o "$tmp/unaligned.apk"
else
    "$aapt2" link \
        -I "$android_jar" \
        --manifest "$tmp/AndroidManifest.xml" \
        --min-sdk-version "$min_sdk" \
        --target-sdk-version "$target_sdk" \
        -o "$tmp/unaligned.apk"
fi

# Store native shared libraries uncompressed in the APK
(cd "$tmp/pkg" && zip -0 -q -r "$tmp/unaligned.apk" lib)

# Align APK (page-aligned for Android 11+/15 native library loading)
"$zipalign" -f -p 4 "$tmp/unaligned.apk" "$tmp/aligned.apk"

# Keystore setup (custom release keystore or auto-generated debug keystore)
if [ -n "$keystore" ]; then
    [ -f "$keystore" ] || { echo "build-apk.sh: keystore not found: $keystore" >&2; exit 1; }
    key_alias="${key_alias:-release}"
    ks_pass="${ks_pass:-android}"
    key_pass="${key_pass:-$ks_pass}"
else
    keystore="${ANDROID_DEBUG_KEYSTORE:-$HOME/.android/debug.keystore}"
    key_alias="${key_alias:-androiddebugkey}"
    ks_pass="${ks_pass:-android}"
    key_pass="${key_pass:-android}"
    if [ ! -f "$keystore" ]; then
        mkdir -p "$(dirname "$keystore")"
        keytool -genkeypair -v \
            -keystore "$keystore" \
            -storepass "$ks_pass" \
            -alias "$key_alias" \
            -keypass "$key_pass" \
            -keyalg RSA \
            -keysize 2048 \
            -validity 10000 \
            -dname "CN=Android Debug,O=Android,C=US" >/dev/null 2>&1
    fi
fi

# Sign and verify final APK
mkdir -p "$(dirname "$out")"
"$apksigner" sign \
    --ks "$keystore" \
    --ks-key-alias "$key_alias" \
    --ks-pass "pass:${ks_pass}" \
    --key-pass "pass:${key_pass}" \
    --out "$out" \
    "$tmp/aligned.apk"

"$apksigner" verify "$out"
echo "build-apk.sh: built signed APK -> $out"
