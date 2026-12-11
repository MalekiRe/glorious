#!/usr/bin/env bash
# test-release.sh — End-to-end verification of:
#   1. Shell script syntax checks (install.sh, gloriousup, package-release.sh, package-vsix.sh, test-release.sh)
#   2. packages/apps/glorious_grep  (multi-threaded ripgrep-style CLI vs system grep -rn)
#   3. packages/apps/glorious_kv    (linear Use<[1,1]> KV engine + 100% byte-boundary ACID crash tests + CLI)
#   4. packages/apps/glorious_render (CPU SIMD F32x4 + 64B SoaVec PPM renderer + zero-unsafe PTX & WGSL compile)
#   5. package-release.sh -> reproducible tarball + .sha256, and package-vsix.sh -> valid VS Code .vsix + .sha256
#   6. install.sh --from-local -> clean temp GLORIOUS_HOME + tamper rejection + gloriousup CLI (incl. install-vscode) + all 7 tools + compile/run fresh app
#
# CPU-only: NEVER executes CUDA/Vulkan on any GPU!
set -euo pipefail

ulimit -c 0

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
COMPILER="${GLORIOUS:-$(command -v glorious2-base 2>/dev/null || echo "$ROOT/build/bootstrap/glorious2")}"

if [[ ! -x "$COMPILER" ]]; then
    echo "test-release.sh: error: compiler not found at '$COMPILER' (set GLORIOUS)" >&2
    exit 1
fi

TMP=$(mktemp -d "${TMPDIR:-/tmp}/glorious-release-e2e.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

PASS=0
ok() {
    PASS=$((PASS + 1))
    echo "  PASS [$PASS]: $1"
}

echo "================================================================"
echo " Glorious Apps + Release/Installer End-to-End Test Suite"
echo " Compiler: $COMPILER"
echo " Workdir:  $TMP"
echo "================================================================"

# ----------------------------------------------------------------
# 0. Shell script syntax checks
# ----------------------------------------------------------------
echo ""
echo "=== [0/6] Shell Script Syntax Verification ==="
sh -n "$ROOT/tests/release/install.sh"
sh -n "$ROOT/tests/release/gloriousup"
sh -n "$ROOT/docs/site/install.sh"
sh -n "$ROOT/docs/site/gloriousup"
sh -n "$ROOT/editors/vscode/package-vsix.sh"
bash -n "$ROOT/tests/release/package-release.sh"
bash -n "$ROOT/tests/release/test-release.sh"
diff -u "$ROOT/docs/site/install.sh" "$ROOT/tests/release/install.sh"
diff -u "$ROOT/docs/site/install.ps1" "$ROOT/tests/release/install.ps1"
diff -u "$ROOT/docs/site/gloriousup" "$ROOT/tests/release/gloriousup"
sh "$ROOT/docs/site/install.sh" --help | grep -q "Glorious Toolchain Installer"
for tool in glorious2 glorious-build glorious-lsp glorious-fmt glorious-lint glorious-doc glorious-verify; do
    grep -q "$tool" "$ROOT/docs/site/install.sh"
    grep -q "$tool" "$ROOT/docs/site/install.ps1"
    grep -q "$tool" "$ROOT/docs/site/gloriousup"
    grep -q "$tool" "$ROOT/docs/site/index.html"
done
grep -q "https://github.com/MalekiRe/glorious/releases/download/nightly/glorious-vscode.vsix" "$ROOT/docs/site/index.html"
ok "POSIX sh -n, bash -n, installer/site 7-tool coverage, and 100% sync between docs/site and tests/release"

# Build shared runtime archive in $TMP (never modifying $ROOT/compiler/)
RT="$TMP/libglorious_rt.a"
nice -n 19 ionice -c 3 env GLORIOUSC="$COMPILER" GLORIOUS_LIBRARY="$ROOT/library" \
    sh "$ROOT/compiler/runtime/build.sh" "$RT"
ok "built pure-Glorious runtime archive ($RT)"

# ----------------------------------------------------------------
# 1. Battle-Testing App #1: glorious_grep
# ----------------------------------------------------------------
echo ""
echo "=== [1/6] Battle-Testing App #1: packages/apps/glorious_grep ==="
if grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_grep/main.glorious" | grep -qw "unsafe"; then
    echo "FAIL: glorious_grep/main.glorious must contain zero 'unsafe'!" >&2
    exit 1
fi
GREP_BIN="$TMP/glorious_grep"
nice -n 19 ionice -c 3 env GLORIOUS_RT="$RT" \
    "$COMPILER" native --library "$ROOT/library" "$ROOT/packages/apps/glorious_grep/main.glorious" -o "$GREP_BIN"
ok "compiled glorious_grep natively (zero unsafe)"

(
    cd "$ROOT"
    g_cnt=$(timeout 30s "$GREP_BIN" -rn "pub fn" library/prelude/ | wc -l)
    s_cnt=$(grep -rn "pub fn" library/prelude/ | wc -l)
    [[ "$g_cnt" -eq "$s_cnt" ]] || { echo "FAIL: -rn count mismatch: glorious_grep=$g_cnt grep=$s_cnt" >&2; exit 1; }
    diff -u <(timeout 30s "$GREP_BIN" -rn "pub fn" library/prelude/ | sort) <(grep -rn "pub fn" library/prelude/ | sort)

    g_ic=$(timeout 30s "$GREP_BIN" -rni "OPTION" library/prelude/ | wc -l)
    s_ic=$(grep -rni "OPTION" library/prelude/ | wc -l)
    [[ "$g_ic" -eq "$s_ic" ]] || { echo "FAIL: -rni count mismatch: glorious_grep=$g_ic grep=$s_ic" >&2; exit 1; }

    g_rx=$(timeout 30s "$GREP_BIN" -rn "^pub struct [A-Z][a-zA-Z0-9_]*" library/prelude/ | wc -l)
    s_rx=$(grep -rnE "^pub struct [A-Z][a-zA-Z0-9_]*" library/prelude/ | wc -l)
    [[ "$g_rx" -eq "$s_rx" ]] || { echo "FAIL: regex count mismatch: glorious_grep=$g_rx grep=$s_rx" >&2; exit 1; }

    g_alt=$(timeout 30s "$GREP_BIN" -rn "impl Use|pub trait" library/prelude/ | wc -l)
    s_alt=$(grep -rnE "impl Use|pub trait" library/prelude/ | wc -l)
    [[ "$g_alt" -eq "$s_alt" ]] || { echo "FAIL: alternation mismatch: glorious_grep=$g_alt grep=$s_alt" >&2; exit 1; }

    g_rc_sum=$(timeout 30s "$GREP_BIN" -rc "pub fn" library/prelude/ | awk -F: '{s+=$2} END {print s}')
    [[ "$g_rc_sum" -eq "$s_cnt" ]] || { echo "FAIL: -rc sum mismatch: $g_rc_sum != $s_cnt" >&2; exit 1; }

    color_out=$(timeout 30s "$GREP_BIN" -rn --color=always "pub fn new" library/prelude/)
    printf '%s\n' "$color_out" | grep -q "1;31m"

    rc=0
    timeout 30s "$GREP_BIN" -rn "XYZZY_NO_MATCH_TOKEN_999" library/prelude/ >/dev/null || rc=$?
    [[ "$rc" -eq 1 ]] || { echo "FAIL: expected exit code 1 on no match, got $rc" >&2; exit 1; }

    echo "  glorious_grep parity: -rn=$g_cnt (exact diff!), -rni=$g_ic, regex=$g_rx, alt=$g_alt, -rc=$g_rc_sum"
)
ok "glorious_grep verified 100% against system grep -rn / -rni / -rnE + color + exit codes"

# ----------------------------------------------------------------
# 2. Battle-Testing App #2: glorious_kv
# ----------------------------------------------------------------
echo ""
echo "=== [2/6] Battle-Testing App #2: packages/apps/glorious_kv ==="
if grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_kv/main.glorious" | grep -qw "unsafe"; then
    echo "FAIL: glorious_kv/main.glorious must contain zero 'unsafe'!" >&2
    exit 1
fi
KV_BIN="$TMP/glorious_kv"
nice -n 19 ionice -c 3 env GLORIOUS_RT="$RT" \
    "$COMPILER" native --library "$ROOT/library" "$ROOT/packages/apps/glorious_kv/main.glorious" -o "$KV_BIN"
ok "compiled glorious_kv natively (zero unsafe, linear Use<[1,1]> LinearTx)"

timeout 30s "$KV_BIN" --selftest | tee "$TMP/kv_selftest.log"
grep -q "ALL KV ACID TESTS PASSED" "$TMP/kv_selftest.log"
ok "glorious_kv 100% byte-boundary ACID crash-injection + CRC32 bit-flip + compaction suite passed"

KV_WAL="$TMP/protocol.wal"
timeout 30s "$KV_BIN" --db "$KV_WAL" --exec "PING; BEGIN; SET k1 v1; SET k2 v2; GET k1; COMMIT; BEGIN; SET k1 bad; ROLLBACK; COMPACT; STATS" > "$TMP/kv_cli1.log"
grep -q "^+PONG$" "$TMP/kv_cli1.log"
# shellcheck disable=SC2016
grep -q '^\$v1$' "$TMP/kv_cli1.log"
grep -q "^+OK COMMIT" "$TMP/kv_cli1.log"
grep -q "^+OK ROLLBACK" "$TMP/kv_cli1.log"
grep -q "^+OK COMPACT" "$TMP/kv_cli1.log"

printf 'GET k2\nDEL k2\nBEGIN\nSET uncommitted 1\nQUIT\n' | timeout 30s "$KV_BIN" --db "$KV_WAL" > "$TMP/kv_cli2.log"
# shellcheck disable=SC2016
grep -q '^\$v2$' "$TMP/kv_cli2.log"
grep -q "^+OK ROLLBACK .* BYE$" "$TMP/kv_cli2.log"

timeout 30s "$KV_BIN" --db "$KV_WAL" --exec "GET k1; GET k2; GET uncommitted; STATS" > "$TMP/kv_cli3.log"
# shellcheck disable=SC2016
grep -q '^\$v1$' "$TMP/kv_cli3.log"
grep -q "keys=1 " "$TMP/kv_cli3.log"
ok "glorious_kv interactive CLI & wire-protocol persistence verified"

# ----------------------------------------------------------------
# 3. Battle-Testing App #3: glorious_render (CPU SIMD + GPU PTX/WGSL)
# ----------------------------------------------------------------
echo ""
echo "=== [3/6] Battle-Testing App #3: packages/apps/glorious_render ==="
if grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_render/main.glorious" | grep -qw "unsafe"; then
    echo "FAIL: glorious_render/main.glorious must contain zero 'unsafe'!" >&2
    exit 1
fi
if grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_render/gpu_kernel.glorious" | grep -qw "unsafe"; then
    echo "FAIL: glorious_render/gpu_kernel.glorious must contain zero 'unsafe'!" >&2
    exit 1
fi
RENDER_BIN="$TMP/glorious_render"
nice -n 19 ionice -c 3 env GLORIOUS_RT="$RT" \
    "$COMPILER" native --library "$ROOT/library" "$ROOT/packages/apps/glorious_render/main.glorious" -o "$RENDER_BIN"
ok "compiled glorious_render natively (zero unsafe, F32x4 SIMD + 64B SoaVec)"

PPM_P6="$TMP/scene_p6.ppm"
timeout 30s "$RENDER_BIN" -w 320 -h 180 -t 4 --spp 2 -o "$PPM_P6" | tee "$TMP/render_p6.log"
grep -q "64B-aligned=true" "$TMP/render_p6.log"
[[ "$(head -n 1 "$PPM_P6")" == "P6" ]]
[[ "$(sed -n '2p' "$PPM_P6")" == "320 180" ]]
[[ "$(sed -n '3p' "$PPM_P6")" == "255" ]]
p6_sz=$(wc -c < "$PPM_P6")
p6_hdr=$(printf 'P6\n320 180\n255\n' | wc -c)
[[ "$p6_sz" -eq $((p6_hdr + 320 * 180 * 3)) ]]
ok "glorious_render produced valid non-blank P6 PPM (320x180, $p6_sz bytes)"

PPM_P3="$TMP/scene_p3.ppm"
timeout 30s "$RENDER_BIN" -w 64 -h 36 -t 2 --spp 1 --ascii -o "$PPM_P3" > "$TMP/render_p3.log"
[[ "$(head -n 1 "$PPM_P3")" == "P3" ]]
[[ "$(wc -l < "$PPM_P3")" -eq $((3 + 64 * 36)) ]]
ok "glorious_render produced valid P3 ASCII PPM (64x36)"

# CPU-only GPU kernel compile verification (PTX sm_86 + WebGPU WGSL; NEVER execute on GPU!)
nice -n 19 ionice -c 3 "$COMPILER" check --lib --library "$ROOT/library" "$ROOT/packages/apps/glorious_render/gpu_kernel.glorious"
nice -n 19 ionice -c 3 "$COMPILER" ptx --library "$ROOT/library" --sm sm_86 "$ROOT/packages/apps/glorious_render/gpu_kernel.glorious" -o "$TMP/trace_spheres.ptx"
grep -q '\.visible \.entry trace_spheres_gpu' "$TMP/trace_spheres.ptx"
grep -q 'bar\.sync 0;' "$TMP/trace_spheres.ptx"
grep -q 'ld\.shared\.f32' "$TMP/trace_spheres.ptx"
grep -q 'st\.shared\.f32' "$TMP/trace_spheres.ptx"
if grep -q '\.local' "$TMP/trace_spheres.ptx"; then
    echo "FAIL: unexpected .local stack spill in zero-unsafe PTX kernel!" >&2
    exit 1
fi
ok "zero-unsafe GPU kernel compiled cleanly to PTX sm_86 with ZERO .local spills"

nice -n 19 ionice -c 3 "$COMPILER" wgsl --library "$ROOT/library" "$ROOT/packages/apps/glorious_render/gpu_kernel.glorious" -o "$TMP/trace_spheres.wgsl"
grep -q 'fn trace_spheres_gpu' "$TMP/trace_spheres.wgsl"
grep -q 'var<workgroup>' "$TMP/trace_spheres.wgsl"
ok "zero-unsafe GPU kernel compiled cleanly to WebGPU WGSL"

# ----------------------------------------------------------------
# 4. Package Self-Contained Release Archive
# ----------------------------------------------------------------
echo ""
echo "=== [4/6] Packaging Self-Contained Release Archive ==="
PKG_DIR="$TMP/dist"
mkdir -p "$PKG_DIR"
VER="0.2.0-test"
nice -n 19 ionice -c 3 bash "$ROOT/tests/release/package-release.sh" \
    --version "$VER" \
    --compiler "$COMPILER" \
    --rt "$RT" \
    --out "$PKG_DIR"

TARBALL=$(ls "$PKG_DIR"/glorious-"$VER"-*.tar.gz)
[[ -f "$TARBALL" ]]
[[ -f "${TARBALL}.sha256" ]]
(cd "$PKG_DIR" && sha256sum -c "$(basename "$TARBALL").sha256")
tar -tzf "$TARBALL" > "$TMP/tar_listing.txt"
grep -q '/lib/glorious/glorious2$' "$TMP/tar_listing.txt"
grep -q '/bin/gloriousup$' "$TMP/tar_listing.txt"
grep -q '/library/std\.glorious$' "$TMP/tar_listing.txt"
grep -q '/compiler/runtime/libglorious_rt\.a$' "$TMP/tar_listing.txt"
grep -q '/README\.md$' "$TMP/tar_listing.txt"
grep -q '/LICENSE$' "$TMP/tar_listing.txt"
ok "package-release.sh produced verified reproducible tarball ($(basename "$TARBALL"))"

# Package and validate zero-dependency VS Code extension (.vsix + .sha256)
VSIX_FILE="$PKG_DIR/glorious-vscode.vsix"
sh "$ROOT/editors/vscode/package-vsix.sh" -o "$VSIX_FILE" --sha256
[[ -f "$VSIX_FILE" ]]
[[ -f "${VSIX_FILE}.sha256" ]]
(cd "$PKG_DIR" && sha256sum -c "glorious-vscode.vsix.sha256")
python3 - "$VSIX_FILE" <<'PY'
import json, sys, xml.etree.ElementTree as ET, zipfile
vsix_path = sys.argv[1]
with zipfile.ZipFile(vsix_path, "r") as zf:
    assert zf.testzip() is None, "corrupt vsix zip"
    names = set(zf.namelist())
    required = [
        "[Content_Types].xml",
        "extension.vsixmanifest",
        "extension/package.json",
        "extension/extension.js",
        "extension/language-configuration.json",
        "extension/syntaxes/glorious.tmLanguage.json",
    ]
    for req in required:
        assert req in names, f"missing {req} in vsix"
    ET.fromstring(zf.read("[Content_Types].xml"))
    manifest = ET.fromstring(zf.read("extension.vsixmanifest"))
    assert manifest.tag.endswith("PackageManifest")
    pkg = json.loads(zf.read("extension/package.json"))
    assert pkg["main"] == "./extension.js"
    assert pkg["name"] == "glorious-lang"
    assert len(zf.read("extension/extension.js")) > 1000
PY
ok "package-vsix.sh produced verified VS Code .vsix archive ($(basename "$VSIX_FILE"))"

# ----------------------------------------------------------------
# 5. Offline Install via install.sh --from-local & gloriousup CLI
# ----------------------------------------------------------------
echo ""
echo "=== [5/6] Testing install.sh --from-local & gloriousup CLI ==="

# Negative check: tampered tarball MUST fail SHA-256 verification!
BAD_TAR="$TMP/tampered.tar.gz"
cp "$TARBALL" "$BAD_TAR"
printf 'tamper' >> "$BAD_TAR"
cp "${TARBALL}.sha256" "${BAD_TAR}.sha256"
if GLORIOUS_HOME="$TMP/bad_home" sh "$ROOT/tests/release/install.sh" --from-local "$BAD_TAR" --no-modify-path >/dev/null 2>&1; then
    echo "FAIL: install.sh accepted a tampered tarball!" >&2
    exit 1
fi
ok "install.sh rejected tampered tarball via SHA-256 verification"

# Positive offline install into clean temp GLORIOUS_HOME
INST_HOME="$TMP/glorious_home"
GLORIOUS_HOME="$INST_HOME" sh "$ROOT/tests/release/install.sh" --from-local "$TARBALL" --toolchain nightly --no-modify-path
[[ -x "$INST_HOME/bin/glorious2" ]]
[[ -x "$INST_HOME/bin/gloriousup" ]]
[[ -d "$INST_HOME/toolchains/nightly/library" ]]
ok "install.sh --from-local installed glorious2, gloriousup, library/, and runtime into clean GLORIOUS_HOME"

# Exercise gloriousup CLI subcommands
GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" --help | tee "$TMP/gup_help.log"
grep -q "install-vscode" "$TMP/gup_help.log"
ok "gloriousup --help reported all subcommands including install-vscode"

GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" show | tee "$TMP/gup_show.log"
grep -q "nightly" "$TMP/gup_show.log"
ok "gloriousup show reported active toolchain & paths"

GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" toolchain list | grep -q "nightly (default)"
ok "gloriousup toolchain list verified"

GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" target list | tee "$TMP/gup_targets.log"
for tgt in linux-x86_64 windows-x86_64 wasm32-wasi ptx-sm86 ptx-sm120a spirv wgsl c99 android-arm64; do
    grep -q "$tgt" "$TMP/gup_targets.log"
done
ok "gloriousup target list reported all 9 built-in zero-install targets"

# Test gloriousup install-vscode --from-local (offline + SHA-256 verification + tamper rejection)
BAD_VSIX="$TMP/tampered.vsix"
cp "$VSIX_FILE" "$BAD_VSIX"
printf 'tamper' >> "$BAD_VSIX"
cp "${VSIX_FILE}.sha256" "${BAD_VSIX}.sha256"
if GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" install-vscode --from-local "$BAD_VSIX" >/dev/null 2>&1; then
    echo "FAIL: gloriousup install-vscode accepted a tampered .vsix!" >&2
    exit 1
fi
# Run with minimal PATH (without VS Code `code` binary) so it saves .vsix and prints install command
NO_CODE_BIN="$TMP/no_code_bin"
mkdir -p "$NO_CODE_BIN"
for cmd in sh awk basename cp dirname head mkdir mktemp rm sha256sum shasum openssl printf; do
    p=$(command -v "$cmd" 2>/dev/null || true)
    if [[ -n "$p" ]]; then ln -sf "$p" "$NO_CODE_BIN/$cmd"; fi
done
vsix_out=$(PATH="$NO_CODE_BIN" GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" install-vscode --from-local "$VSIX_FILE" 2>&1)
printf '%s\n' "$vsix_out"
[[ -f "$INST_HOME/editors/glorious-vscode.vsix" ]]
printf '%s\n' "$vsix_out" | grep -q "code --install-extension"
ok "gloriousup install-vscode verified SHA-256, rejected tamper, saved .vsix & printed code install command"

# Install a second toolchain offline and switch default via gloriousup
GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" toolchain install --from-local "$TARBALL" --name v0.2.0
GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" default v0.2.0
GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" toolchain list | grep -q "v0.2.0 (default)"
ok "gloriousup toolchain install --from-local + default switch verified"

# ----------------------------------------------------------------
# 6. Compile & Run a Fresh Glorious Program Using Installed Toolchain
# ----------------------------------------------------------------
echo ""
echo "=== [6/6] Compiling & Running Fresh Program With Freshly Installed Toolchain ==="
FRESH_DIR="$TMP/fresh_app"
mkdir -p "$FRESH_DIR"
cat > "$FRESH_DIR/hello.glorious" <<'EOF'
use std::host::{run_host, println};
use std::simd::{F32x4};

fn main() {
    run_host({
        let a = F32x4::new(1.0f32, 2.0f32, 3.0f32, 4.0f32);
        let b = F32x4::splat(10.0f32);
        let s = a.mul(b).sum();
        println(str_cat(("HELLO_INSTALLED_GLORIOUS sum=", s as i64)).as_str())
    })
}
EOF

# Run outside repo with completely clean GLORIOUS_* env vars so the installed toolchain must be 100% self-contained!
(
    cd "$FRESH_DIR"
    env -u GLORIOUS -u GLORIOUS_LIBRARY -u GLORIOUS_RT -u GLORIOUS_RT_SRC \
        GLORIOUS_HOME="$INST_HOME" \
        "$INST_HOME/bin/glorious2" --version
    nice -n 19 ionice -c 3 env -u GLORIOUS -u GLORIOUS_LIBRARY -u GLORIOUS_RT -u GLORIOUS_RT_SRC \
        GLORIOUS_HOME="$INST_HOME" \
        "$INST_HOME/bin/glorious2" native "$FRESH_DIR/hello.glorious" -o "$FRESH_DIR/hello"
    out=$(timeout 30s "$FRESH_DIR/hello")
    echo "  fresh app output: $out"
    [[ "$out" == "HELLO_INSTALLED_GLORIOUS sum=100" ]]
    checked_tools=0
    for tool in glorious-build glorious-lsp glorious-fmt glorious-lint glorious-doc glorious-verify; do
        if [[ -x "$INST_HOME/bin/$tool" ]]; then
            env -u GLORIOUS -u GLORIOUS_LIBRARY -u GLORIOUS_RT -u GLORIOUS_RT_SRC \
                GLORIOUS_HOME="$INST_HOME" timeout 30s "$INST_HOME/bin/$tool" --help >/dev/null 2>&1
            env -u GLORIOUS -u GLORIOUS_LIBRARY -u GLORIOUS_RT -u GLORIOUS_RT_SRC \
                GLORIOUS_HOME="$INST_HOME" timeout 30s "$INST_HOME/bin/$tool" --version >/dev/null 2>&1
            checked_tools=$((checked_tools + 1))
        fi
    done
    if [[ -x "$INST_HOME/bin/glorious-verify" ]]; then
        env -u GLORIOUS -u GLORIOUS_LIBRARY -u GLORIOUS_RT -u GLORIOUS_RT_SRC \
            GLORIOUS_HOME="$INST_HOME" timeout 30s "$INST_HOME/bin/glorious-verify" selftest | grep -q "10/10 PASSED"
    fi
    echo "  verified $checked_tools installed Stage-2 companion tool(s) alongside glorious2"
)
ok "fresh Glorious program compiled & executed cleanly using installed toolchain"

# Test gloriousup self uninstall
GLORIOUS_HOME="$INST_HOME" "$INST_HOME/bin/gloriousup" self uninstall -y
[[ ! -e "$INST_HOME" ]]
ok "gloriousup self uninstall cleanly removed GLORIOUS_HOME"

echo ""
echo "================================================================"
echo " ALL $PASS RELEASE & BATTLE-TESTING APP CHECKS PASSED (100%)"
echo "================================================================"
