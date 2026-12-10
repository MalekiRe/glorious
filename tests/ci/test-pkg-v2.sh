#!/bin/sh
# End-to-end CI verification suite for `glorious-build` / `glorious-pkg` v2:
#   1. Semver constraint resolution (`^1.2.3`, `~1.2.3`, `>=1.0.0, <2.0.0`, `=1.2.3`, `==1.2.0`)
#      + multi-constraint diamond intersection & irreconcilable conflict rejection
#   2. Deterministic `Glorious.lock` generation + `--locked` / `--frozen` drift rejection
#   3. Multi-member `[workspace]` topological dependency ordering + shared target cache + cycle rejection
#   4. One-command cross-target builds (`--target wasm`, `--target linux-x64`, `--target win64`, `--target android-arm64`)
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

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-pkg-v2-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export XDG_CACHE_HOME="$tmp/cache"
export GLORIOUS_CACHE_DIR="$tmp/cache"
export GLORIOUS_LIBRARY="$root/library"
export GLORIOUS="$g2"
export GLORIOUS_HOME="$tmp/home"
export GLORIOUS_REGISTRY="$tmp/home/registry"
mkdir -p "$tmp/cache" "$GLORIOUS_HOME" "$GLORIOUS_REGISTRY"

# Locate or build libglorious_rt.a into $tmp without touching compiler/runtime/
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

out="$tmp/out"
err="$tmp/err"
B="$tmp/glorious-build"

gb() {
    d=$1
    shift
    set +e
    (cd "$d" && timeout 30s "$B" "$@") > "$out" 2> "$err"
    rc=$?
    set -e
}

echo "=== glorious-pkg v2 end-to-end test suite ==="

# ------------------------------------------------------------------ 0. Build glorious-build
if nice -n 19 ionice -c 3 "$g2" native "$root/packages/tools/build/build.glorious" -o "$B" > "$tmp/build.log" 2>&1; then
    ok "00_build_glorious_build"
else
    bad "00_build_glorious_build" "compile failed: $(cat "$tmp/build.log")"
    exit 1
fi

# ------------------------------------------------------------------ 1. Semver Constraint Resolution + Diamond Intersection
SV="$tmp/semver"
mkdir -p "$SV/core_pkg/src"

publish_core() {
    ver=$1
    cat > "$SV/core_pkg/Glorious.toml" <<EOF
[package]
name = "corelib"
version = "$ver"
entry = "src/lib.glorious"
EOF
    cat > "$SV/core_pkg/src/lib.glorious" <<EOF
pub fn core_ver() -> &'static str { "$ver" }
EOF
    gb "$SV/core_pkg" publish
    [ "$rc" -eq 0 ]
}

all_pub=1
for v in 1.0.0 1.2.0 1.2.3 1.2.9 1.5.0 2.0.0; do
    publish_core "$v" || all_pub=0
done
if [ "$all_pub" -eq 1 ]; then
    ok "1a_publish_semver_matrix"
else
    bad "1a_publish_semver_matrix" "failed publishing versions: $(cat "$err")"
fi

check_semver_req() {
    tname=$1
    req=$2
    want_ver=$3
    appdir="$SV/app_$tname"
    mkdir -p "$appdir/src"
    cat > "$appdir/Glorious.toml" <<EOF
[package]
name = "app"
version = "0.1.0"

[dependencies]
corelib = "$req"
EOF
    cat > "$appdir/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() {
    run_host({ println(corelib::core_ver()) })
}
EOF
    gb "$appdir" run
    if [ "$rc" -eq 0 ] && [ "$(cat "$out")" = "$want_ver" ]; then
        ok "1b_semver_$tname"
    else
        bad "1b_semver_$tname" "req=[$req] want=[$want_ver] rc=$rc out=[$(cat "$out")] err=[$(cat "$err")]"
    fi
}

check_semver_req "caret" "^1.2.3" "1.5.0"
check_semver_req "tilde" "~1.2.3" "1.2.9"
check_semver_req "range_lt2" ">=1.0.0, <2.0.0" "1.5.0"
check_semver_req "range_lt13" ">=1.0.0, <1.3.0" "1.2.9"
check_semver_req "exact_eq" "=1.2.3" "1.2.3"
check_semver_req "exact_eqeq" "==1.2.0" "1.2.0"

# Diamond multi-constraint intersection:
# left_mod needs corelib ^1.0.0 (allows up to 1.5.0),
# right_mod needs corelib >=1.0.0, <1.3.0 (allows up to 1.2.9).
# Solver MUST intersect both constraints and resolve corelib = 1.2.9!
mkdir -p "$SV/left_mod/src" "$SV/right_mod/src" "$SV/diamond_app/src"

cat > "$SV/left_mod/Glorious.toml" <<'EOF'
[package]
name = "left_mod"
version = "1.0.0"
entry = "src/lib.glorious"

[dependencies]
corelib = "^1.0.0"
EOF
cat > "$SV/left_mod/src/lib.glorious" <<'EOF'
pub fn left_ver() -> &'static str { corelib::core_ver() }
EOF
gb "$SV/left_mod" publish

cat > "$SV/right_mod/Glorious.toml" <<'EOF'
[package]
name = "right_mod"
version = "1.0.0"
entry = "src/lib.glorious"

[dependencies]
corelib = ">=1.0.0, <1.3.0"
EOF
cat > "$SV/right_mod/src/lib.glorious" <<'EOF'
pub fn right_ver() -> &'static str { corelib::core_ver() }
EOF
gb "$SV/right_mod" publish

cat > "$SV/diamond_app/Glorious.toml" <<'EOF'
[package]
name = "diamond_app"
version = "0.1.0"

[dependencies]
left_mod = "^1.0.0"
right_mod = "^1.0.0"
EOF
cat > "$SV/diamond_app/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() {
    run_host({
        println(str_cat((left_mod::left_ver(), "|", right_mod::right_ver())).as_str())
    })
}
EOF

gb "$SV/diamond_app" run
if [ "$rc" -eq 0 ] && [ "$(cat "$out")" = "1.2.9|1.2.9" ] && grep -Fq 'version = "1.2.9"' "$SV/diamond_app/Glorious.lock"; then
    ok "1c_diamond_semver_intersection"
else
    bad "1c_diamond_semver_intersection" "rc=$rc out=[$(cat "$out")] err=[$(cat "$err")]"
fi

# Irreconcilable constraints (^1.0.0 vs ^2.0.0) MUST be rejected cleanly
mkdir -p "$SV/bad_right/src" "$SV/conflict_app/src"
cat > "$SV/bad_right/Glorious.toml" <<'EOF'
[package]
name = "bad_right"
version = "1.0.0"
entry = "src/lib.glorious"

[dependencies]
corelib = "^2.0.0"
EOF
cat > "$SV/bad_right/src/lib.glorious" <<'EOF'
pub fn v() -> &'static str { corelib::core_ver() }
EOF
gb "$SV/bad_right" publish

cat > "$SV/conflict_app/Glorious.toml" <<'EOF'
[package]
name = "conflict_app"
version = "0.1.0"

[dependencies]
left_mod = "^1.0.0"
bad_right = "^1.0.0"
EOF
cat > "$SV/conflict_app/src/main.glorious" <<'EOF'
fn main() { () }
EOF
gb "$SV/conflict_app" build
if [ "$rc" -ne 0 ] && grep -Fq "needs \`corelib\` version \`^2.0.0\`" "$err"; then
    ok "1d_irreconcilable_semver_conflict_rejected"
else
    bad "1d_irreconcilable_semver_conflict_rejected" "rc=$rc err=[$(cat "$err")]"
fi

# ------------------------------------------------------------------ 2. Lockfile Determinism + --locked / --frozen Drift Rejection
LK="$SV/diamond_app"
cp "$LK/Glorious.lock" "$tmp/lock_a"
rm -rf "$LK/target" "$LK/Glorious.lock"
gb "$LK" build
cp "$LK/Glorious.lock" "$tmp/lock_b"
if [ "$rc" -eq 0 ] && cmp -s "$tmp/lock_a" "$tmp/lock_b"; then
    ok "2a_lockfile_deterministic_across_clean_builds"
else
    bad "2a_lockfile_deterministic_across_clean_builds" "lockfiles differed across clean builds"
fi

# Publish newer 1.2.10 in registry -> --locked and --frozen MUST stay pinned to 1.2.9 and succeed!
publish_core "1.2.10"
gb "$LK" build --locked
rc_locked=$rc
gb "$LK" build --frozen
rc_frozen=$rc
if [ "$rc_locked" -eq 0 ] && [ "$rc_frozen" -eq 0 ] && cmp -s "$tmp/lock_a" "$LK/Glorious.lock"; then
    ok "2b_locked_and_frozen_accept_up_to_date_lock"
else
    bad "2b_locked_and_frozen_accept_up_to_date_lock" "rc_locked=$rc_locked rc_frozen=$rc_frozen err=[$(cat "$err")]"
fi

# Mutate manifest -> --locked and --frozen MUST reject drift without modifying Glorious.lock!
sed -i 's/version = "0.1.0"/version = "0.2.0"/' "$LK/Glorious.toml"
gb "$LK" build --locked
if [ "$rc" -ne 0 ] && grep -Fq "Glorious.lock is out of date" "$err" && cmp -s "$tmp/lock_a" "$LK/Glorious.lock"; then
    ok "2c_locked_rejects_manifest_drift"
else
    bad "2c_locked_rejects_manifest_drift" "rc=$rc err=[$(cat "$err")]"
fi

gb "$LK" check --frozen
if [ "$rc" -ne 0 ] && grep -Fq "Glorious.lock is out of date" "$err" && cmp -s "$tmp/lock_a" "$LK/Glorious.lock"; then
    ok "2d_frozen_rejects_manifest_drift"
else
    bad "2d_frozen_rejects_manifest_drift" "rc=$rc err=[$(cat "$err")]"
fi

# Missing Glorious.lock -> --locked MUST fail cleanly
rm -f "$LK/Glorious.lock"
gb "$LK" build --locked
if [ "$rc" -ne 0 ] && grep -Fq "Glorious.lock is missing" "$err"; then
    ok "2e_locked_rejects_missing_lockfile"
else
    bad "2e_locked_rejects_missing_lockfile" "rc=$rc err=[$(cat "$err")]"
fi

# ------------------------------------------------------------------ 3. Multi-Member Workspace: Topological Order + Shared Target Cache
WS="$tmp/workspace_topo"
mkdir -p "$WS/base_core/src" "$WS/base_core/tests" \
         "$WS/mid_util/src" "$WS/mid_util/tests" \
         "$WS/app_cli/src" "$WS/app_cli/tests" \
         "$WS/tool_cli/src"

# Intentionally list members in REVERSE dependency order to prove topological sort!
cat > "$WS/Glorious.toml" <<'EOF'
[workspace]
members = ["app_cli", "tool_cli", "mid_util", "base_core"]
EOF

cat > "$WS/base_core/Glorious.toml" <<'EOF'
[package]
name = "base_core"
version = "0.1.0"
entry = "src/lib.glorious"
EOF
cat > "$WS/base_core/src/lib.glorious" <<'EOF'
pub fn base_val() -> i64 { 100 }
EOF
cat > "$WS/base_core/tests/t_base.glorious" <<'EOF'
use std::host::{run_host, exit};
fn main() { run_host({ if(base_core::base_val() == 100) { exit(0i32) } else { exit(1i32) } }) }
EOF

cat > "$WS/mid_util/Glorious.toml" <<'EOF'
[package]
name = "mid_util"
version = "0.1.0"
entry = "src/lib.glorious"

[dependencies]
base_core = { path = "../base_core" }
EOF
cat > "$WS/mid_util/src/lib.glorious" <<'EOF'
pub fn mid_val() -> i64 { base_core::base_val() + 23 }
EOF
cat > "$WS/mid_util/tests/t_mid.glorious" <<'EOF'
use std::host::{run_host, exit};
fn main() { run_host({ if(mid_util::mid_val() == 123) { exit(0i32) } else { exit(1i32) } }) }
EOF

cat > "$WS/app_cli/Glorious.toml" <<'EOF'
[package]
name = "app_cli"
version = "0.1.0"

[dependencies]
mid_util = { path = "../mid_util" }
EOF
cat > "$WS/app_cli/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() {
    run_host({ println(str_cat(("app:", mid_util::mid_val() + 4)).as_str()) })
}
EOF
cat > "$WS/app_cli/tests/t_app.glorious" <<'EOF'
use std::host::{run_host, exit};
fn main() { run_host({ if(mid_util::mid_val() + 4 == 127) { exit(0i32) } else { exit(1i32) } }) }
EOF

cat > "$WS/tool_cli/Glorious.toml" <<'EOF'
[package]
name = "tool_cli"
version = "0.1.0"

[dependencies]
base_core = { path = "../base_core" }
EOF
cat > "$WS/tool_cli/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() {
    run_host({ println(str_cat(("tool:", base_core::base_val() * 2)).as_str()) })
}
EOF

# 3a. Workspace check runs in topological order: base_core -> mid_util & tool_cli -> app_cli
gb "$WS" check
l_base=$(grep -n "Checking base_core v0.1.0" "$err" | head -n 1 | cut -d: -f1 || echo 0)
l_mid=$(grep -n "Checking mid_util v0.1.0" "$err" | head -n 1 | cut -d: -f1 || echo 0)
l_app=$(grep -n "Checking app_cli v0.1.0" "$err" | head -n 1 | cut -d: -f1 || echo 0)
if [ "$rc" -eq 0 ] && [ "$l_base" -gt 0 ] && [ "$l_mid" -gt "$l_base" ] && [ "$l_app" -gt "$l_mid" ]; then
    ok "3a_workspace_check_topological_order"
else
    bad "3a_workspace_check_topological_order" "rc=$rc lines=($l_base,$l_mid,$l_app) err=[$(cat "$err")]"
fi

# 3b. Workspace test runs all member tests in topological order
gb "$WS" test
t_base=$(grep -n "test base_core::t_base ... ok" "$out" | head -n 1 | cut -d: -f1 || echo 0)
t_mid=$(grep -n "test mid_util::t_mid ... ok" "$out" | head -n 1 | cut -d: -f1 || echo 0)
t_app=$(grep -n "test app_cli::t_app ... ok" "$out" | head -n 1 | cut -d: -f1 || echo 0)
if [ "$rc" -eq 0 ] && [ "$t_base" -gt 0 ] && [ "$t_mid" -gt "$t_base" ] && [ "$t_app" -gt "$t_mid" ]; then
    ok "3b_workspace_test_topological_order"
else
    bad "3b_workspace_test_topological_order" "rc=$rc lines=($t_base,$t_mid,$t_app) out=[$(cat "$out")] err=[$(cat "$err")]"
fi

# 3c. Workspace build produces both binaries in shared <ws>/target/bin/ and executes them
gb "$WS" build
if [ "$rc" -eq 0 ] && [ -x "$WS/target/bin/app_cli" ] && [ -x "$WS/target/bin/tool_cli" ]; then
    out_app=$(timeout 30s "$WS/target/bin/app_cli")
    out_tool=$(timeout 30s "$WS/target/bin/tool_cli")
    if [ "$out_app" = "app:127" ] && [ "$out_tool" = "tool:200" ]; then
        ok "3c_workspace_build_and_run_shared_target"
    else
        bad "3c_workspace_build_and_run_shared_target" "outputs app=[$out_app] tool=[$out_tool]"
    fi
else
    bad "3c_workspace_build_and_run_shared_target" "rc=$rc err=[$(cat "$err")]"
fi

# 3d. Building from INSIDE member dir automatically shares <ws>/target cache (Fresh hit, no local target/)
gb "$WS/app_cli" build
if [ "$rc" -eq 0 ] && grep -Fq "Fresh app_cli v0.1.0" "$err" && [ ! -d "$WS/app_cli/target" ]; then
    ok "3d_member_dir_shares_workspace_target_cache"
else
    bad "3d_member_dir_shares_workspace_target_cache" "rc=$rc local_target=$([ -d "$WS/app_cli/target" ] && echo yes || echo no) err=[$(cat "$err")]"
fi

# 3e. Workspace cycle detection
WSC="$tmp/workspace_cycle"
mkdir -p "$WSC/ca/src" "$WSC/cb/src"
cat > "$WSC/Glorious.toml" <<'EOF'
[workspace]
members = ["ca", "cb"]
EOF
cat > "$WSC/ca/Glorious.toml" <<'EOF'
[package]
name = "ca"
version = "0.1.0"
entry = "src/lib.glorious"
[dependencies]
cb = { path = "../cb" }
EOF
printf 'pub fn a() -> i64 { 1 }\n' > "$WSC/ca/src/lib.glorious"
cat > "$WSC/cb/Glorious.toml" <<'EOF'
[package]
name = "cb"
version = "0.1.0"
entry = "src/lib.glorious"
[dependencies]
ca = { path = "../ca" }
EOF
printf 'pub fn b() -> i64 { 2 }\n' > "$WSC/cb/src/lib.glorious"
gb "$WSC" check
if [ "$rc" -ne 0 ] && grep -Fq "dependency cycle" "$err"; then
    ok "3e_workspace_cycle_rejected"
else
    bad "3e_workspace_cycle_rejected" "rc=$rc err=[$(cat "$err")]"
fi

# ------------------------------------------------------------------ 4. One-Command Cross-Target Builds (--target wasm | linux-x64 | win64 | android-arm64)
XT="$tmp/xtarget"
mkdir -p "$XT/src"
cat > "$XT/Glorious.toml" <<'EOF'
[package]
name = "xapp"
version = "0.1.0"
EOF
cat > "$XT/src/main.glorious" <<'EOF'
fn sum_to(n: i64) -> i64 {
    let mut s = 0i64;
    let mut i = 1i64;
    while({ i <= n }) { s = s + i; i = i + 1i64 };
    s
}
fn main() { let _ = sum_to(10i64); () }
EOF

# 4a. --target wasm (shorthand alias -> wasm32-wasi) produces real valid WASM binary (\x00asm\x01\x00\x00\x00)
gb "$XT" build --target wasm
wasm_file="$XT/target/wasm32-wasi/debug/xapp.wasm"
if [ "$rc" -eq 0 ] && [ -f "$wasm_file" ]; then
    magic=$(od -An -tx1 -N 8 "$wasm_file" | tr -d ' \n')
    if [ "$magic" = "0061736d01000000" ]; then
        ok "4a_target_wasm_build_and_magic_header"
    else
        bad "4a_target_wasm_build_and_magic_header" "invalid wasm header hex=[$magic]"
    fi
else
    bad "4a_target_wasm_build_and_magic_header" "rc=$rc err=[$(cat "$err")]"
fi

# 4b. --target wasm --release produces release artifact
gb "$XT" build --target wasm --release
if [ "$rc" -eq 0 ] && [ -f "$XT/target/wasm32-wasi/release/xapp.wasm" ]; then
    ok "4b_target_wasm_release_build"
else
    bad "4b_target_wasm_release_build" "rc=$rc err=[$(cat "$err")]"
fi

# 4c. run --target wasm refuses host execution with clear message
gb "$XT" run --target wasm
if [ "$rc" -ne 0 ] && grep -Fq "cannot execute foreign target" "$err"; then
    ok "4c_target_wasm_run_host_guard"
else
    bad "4c_target_wasm_run_host_guard" "rc=$rc err=[$(cat "$err")]"
fi

# 4d. --target linux-x64 builds and executes native ELF64 binary
XL="$tmp/xlinux"
mkdir -p "$XL/src"
cat > "$XL/Glorious.toml" <<'EOF'
[package]
name = "xlinux"
version = "0.1.0"
EOF
cat > "$XL/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() { run_host({ println("linux-x64-ok") }) }
EOF
gb "$XL" run --target linux-x64
if [ "$rc" -eq 0 ] && [ "$(cat "$out")" = "linux-x64-ok" ] && [ -x "$XL/target/x86_64-linux-gnu/debug/xlinux" ]; then
    ok "4d_target_linux_x64_build_and_run"
else
    bad "4d_target_linux_x64_build_and_run" "rc=$rc out=[$(cat "$out")] err=[$(cat "$err")]"
fi

# 4e. Verify exact flag forwarding for --target win64 and --target android-arm64 to glorious2
cat > "$tmp/mock-glorious2.sh" <<'EOF'
#!/bin/sh
echo "MOCK_ARGS: $*" > "$MOCK_LOG"
out=""
prev=""
for a in "$@"; do
    if [ "$prev" = "-o" ]; then out="$a"; fi
    prev="$a"
done
if [ -n "$out" ]; then
    mkdir -p "$(dirname "$out")"
    printf 'stub' > "$out"
fi
EOF
chmod +x "$tmp/mock-glorious2.sh"

MOCK_LOG="$tmp/win64.log" GLORIOUS="$tmp/mock-glorious2.sh" gb "$XT" build --target win64
if [ "$rc" -eq 0 ] \
    && grep -Fq "native " "$tmp/win64.log" \
    && grep -Fq -- "--target x86_64-windows-gnu" "$tmp/win64.log" \
    && grep -Fq "target/x86_64-windows-gnu/debug/xapp.exe" "$tmp/win64.log" \
    && [ -f "$XT/target/x86_64-windows-gnu/debug/xapp.exe" ]; then
    ok "4e_target_win64_flag_forwarding"
else
    bad "4e_target_win64_flag_forwarding" "rc=$rc log=[$(cat "$tmp/win64.log" 2>/dev/null || true)] err=[$(cat "$err")]"
fi

MOCK_LOG="$tmp/android.log" GLORIOUS="$tmp/mock-glorious2.sh" gb "$XT" build --target android-arm64
if [ "$rc" -eq 0 ] \
    && grep -Fq "native " "$tmp/android.log" \
    && grep -Fq -- "--target aarch64-linux-android" "$tmp/android.log" \
    && grep -Fq -- "--shared" "$tmp/android.log" \
    && grep -Fq "target/aarch64-linux-android/debug/libxapp.so" "$tmp/android.log" \
    && [ -f "$XT/target/aarch64-linux-android/debug/libxapp.so" ]; then
    ok "4f_target_android_arm64_flag_forwarding"
else
    bad "4f_target_android_arm64_flag_forwarding" "rc=$rc log=[$(cat "$tmp/android.log" 2>/dev/null || true)] err=[$(cat "$err")]"
fi

echo "=== glorious-pkg v2 suite summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
