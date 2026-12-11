#!/bin/sh
# End-to-end CI test suite for native C/C++ builds, build.glorious pre-build
# scripts, git monorepo subdir + auto-discovery, glorious2 link-arg forwarding,
# and Windows POSIX-`env`-free compiler invocation.
set -eu

ulimit -c 0 2>/dev/null || true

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
if [ ! -x "$g2" ]; then
    echo "FAIL: glorious2 compiler not found at $g2" >&2
    exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-build-native-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export XDG_CACHE_HOME="$tmp/cache"
export GLORIOUS_LIBRARY="$root/library"
export GLORIOUS="$g2"
export GLORIOUS_HOME="$tmp/home"
export GLORIOUS_REGISTRY="$tmp/home/registry"
export SKIP_GPU=1
mkdir -p "$tmp/cache" "$GLORIOUS_HOME" "$GLORIOUS_REGISTRY"

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    rt="$GLORIOUS_RT"
elif [ -f "$root/build/bootstrap/libglorious_rt.a" ]; then
    rt="$root/build/bootstrap/libglorious_rt.a"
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

same() {
    if [ "$2" = "$3" ]; then
        ok "$1"
    else
        bad "$1" "expected '$2', got '$3'"
    fi
}

has() {
    if grep -qF -- "$3" "$2"; then
        ok "$1"
    else
        bad "$1" "missing '$3' in $2 ($(head -n 5 "$2" | tr '\n' ' '))"
    fi
}

lacks() {
    if grep -qF -- "$3" "$2"; then
        bad "$1" "unexpected '$3' in $2"
    else
        ok "$1"
    fi
}

out="$tmp/out"
err="$tmp/err"
B="${GLORIOUS_BUILD:-$tmp/glorious-build}"

gb() {
    d=$1
    shift
    set +e
    (cd "$d" && timeout 60s "$B" "$@") > "$out" 2> "$err"
    rc=$?
    set -e
}

echo "=== glorious-build native C/C++, build scripts & monorepo suite ==="

# ------------------------------------------------------------------ 0. Build glorious-build & check no POSIX `env`
if [ ! -x "$B" ]; then
    if nice -n 19 ionice -c 3 "$g2" native "$root/packages/tools/build/build.glorious" -o "$B" --cache-dir "$tmp/cache" > "$tmp/build.log" 2>&1; then
        ok "00_build_glorious_build"
    else
        bad "00_build_glorious_build" "compile failed: $(cat "$tmp/build.log")"
        exit 1
    fi
else
    ok "00_build_glorious_build"
fi

if grep -E 'run_process\s*\(\s*text\("env"\)|\(text\("env"\),' "$root/packages/tools/build/build.glorious"; then
    bad "00_no_posix_env_in_build_glorious" "found POSIX env process invocation in packages/tools/build/build.glorious"
else
    ok "00_no_posix_env_in_build_glorious"
fi

# Runtime proof: build a package with [profile.release] using a PATH that has NO `env` executable
NOENV="$tmp/no_env_test"
NOENV_BIN="$tmp/no_env_bin"
mkdir -p "$NOENV/src" "$NOENV_BIN"
for tool in clang clang++ ar ld.lld llvm-ar llvm-objcopy objcopy; do
    if p=$(command -v "$tool" 2>/dev/null); then
        ln -sf "$p" "$NOENV_BIN/$tool"
    fi
done
cat > "$NOENV/Glorious.toml" <<'EOF'
[package]
name = "no_env_app"
version = "0.1.0"

[profile.release]
opt = 2
EOF
cat > "$NOENV/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() { run_host({ println("no-env-ok") }) }
EOF
TIMEOUT_BIN=$(command -v timeout)
set +e
(cd "$NOENV" && PATH="$NOENV_BIN" "$TIMEOUT_BIN" 60s "$B" run --release) > "$out" 2> "$err"
rc=$?
set -e
same "00b_runtime_build_without_posix_env_exit" 0 "$rc"
same "00c_runtime_build_without_posix_env_output" "no-env-ok" "$(cat "$out")"

# ------------------------------------------------------------------ 1. Direct glorious2 native --link-arg / -L / -l & cache invalidation
L1="$tmp/direct_link"
mkdir -p "$L1/libs"
cat > "$L1/obj_a.c" <<'EOF'
#include <stdint.h>
int64_t direct_obj_val(void) { return 100; }
EOF
cat > "$L1/lib_b.c" <<'EOF'
#include <stdint.h>
int64_t direct_lib_val(int64_t x) { return x * 3 + 5; }
EOF
clang -c -O2 "$L1/obj_a.c" -o "$L1/obj_a.o"
clang -c -O2 "$L1/lib_b.c" -o "$L1/lib_b.o"
ar rcs "$L1/libs/libdirectb.a" "$L1/lib_b.o"
cat > "$L1/main.glorious" <<'EOF'
use std::host::{run_host, println};
extern "C" {
    fn direct_obj_val() -> i64;
    fn direct_lib_val(x: i64) -> i64;
}
fn main() {
    run_host({
        let v = unsafe { direct_obj_val() + direct_lib_val(10) };
        println(v.to_string().as_str())
    })
}
EOF
if nice -n 19 ionice -c 3 "$g2" native "$L1/main.glorious" -o "$L1/prog" \
    --cache-dir "$L1/gcache" --opt 2 --link-arg "$L1/obj_a.o" -L "$L1/libs" -l directb > "$L1/c1.log" 2>&1; then
    got=$(timeout 30s "$L1/prog")
    same "01a_direct_glorious2_link_arg_and_lib" "135" "$got"
else
    bad "01a_direct_glorious2_link_arg_and_lib" "compile failed: $(cat "$L1/c1.log")"
fi

# Rebuilding obj_a.o in place must invalidate glorious2's binary cache
cat > "$L1/obj_a.c" <<'EOF'
#include <stdint.h>
int64_t direct_obj_val(void) { return 200; }
EOF
clang -c -O2 "$L1/obj_a.c" -o "$L1/obj_a.o"
if nice -n 19 ionice -c 3 "$g2" native "$L1/main.glorious" -o "$L1/prog" \
    --cache-dir "$L1/gcache" --opt 2 --link-arg "$L1/obj_a.o" -L "$L1/libs" -l directb > "$L1/c2.log" 2>&1; then
    got=$(timeout 30s "$L1/prog")
    same "01b_direct_glorious2_link_arg_cache_invalidation" "235" "$got"
else
    bad "01b_direct_glorious2_link_arg_cache_invalidation" "compile failed: $(cat "$L1/c2.log")"
fi

# ------------------------------------------------------------------ 2. Declarative [native] + [target.linux.native] (.c & .cpp) + build/run/test/bench + caching
N1="$tmp/native_cpp"
mkdir -p "$N1/src" "$N1/native/include" "$N1/tests" "$N1/benches"
cat > "$N1/Glorious.toml" <<'EOF'
[package]
name = "native_demo"
version = "0.1.0"

[native]
sources = ["native/math_c.c", "native/vec_cpp.cpp"]
include-dirs = ["native/include"]
defines = ["C_SCALE=3"]
cflags = ["-Wall"]
cxxflags = ["-std=c++20", "-Wall"]
link-args = ["-Wl,--as-needed"]

[target.linux.native]
defines = ["LINUX_BONUS=7"]

[target.windows.native]
defines = ["LINUX_BONUS=999"]
links = ["nonexistent_win_only_lib"]
EOF
cat > "$N1/native/include/helper.h" <<'EOF'
#ifndef HELPER_H
#define HELPER_H
#define HELPER_OFFSET 10
#endif
EOF
cat > "$N1/native/math_c.c" <<'EOF'
#include <stdint.h>
#include "helper.h"
#ifndef LINUX_BONUS
#define LINUX_BONUS 0
#endif
int64_t c_compute(int64_t x) {
    return x * C_SCALE + HELPER_OFFSET + LINUX_BONUS;
}
EOF
cat > "$N1/native/vec_cpp.cpp" <<'EOF'
#include <cstdint>
#include <vector>
#include <numeric>
extern "C" int64_t cpp_sum_squares(int64_t n) {
    std::vector<int64_t> v;
    v.reserve(static_cast<size_t>(n));
    for (int64_t i = 1; i <= n; ++i) v.push_back(i * i);
    return std::accumulate(v.begin(), v.end(), int64_t{0});
}
EOF
cat > "$N1/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
extern "C" {
    fn c_compute(x: i64) -> i64;
    fn cpp_sum_squares(n: i64) -> i64;
}
pub fn combined(x: i64, n: i64) -> i64 {
    unsafe { c_compute(x) + cpp_sum_squares(n) }
}
fn main() {
    run_host({
        println(combined(5, 4).to_string().as_str())
    })
}
EOF
cat > "$N1/tests/native_test.glorious" <<'EOF'
use std::host::{run_host, exit};
extern "C" {
    fn c_compute(x: i64) -> i64;
    fn cpp_sum_squares(n: i64) -> i64;
}
fn main() {
    run_host({
        let a = unsafe { c_compute(5) };
        let b = unsafe { cpp_sum_squares(4) };
        // 5*3 + 10 + 7 = 32; 1+4+9+16 = 30
        if(a == 32 and { b == 30 }) { exit(0i32) } else { exit(1i32) }
    })
}
EOF
cat > "$N1/benches/native_bench.glorious" <<'EOF'
extern "C" {
    fn cpp_sum_squares(n: i64) -> i64;
}
#[bench]
pub fn bench_cpp_sum() {
    let _ = unsafe { cpp_sum_squares(4) };
    ()
}
EOF

gb "$N1" run
same "02a_native_c_and_cpp_run_exit" 0 "$rc"
same "02b_native_c_and_cpp_run_output" "62" "$(cat "$out")"
has "02c_native_compiled_c" "$err" "native_demo native native/math_c.c"
has "02d_native_compiled_cpp" "$err" "native_demo native native/vec_cpp.cpp"

# Second build must be fresh and reuse cached .o files
gb "$N1" build
same "02e_native_second_build_exit" 0 "$rc"
has "02f_native_second_build_fresh" "$err" "Fresh native_demo"
lacks "02g_native_second_build_skips_cc" "$err" "Compiling"

# Editing header in include-dirs must trigger native recompile & relink
cat > "$N1/native/include/helper.h" <<'EOF'
#ifndef HELPER_H
#define HELPER_H
#define HELPER_OFFSET 20
#endif
EOF
gb "$N1" run
same "02h_native_header_edit_rebuilds" 0 "$rc"
same "02i_native_header_edit_output" "72" "$(cat "$out")"

# `test` and `bench` must also link native C/C++ objects
cat > "$N1/native/include/helper.h" <<'EOF'
#ifndef HELPER_H
#define HELPER_H
#define HELPER_OFFSET 10
#endif
EOF
gb "$N1" test
same "02j_native_test_passes" 0 "$rc"
has "02k_native_test_summary" "$out" "1 passed; 0 failed"

gb "$N1" bench --iters 5 --warmup 1
same "02l_native_bench_passes" 0 "$rc"
has "02m_native_bench_summary" "$out" "1 benchmarked; 0 failed"

# ------------------------------------------------------------------ 3. Transitive dependency [native] propagation
T1="$tmp/trans_native"
mkdir -p "$T1/clib/src" "$T1/clib/csrc" "$T1/mid/src" "$T1/app/src"
cat > "$T1/clib/Glorious.toml" <<'EOF'
[package]
name = "clib"
version = "0.1.0"
entry = "src/lib.glorious"

[native]
sources = ["csrc/clib_fn.c"]
defines = ["CLIB_MAGIC=41"]
EOF
cat > "$T1/clib/csrc/clib_fn.c" <<'EOF'
#include <stdint.h>
int64_t clib_magic_add(int64_t x) { return x + CLIB_MAGIC; }
EOF
cat > "$T1/clib/src/lib.glorious" <<'EOF'
extern "C" { fn clib_magic_add(x: i64) -> i64; }
pub fn magic(x: i64) -> i64 { unsafe { clib_magic_add(x) } }
EOF

cat > "$T1/mid/Glorious.toml" <<'EOF'
[package]
name = "mid"
version = "0.1.0"
entry = "src/lib.glorious"

[dependencies]
clib = { path = "../clib" }
EOF
cat > "$T1/mid/src/lib.glorious" <<'EOF'
pub fn wrap(x: i64) -> i64 { clib::magic(x) * 2 }
EOF

cat > "$T1/app/Glorious.toml" <<'EOF'
[package]
name = "app"
version = "0.1.0"

[dependencies]
mid = { path = "../mid" }
EOF
cat > "$T1/app/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() {
    run_host({ println(mid::wrap(1).to_string().as_str()) })
}
EOF

gb "$T1/app" run
same "03a_transitive_native_exit" 0 "$rc"
same "03b_transitive_native_output" "84" "$(cat "$out")"

# ------------------------------------------------------------------ 4. Portable build.glorious pre-build script (codegen + caching + rerun-if-changed + rerun-if-env-changed + build=false)
BS="$tmp/bscript_pkg"
mkdir -p "$BS/src" "$BS/data"
printf '11' > "$BS/data/seed.txt"
cat > "$BS/Glorious.toml" <<'EOF'
[package]
name = "bsdemo"
version = "1.2.3"
EOF
cat > "$BS/build.glorious" <<'EOF'
use std::host::{run_host, println, eprintln, exit, env, read_text, write_file};

fn get_env(k: &str) -> String / {std::host::ProcessEnvironment} {
    match(env(String::from(k))) { Ok(Some(v)) => v, _ => String::new() }
}

fn main() {
    run_host({
        let out_dir = get_env("GLORIOUS_OUT_DIR");
        let manifest_dir = get_env("GLORIOUS_MANIFEST_DIR");
        let target = get_env("GLORIOUS_TARGET");
        let profile = get_env("GLORIOUS_PROFILE");
        let pkg_name = get_env("GLORIOUS_PKG_NAME");
        let pkg_ver = get_env("GLORIOUS_PKG_VERSION");
        when(out_dir.len() == 0 or { manifest_dir.len() == 0 } or { target.len() == 0 } or { profile.len() == 0 } or { pkg_name.as_str() != "bsdemo" } or { pkg_ver.as_str() != "1.2.3" }) {
            eprintln("missing or wrong GLORIOUS_* env vars");
            exit(1i32)
        };
        let seed = match(read_text("data/seed.txt")) { Ok(t) => t, Err(_) => String::from("0") };
        let extra = get_env("CUSTOM_BUILD_SEED");
        let extra_num = if(extra.len() > 0) { extra } else { String::from("0") };
        let gen_c = out_dir.clone() + "/generated.c";
        let code = String::from("#include <stdint.h>\nint64_t generated_val(void) { return ") + seed.as_str().trim() + " + " + extra_num.as_str().trim() + " + FROM_BS_DEFINE; }\n";
        match(write_file(gen_c.clone(), code.as_bytes().to_vec())) {
            Ok(_) => (),
            Err(_) => eprintln("failed writing generated.c"); exit(1i32)
        };
        println((String::from("glorious:native-src=") + gen_c.as_str()).as_str());
        println("glorious:define=FROM_BS_DEFINE=100");
        println("glorious:rerun-if-changed=data/seed.txt");
        println("glorious:rerun-if-env-changed=CUSTOM_BUILD_SEED");
        ()
    })
}
EOF
cat > "$BS/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
extern "C" { fn generated_val() -> i64; }
fn main() {
    run_host({ println(unsafe { generated_val() }.to_string().as_str()) })
}
EOF

gb "$BS" run
same "04a_build_script_first_run_exit" 0 "$rc"
same "04b_build_script_first_run_output" "111" "$(cat "$out")"
has "04c_build_script_compiled" "$err" "bsdemo build script"
has "04d_build_script_ran" "$err" "Running bsdemo build script"

# Second build: script is cached, NOT recompiled or re-run
gb "$BS" build
same "04e_build_script_cached_exit" 0 "$rc"
has "04f_build_script_cached_fresh" "$err" "Fresh bsdemo"
lacks "04g_build_script_cached_not_rerun" "$err" "Running bsdemo build script"

# Modify watched file `data/seed.txt` -> rerun-if-changed must re-run script (without recompiling script!)
printf '25' > "$BS/data/seed.txt"
gb "$BS" run
same "04h_build_script_rerun_if_changed_exit" 0 "$rc"
same "04i_build_script_rerun_if_changed_output" "125" "$(cat "$out")"
has "04j_build_script_rerun_triggered" "$err" "Running bsdemo build script"
lacks "04k_build_script_not_recompiled" "$err" "Compiling bsdemo build script"

# Change watched env var `CUSTOM_BUILD_SEED` -> rerun-if-env-changed must re-run script
CUSTOM_BUILD_SEED=50 gb "$BS" run
same "04l_build_script_rerun_if_env_exit" 0 "$rc"
same "04m_build_script_rerun_if_env_output" "175" "$(cat "$out")"

# `build = false` disables auto-detected build.glorious
BS_OFF="$tmp/bscript_disabled"
mkdir -p "$BS_OFF/src"
cat > "$BS_OFF/Glorious.toml" <<'EOF'
[package]
name = "no_bs"
version = "0.1.0"
build = false
EOF
printf 'THIS IS INVALID SYNTAX THAT MUST NOT BE COMPILED\n' > "$BS_OFF/build.glorious"
cat > "$BS_OFF/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() { run_host({ println("disabled-ok") }) }
EOF
gb "$BS_OFF" run
same "04n_build_script_disabled_exit" 0 "$rc"
same "04o_build_script_disabled_output" "disabled-ok" "$(cat "$out")"

# ------------------------------------------------------------------ 5. Git monorepo subdir + auto-discovery + shared checkout + lockfile + traversal rejection
MONO="$tmp/monorepo"
mkdir -p "$MONO/packages/alpha/src" "$MONO/packages/alpha/csrc" "$MONO/packages/beta/src" "$MONO/extra/gamma/src"
cat > "$MONO/Glorious.toml" <<'EOF'
[workspace]
members = ["packages/alpha", "packages/beta"]
EOF
cat > "$MONO/packages/alpha/Glorious.toml" <<'EOF'
[package]
name = "alpha"
version = "0.1.0"
entry = "src/lib.glorious"

[native]
sources = ["csrc/alpha.c"]
EOF
cat > "$MONO/packages/alpha/csrc/alpha.c" <<'EOF'
#include <stdint.h>
int64_t alpha_c_val(void) { return 10; }
EOF
cat > "$MONO/packages/alpha/src/lib.glorious" <<'EOF'
extern "C" { fn alpha_c_val() -> i64; }
pub fn val() -> i64 { unsafe { alpha_c_val() } }
EOF

cat > "$MONO/packages/beta/Glorious.toml" <<'EOF'
[package]
name = "beta"
version = "0.2.0"
entry = "src/lib.glorious"
EOF
cat > "$MONO/packages/beta/src/lib.glorious" <<'EOF'
pub fn val() -> i64 { 20 }
EOF

cat > "$MONO/extra/gamma/Glorious.toml" <<'EOF'
[package]
name = "gamma"
version = "0.3.0"
entry = "src/lib.glorious"
EOF
cat > "$MONO/extra/gamma/src/lib.glorious" <<'EOF'
pub fn val() -> i64 { 30 }
EOF

git -C "$MONO" -c user.name=test -c user.email=test@example.com init -q -b main
git -C "$MONO" -c user.name=test -c user.email=test@example.com add -A
git -C "$MONO" -c user.name=test -c user.email=test@example.com commit -qm "monorepo init"

MAPP="$tmp/mono_app"
mkdir -p "$MAPP/src"
cat > "$MAPP/Glorious.toml" <<EOF
[package]
name = "mono_app"
version = "0.1.0"

[dependencies]
alpha = { git = "file://$MONO", branch = "main", subdir = "packages/alpha" }
beta = { git = "file://$MONO", branch = "main" }
gamma = { git = "file://$MONO", branch = "main" }
EOF
cat > "$MAPP/src/main.glorious" <<'EOF'
use std::host::{run_host, println};
fn main() {
    run_host({
        let s = alpha::val() + beta::val() + gamma::val();
        println(s.to_string().as_str())
    })
}
EOF

gb "$MAPP" run
same "05a_git_monorepo_run_exit" 0 "$rc"
same "05b_git_monorepo_run_output" "60" "$(cat "$out")"
has "05c_git_monorepo_lock_alpha_subdir" "$MAPP/Glorious.lock" 'subdir = "packages/alpha"'
has "05d_git_monorepo_lock_beta_subdir" "$MAPP/Glorious.lock" 'subdir = "packages/beta"'
has "05e_git_monorepo_lock_gamma_subdir" "$MAPP/Glorious.lock" 'subdir = "extra/gamma"'

# Verify only ONE bare db clone and ONE commit checkout exist in GLORIOUS_HOME/git/
db_count=$(find "$GLORIOUS_HOME/git/db" -mindepth 1 -maxdepth 1 -type d | wc -l)
co_count=$(find "$GLORIOUS_HOME/git/checkouts" -mindepth 2 -maxdepth 2 -type d | wc -l)
same "05f_git_monorepo_single_shared_db" "1" "$db_count"
same "05g_git_monorepo_single_shared_checkout" "1" "$co_count"

# Offline clean rebuild after moving original repo away
mv "$MONO" "$tmp/monorepo_moved"
rm -rf "$MAPP/target"
gb "$MAPP" run --offline --locked
same "05h_git_monorepo_offline_locked_exit" 0 "$rc"
same "05i_git_monorepo_offline_locked_output" "60" "$(cat "$out")"
mv "$tmp/monorepo_moved" "$MONO"

# Path traversal & leading slash rejected in subdir
BAD_SUB="$tmp/bad_subdir"
mkdir -p "$BAD_SUB/src"
printf 'fn main() { () }\n' > "$BAD_SUB/src/main.glorious"
cat > "$BAD_SUB/Glorious.toml" <<EOF
[package]
name = "bad_sub"
version = "0.1.0"

[dependencies]
alpha = { git = "file://$MONO", subdir = "../escape" }
EOF
gb "$BAD_SUB" check
same "05j_git_subdir_traversal_rejected" 1 "$rc"
has "05k_git_subdir_traversal_msg" "$err" "path traversal"

cat > "$BAD_SUB/Glorious.toml" <<EOF
[package]
name = "bad_sub"
version = "0.1.0"

[dependencies]
alpha = { git = "file://$MONO", subdir = "/etc/passwd" }
EOF
gb "$BAD_SUB" check
same "05l_git_subdir_abs_rejected" 1 "$rc"
has "05m_git_subdir_abs_msg" "$err" "relative path"

# ------------------------------------------------------------------ 6. Cross-compilation with [native] + [target.windows.native] (when zig is available)
ZIG_OK=""
for zc in "${GLORIOUS_ZIG:-}" "$HOME"/zig-*/zig /usr/bin/zig /usr/local/bin/zig; do
    if [ -n "$zc" ] && [ -x "$zc" ] && "$zc" env >/dev/null 2>&1; then
        ZIG_OK="$zc"
        break
    fi
done
if [ -n "$ZIG_OK" ]; then
    XWIN="$tmp/cross_win_native"
    mkdir -p "$XWIN/src" "$XWIN/native"
    cat > "$XWIN/Glorious.toml" <<'EOF'
[package]
name = "xwin_demo"
version = "0.1.0"

[native]
sources = ["native/xhelper.c"]

[target.windows.native]
defines = ["XWIN_FLAG=77"]
links = ["kernel32"]
EOF
    cat > "$XWIN/native/xhelper.c" <<'EOF'
#include <stdint.h>
#ifndef XWIN_FLAG
#define XWIN_FLAG 0
#endif
int64_t xhelper_val(void) { return XWIN_FLAG; }
EOF
    cat > "$XWIN/src/main.glorious" <<'EOF'
extern "C" { fn xhelper_val() -> i64; }
fn main() { let _ = unsafe { xhelper_val() }; () }
EOF
    gb "$XWIN" build --target x86_64-windows-gnu
    same "06a_cross_win64_native_build_exit" 0 "$rc"
    if [ -f "$XWIN/target/x86_64-windows-gnu/debug/xwin_demo.exe" ]; then
        ok "06b_cross_win64_native_exe_exists"
    else
        bad "06b_cross_win64_native_exe_exists" "missing target/x86_64-windows-gnu/debug/xwin_demo.exe ($(cat "$err"))"
    fi
fi

echo ""
echo "=== test-build-native.sh: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
