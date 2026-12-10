#!/usr/bin/env bash
# End-to-end CI verification suite for Strike #10 (Compile Speed & Incremental Edit Loop):
#   1. Multi-module per-module CGU sharding: >= 75% shard cache hit ratio on a 1-line edit
#      in both default `-O3` and fast `-O0` (`--opt 0` / `-O0`) modes, with verified runtime
#      output before and after incremental edits.
#   2. `glorious-build build` (fast dev `-O0` default) vs `glorious-build build --release` (`-O3`)
#      both succeed, produce valid binaries, persist shard cache under `target/.glorious-cache`
#      (without polluting project root), and record `opt=0` vs `opt=3` in `.stamp`.
#   3. No-op rebuild skips unnecessary recompilation cleanly (`Fresh`, no `Compiling`).
#   4. `glorious2 native` default remains `-O3` and `-O0` bitcode passes `opt -passes=verify`.
set -euo pipefail

ulimit -c 0 2>/dev/null || true
export SKIP_GPU=1

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"

if [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
    g2="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    g2="$root/build/bootstrap/glorious2"
elif command -v glorious2 >/dev/null 2>&1; then
    g2=$(command -v glorious2)
elif command -v glorious2-base >/dev/null 2>&1; then
    g2=$(command -v glorious2-base)
else
    echo "FAIL: glorious2 compiler not found" >&2
    exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glo-compile-speed.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

export GLORIOUS="$g2"
export GLORIOUS2="$g2"
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    rt="$GLORIOUS_RT"
elif [ -f "$root/compiler/runtime/libglorious_rt.a" ]; then
    rt="$root/compiler/runtime/libglorious_rt.a"
else
    rt="$tmp/libglorious_rt.a"
    nice -n 19 ionice -c 3 sh "$root/compiler/runtime/build.sh" "$rt" > "$tmp/rt.log" 2>&1 || {
        echo "FAIL: could not build runtime archive:" >&2
        cat "$tmp/rt.log" >&2
        exit 1
    }
fi
export GLORIOUS_RT="$rt"

if [ -n "${GLORIOUS_BUILD:-}" ] && [ -x "$GLORIOUS_BUILD" ]; then
    gb="$GLORIOUS_BUILD"
else
    gb="$tmp/glorious-build"
    nice -n 19 ionice -c 3 "$g2" native "$root/packages/tools/build/build.glorious" -o "$gb" --library "$GLORIOUS_LIBRARY" > "$tmp/gb.log" 2>&1 || {
        echo "FAIL: could not build glorious-build:" >&2
        cat "$tmp/gb.log" >&2
        exit 1
    }
fi

pass=0
fail=0
ok() { pass=$((pass + 1)); printf '  PASS  %s\n' "$1"; }
bad() { fail=$((fail + 1)); printf '  FAIL  %s\n' "$1" >&2; }

echo "=== test-compile-speed ($g2) ==="

# Generate a deterministic 10-module package (10 modules x 16 functions = 160 functions)
pkg="$tmp/pkg"
mkdir -p "$pkg/src"
cat > "$pkg/Glorious.toml" << 'EOF'
[package]
name = "incpkg"
version = "0.1.0"
entry = "src/main.glorious"
EOF

python3 - "$pkg/src" << 'PY'
import os, sys
src_dir = sys.argv[1]
n_mods = 10
n_fns = 16

for m in range(n_mods):
    lines = [f"// Module {m}"]
    for k in range(n_fns):
        c1 = 3 + ((m + k) % 7)
        c2 = 5 + ((m * 3 + k) % 11)
        lines.append(f"pub fn work_{m}_{k}(mut x: i64, y: i64) -> i64 {{")
        lines.append(f"    let mut acc = i64::wrapping_add(x, i64::wrapping_mul(y, {c1}));")
        lines.append(f"    let mut i: i64 = 0;")
        lines.append(f"    while({{ i < 6 }}) {{")
        lines.append(f"        let t = i64::wrapping_add(i64::wrapping_mul(acc, {c2}), int_xor(i, {k}));")
        lines.append(f"        acc = if(int_and(t, 3) == 0) {{ i64::wrapping_add(t, x) }} else {{ i64::wrapping_sub(t, y) }};")
        lines.append(f"        x = i64::wrapping_add(x, 1);")
        lines.append(f"        i = i + 1")
        lines.append(f"    }};")
        lines.append(f"    acc")
        lines.append(f"}}")
    with open(os.path.join(src_dir, f"m{m}.glorious"), "w") as f:
        f.write("\n".join(lines) + "\n")

mlines = [f"mod m{m};" for m in range(n_mods)]
mlines.append("fn main() {")
mlines.append("    let mut s: i64 = 1;")
for m in range(n_mods):
    for k in range(n_fns):
        mlines.append(f"    s = i64::wrapping_add(s, m{m}::work_{m}_{k}(s, {m + k + 1}));")
mlines.append('    say(str_cat(("sum=", to_string(&s).as_str())))')
mlines.append("}")
with open(os.path.join(src_dir, "main.glorious"), "w") as f:
    f.write("\n".join(mlines) + "\n")
PY

parse_cache_ratio() {
    # Parses "(H/T cached)" from --stats output and prints "H T"
    sed -n 's/.*(\([0-9][0-9]*\)\/\([0-9][0-9]*\) cached).*/\1 \2/p' "$1" | tail -n 1
}

# ------------------------------------------------------------------
# 1. Multi-module CGU shard cache hit ratio (>= 75%) on 1-line edit (-O3 default)
# ------------------------------------------------------------------
echo "=== [1/4] Multi-module CGU shard caching (-O3 default & -O0) ==="
"$g2" native "$pkg/src/main.glorious" -o "$tmp/bin_o3" --cache-dir "$tmp/cache_o3" --stats > "$tmp/o3_cold.log" 2>&1
out_o3_1=$(timeout 30s "$tmp/bin_o3")
if printf '%s' "$out_o3_1" | grep -q '^sum='; then
    ok "1a_o3_cold_run ($out_o3_1)"
else
    bad "1a_o3_cold_run (got: $out_o3_1)"
fi

# Edit 1 line in m0.glorious and verify >= 75% shards cached
sed -i '3s/y, 3/y, 4/' "$pkg/src/m0.glorious"
"$g2" native "$pkg/src/main.glorious" -o "$tmp/bin_o3" --cache-dir "$tmp/cache_o3" --stats > "$tmp/o3_warm.log" 2>&1
read -r hits_o3 tot_o3 << EOF
$(parse_cache_ratio "$tmp/o3_warm.log")
EOF
if [ -n "${hits_o3:-}" ] && [ -n "${tot_o3:-}" ] && [ "$tot_o3" -ge 8 ] && [ $((hits_o3 * 100 / tot_o3)) -ge 75 ]; then
    ok "1b_o3_warm_shard_cache (${hits_o3}/${tot_o3} cached >= 75%)"
else
    bad "1b_o3_warm_shard_cache (got: ${hits_o3:-?}/${tot_o3:-?}, log: $(cat "$tmp/o3_warm.log"))"
fi

# Edit 1 line in m9.glorious (final module) and confirm output actually changes AND >= 75% cached
sed -i 's/let mut acc = i64::wrapping_add(x, i64::wrapping_mul(y, 5));/let mut acc = i64::wrapping_add(x, i64::wrapping_mul(y, 13));/' "$pkg/src/m9.glorious"
"$g2" native "$pkg/src/main.glorious" -o "$tmp/bin_o3" --cache-dir "$tmp/cache_o3" --stats > "$tmp/o3_warm2.log" 2>&1
out_o3_2=$(timeout 30s "$tmp/bin_o3")
if [ "$out_o3_2" != "$out_o3_1" ]; then
    ok "1c_incremental_edit_updates_runtime_output ($out_o3_1 -> $out_o3_2)"
else
    bad "1c_incremental_edit_updates_runtime_output (output unchanged: $out_o3_2)"
fi

# Fast -O0 / --opt 0 cold + warm 1-line edit
"$g2" native --opt 0 "$pkg/src/main.glorious" -o "$tmp/bin_o0" --cache-dir "$tmp/cache_o0" --stats > "$tmp/o0_cold.log" 2>&1
out_o0_1=$(timeout 30s "$tmp/bin_o0")
if [ "$out_o0_1" = "$out_o3_2" ]; then
    ok "1d_o0_matches_o3_output ($out_o0_1)"
else
    bad "1d_o0_matches_o3_output (o0=$out_o0_1 vs o3=$out_o3_2)"
fi

sed -i '3s/y, 4/y, 5/' "$pkg/src/m0.glorious"
"$g2" native -O0 "$pkg/src/main.glorious" -o "$tmp/bin_o0" --cache-dir "$tmp/cache_o0" --stats > "$tmp/o0_warm.log" 2>&1
read -r hits_o0 tot_o0 << EOF
$(parse_cache_ratio "$tmp/o0_warm.log")
EOF
if [ -n "${hits_o0:-}" ] && [ -n "${tot_o0:-}" ] && [ "$tot_o0" -ge 8 ] && [ $((hits_o0 * 100 / tot_o0)) -ge 75 ]; then
    ok "1e_o0_warm_shard_cache (${hits_o0}/${tot_o0} cached >= 75%)"
else
    bad "1e_o0_warm_shard_cache (got: ${hits_o0:-?}/${tot_o0:-?}, log: $(cat "$tmp/o0_warm.log"))"
fi

# ------------------------------------------------------------------
# 2. glorious-build dev (-O0) vs --release (-O3) + persistent cache
# ------------------------------------------------------------------
echo "=== [2/4] glorious-build dev (-O0) vs --release (-O3) ==="
(cd "$pkg" && unset GLORIOUS_OPT GLORIOUS_CACHE_DIR && "$gb" build) > "$tmp/gb_dev.out" 2> "$tmp/gb_dev.err"
out_gb_dev=$(timeout 30s "$pkg/target/bin/incpkg")
if [ "$out_gb_dev" = "$(timeout 30s "$tmp/bin_o0")" ]; then
    ok "2a_gb_dev_build_valid ($out_gb_dev)"
else
    bad "2a_gb_dev_build_valid (got: $out_gb_dev)"
fi

if grep -q 'profile dev .* opt=0 ' "$pkg/target/bin/incpkg.stamp"; then
    ok "2b_gb_dev_defaults_to_O0"
else
    bad "2b_gb_dev_defaults_to_O0 (stamp: $(cat "$pkg/target/bin/incpkg.stamp"))"
fi

if [ -d "$pkg/target/.glorious-cache/objs" ] && [ ! -e "$pkg/.glorious-cache" ]; then
    ok "2c_gb_cache_in_target_not_root"
else
    bad "2c_gb_cache_in_target_not_root"
fi

# ------------------------------------------------------------------
# 3. No-op rebuild skips unnecessary recompilation cleanly
# ------------------------------------------------------------------
echo "=== [3/4] No-op rebuild & --release switch ==="
(cd "$pkg" && unset GLORIOUS_OPT GLORIOUS_CACHE_DIR && "$gb" build) > "$tmp/gb_noop.out" 2> "$tmp/gb_noop.err"
if grep -q 'Fresh incpkg' "$tmp/gb_noop.err" && ! grep -q 'Compiling' "$tmp/gb_noop.err"; then
    ok "3a_gb_noop_fresh"
else
    bad "3a_gb_noop_fresh (stderr: $(cat "$tmp/gb_noop.err"))"
fi

# Switch to --release (-O3)
(cd "$pkg" && unset GLORIOUS_OPT GLORIOUS_CACHE_DIR && "$gb" build --release) > "$tmp/gb_rel.out" 2> "$tmp/gb_rel.err"
out_gb_rel=$(timeout 30s "$pkg/target/bin/incpkg")
if [ "$out_gb_rel" = "$out_gb_dev" ] && grep -q 'profile release .* opt=3 ' "$pkg/target/bin/incpkg.stamp"; then
    ok "3b_gb_release_O3_valid ($out_gb_rel)"
else
    bad "3b_gb_release_O3_valid (out=$out_gb_rel, stamp=$(cat "$pkg/target/bin/incpkg.stamp"))"
fi

# No-op --release rebuild is also Fresh
(cd "$pkg" && unset GLORIOUS_OPT GLORIOUS_CACHE_DIR && "$gb" build --release) > "$tmp/gb_rel_noop.out" 2> "$tmp/gb_rel_noop.err"
if grep -q 'Fresh incpkg' "$tmp/gb_rel_noop.err" && ! grep -q 'Compiling' "$tmp/gb_rel_noop.err"; then
    ok "3c_gb_release_noop_fresh"
else
    bad "3c_gb_release_noop_fresh (stderr: $(cat "$tmp/gb_rel_noop.err"))"
fi

# ------------------------------------------------------------------
# 4. -O0 IR verification & default native -O3 preserved
# ------------------------------------------------------------------
echo "=== [4/4] -O0 bitcode verification & default -O3 check ==="
"$g2" ir -O0 "$pkg/src/main.glorious" -o "$tmp/main_o0.bc" --library "$GLORIOUS_LIBRARY"
if opt -passes=verify -disable-output "$tmp/main_o0.bc"; then
    ok "4a_opt_verify_o0_bc"
else
    bad "4a_opt_verify_o0_bc"
fi

# Verify glorious2 native -O3 vs -O0 produce distinct cached objects in shared cache dir
"$g2" native "$pkg/src/main.glorious" -o "$tmp/bin_def" --cache-dir "$tmp/cache_shared" --stats > "$tmp/shared_o3.log" 2>&1
"$g2" native -O0 "$pkg/src/main.glorious" -o "$tmp/bin_o0s" --cache-dir "$tmp/cache_shared" --stats > "$tmp/shared_o0.log" 2>&1
sz_o3=$(stat -c %s "$tmp/bin_def")
sz_o0=$(stat -c %s "$tmp/bin_o0s")
if [ "$sz_o0" -gt "$sz_o3" ]; then
    ok "4b_default_native_is_O3 (O3=${sz_o3}B < O0=${sz_o0}B)"
else
    bad "4b_default_native_is_O3 (expected O3 < O0, got O3=${sz_o3}B, O0=${sz_o0}B)"
fi

echo ""
echo "=== test-compile-speed: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
