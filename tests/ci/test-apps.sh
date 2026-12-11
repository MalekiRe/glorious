#!/usr/bin/env bash
# Flagship Applications Verification Suite (strictly CPU-only, SKIP_GPU=1).
# Builds & tests all 3 flagship Glorious applications:
#   1. packages/apps/glorious_kv     (802 ACID crash-injection checks + real-WAL restart persistence)
#   2. packages/apps/glorious_grep   (18+ GNU grep parity queries, UTF-8, ReDoS, 3MB x+y, binary files)
#   3. packages/apps/glorious_render (160x90 PPM 1-thread vs 2-thread byte-identical + PTX & WGSL compile)
set -euo pipefail

export SKIP_GPU=1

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
TMPDIR="$(mktemp -d /tmp/glorious-apps-ci-XXXXXX)"
trap 'rm -rf "$TMPDIR"' EXIT

if [ -n "${GLORIOUS_RT:-}" ] && [ -f "$GLORIOUS_RT" ]; then
    RT="$GLORIOUS_RT"
elif [ -f "$ROOT/compiler/runtime/libglorious_rt.a" ]; then
    RT="$ROOT/compiler/runtime/libglorious_rt.a"
else
    echo "=== [0] Building temporary native runtime into $TMPDIR/libglorious_rt.a ==="
    RT="$TMPDIR/libglorious_rt.a"
    (ulimit -c 0; nice -n 19 ionice -c 3 env GLORIOUSC="$GLORIOUS" GLORIOUS_LIBRARY="$LIB" \
        sh "$ROOT/compiler/runtime/build.sh" "$RT")
fi

export GLORIOUS_LIBRARY="$LIB"
export GLORIOUS_RT="$RT"

PASS=0
FAIL=0

ok() {
    PASS=$((PASS + 1))
    printf 'PASS %s\n' "$1"
}

bad() {
    FAIL=$((FAIL + 1))
    printf 'FAIL %s: %s\n' "$1" "$2" >&2
}

# Helper: compare glorious_grep against GNU grep (exact exit code + stdout)
compare_grep() {
    local name="$1"
    local sort_out="$2"
    shift 2
    local g_rc=0 r_rc=0 g_out r_out
    if [ "$sort_out" = "sort" ]; then
        g_out=$(timeout 30s "$GREP_BIN" "$@" | sort) || g_rc=$?
        r_out=$(LC_ALL=C.UTF-8 grep "$@" | sort) || r_rc=$?
    else
        g_out=$(timeout 30s "$GREP_BIN" "$@") || g_rc=$?
        r_out=$(LC_ALL=C.UTF-8 grep "$@") || r_rc=$?
    fi
    # When piping through sort, re-run without pipe to capture true exit codes
    if [ "$sort_out" = "sort" ]; then
        g_rc=0; r_rc=0
        timeout 30s "$GREP_BIN" "$@" >/dev/null || g_rc=$?
        LC_ALL=C.UTF-8 grep "$@" >/dev/null || r_rc=$?
    fi
    if [ "$g_rc" -eq "$r_rc" ] && [ "$g_out" = "$r_out" ]; then
        ok "grep_parity_$name"
    else
        bad "grep_parity_$name" "rc glorious=$g_rc gnu=$r_rc; out glorious=[$g_out] gnu=[$r_out]"
    fi
}

echo "=== [1] Flagship App 1: glorious_kv (802 ACID checks + restart persistence) ==="
if ! grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_kv/main.glorious" | grep -qw "unsafe"; then
    ok "kv_zero_unsafe"
else
    bad "kv_zero_unsafe" "found unsafe in glorious_kv/main.glorious"
fi

KV_BIN="$TMPDIR/glorious_kv"
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" \
    "$ROOT/packages/apps/glorious_kv/main.glorious" -o "$KV_BIN" > "$TMPDIR/kv.build.log" 2>&1); then
    ok "kv_build"
    if timeout 30s "$KV_BIN" --selftest > "$TMPDIR/kv.selftest.log" 2>&1 \
        && grep -q "ALL KV ACID TESTS PASSED (802 total fault-injection & persistence checks)" "$TMPDIR/kv.selftest.log"; then
        ok "kv_selftest_802_checks"
    else
        bad "kv_selftest_802_checks" "$(cat "$TMPDIR/kv.selftest.log")"
    fi

    WAL="$TMPDIR/persist.wal"
    if timeout 30s "$KV_BIN" --db "$WAL" --exec \
        "BEGIN; SET k1 v1; SET k2 temp; COMMIT; BEGIN; SET k1 bad; ROLLBACK; COMPACT; SET k3 persisted; DEL k2; SET k4 final" \
        > "$TMPDIR/kv.s1.log" 2>&1; then
        # Restart process and verify committed state survived compaction & reload
        reopen_out=$(timeout 30s "$KV_BIN" --db "$WAL" --exec "GET k1; GET k2; GET k3; GET k4; STATS")
        if printf '%s\n' "$reopen_out" | grep -qx '\$v1' \
            && printf '%s\n' "$reopen_out" | grep -qx '(nil)' \
            && printf '%s\n' "$reopen_out" | grep -qx '\$persisted' \
            && printf '%s\n' "$reopen_out" | grep -qx '\$final' \
            && printf '%s\n' "$reopen_out" | grep -q '+STATS keys=3 '; then
            ok "kv_restart_persistence"
        else
            bad "kv_restart_persistence" "unexpected reopen output: [$reopen_out]"
        fi

        # Torn trailing write recovery across restart
        printf 'TX 99 123456 1\nS 3 3 foo ' >> "$WAL"
        torn_out=$(timeout 30s "$KV_BIN" --db "$WAL" --exec "GET k1; GET k3; STATS")
        if printf '%s\n' "$torn_out" | grep -qx '\$v1' \
            && printf '%s\n' "$torn_out" | grep -qx '\$persisted' \
            && printf '%s\n' "$torn_out" | grep -q 'discarded_tail_bytes=25'; then
            ok "kv_torn_tail_recovery"
        else
            bad "kv_torn_tail_recovery" "unexpected torn-tail output: [$torn_out]"
        fi
    else
        bad "kv_restart_persistence" "session 1 failed: $(cat "$TMPDIR/kv.s1.log")"
    fi
else
    bad "kv_build" "$(cat "$TMPDIR/kv.build.log")"
fi

echo "=== [2] Flagship App 2: glorious_grep (GNU grep parity, UTF-8, ReDoS, 3MB, binary) ==="
if ! grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_grep/main.glorious" | grep -qw "unsafe"; then
    ok "grep_zero_unsafe"
else
    bad "grep_zero_unsafe" "found unsafe in glorious_grep/main.glorious"
fi

GREP_BIN="$TMPDIR/glorious_grep"
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" \
    "$ROOT/packages/apps/glorious_grep/main.glorious" -o "$GREP_BIN" > "$TMPDIR/grep.build.log" 2>&1); then
    ok "grep_build"

    # Build test corpus
    CORPUS="$TMPDIR/corpus"
    mkdir -p "$CORPUS/sub/deep"
    printf 'alpha one\nbeta two\nALPHA three\ngamma alpha four\nhello world\n' > "$CORPUS/ascii.txt"
    printf 'plain line\nonly beta here\n' > "$CORPUS/other.txt"
    printf 'a.b+c literal\naXb+c not-literal\n' > "$CORPUS/meta.txt"
    printf 'catdog\nstart middle end\nport 8080 ready\nzzz\n' > "$CORPUS/regex.txt"
    printf 'café au lait\ncaf€ au\ncaf🦀 au\ncafe au\nplain line\n' > "$CORPUS/utf8.txt"
    printf 'needle in root\nother\n' > "$CORPUS/sub/a.txt"
    printf 'no match here\n' > "$CORPUS/sub/b.txt"
    printf 'deep needle match\nsecond needle\n' > "$CORPUS/sub/deep/c.txt"
    printf 'hello\x00world\n' > "$CORPUS/bin.dat"

    # 18 GNU grep parity queries!
    compare_grep "ascii_literal"         nosort "hello" "$CORPUS/ascii.txt"
    compare_grep "ascii_nomatch"         nosort "nonexistent_xyz" "$CORPUS/ascii.txt"
    compare_grep "ignore_case"           nosort -i "alpha" "$CORPUS/ascii.txt"
    compare_grep "line_numbers"          nosort -n "alpha" "$CORPUS/ascii.txt"
    compare_grep "count_match"           nosort -c "alpha" "$CORPUS/ascii.txt"
    compare_grep "count_nomatch"         nosort -c "zzz_none" "$CORPUS/ascii.txt"
    compare_grep "count_ignore_case"     nosort -ic "alpha" "$CORPUS/ascii.txt"
    compare_grep "invert_match"          nosort -v "alpha" "$CORPUS/ascii.txt"
    compare_grep "invert_line_numbers"   nosort -vn "alpha" "$CORPUS/ascii.txt"
    compare_grep "files_with_matches"    nosort -l "alpha" "$CORPUS/ascii.txt" "$CORPUS/other.txt"
    compare_grep "fixed_strings"         nosort -F "a.b+c" "$CORPUS/meta.txt"
    compare_grep "regex_group_alt_plus"  nosort -E "(cat|dog)+" "$CORPUS/regex.txt"
    compare_grep "regex_anchors"         nosort -E "^start.*end$" "$CORPUS/regex.txt"
    compare_grep "regex_char_class"      nosort -E "[0-9]+" "$CORPUS/regex.txt"
    compare_grep "utf8_dot"              nosort -E "caf. au" "$CORPUS/utf8.txt"
    compare_grep "utf8_dot_ic_linenum"   nosort -Ein "CAF. AU" "$CORPUS/utf8.txt"
    compare_grep "utf8_negated_class"    nosort -E "^caf[^a-z] au$" "$CORPUS/utf8.txt"
    compare_grep "recursive_rn"          sort   -rn "needle" "$CORPUS/sub"
    compare_grep "recursive_rl"          sort   -rl "needle" "$CORPUS/sub"

    # Binary file handling (GNU grep parity)
    rc_bm=0
    out_bm=$(timeout 30s "$GREP_BIN" "hello" "$CORPUS/bin.dat") || rc_bm=$?
    if [ "$rc_bm" -eq 0 ] && [ "$out_bm" = "Binary file $CORPUS/bin.dat matches" ]; then
        ok "grep_binary_normal_match"
    else
        bad "grep_binary_normal_match" "rc=$rc_bm out=[$out_bm]"
    fi

    compare_grep "binary_normal_nomatch" nosort "zzz_nope" "$CORPUS/bin.dat"
    compare_grep "binary_count_match"    nosort -c "hello" "$CORPUS/bin.dat"
    compare_grep "binary_count_nomatch"  nosort -c "zzz_nope" "$CORPUS/bin.dat"
    compare_grep "binary_skip_I"         nosort -I "hello" "$CORPUS/bin.dat"
    compare_grep "binary_skip_Ic"        nosort -Ic "hello" "$CORPUS/bin.dat"
    compare_grep "binary_list_l"         nosort -l "hello" "$CORPUS/bin.dat"

    mkdir -p "$CORPUS/mix"
    cp "$CORPUS/bin.dat" "$CORPUS/mix/bin.dat"
    printf 'hello there\n' > "$CORPUS/mix/ok.txt"
    compare_grep "binary_mix_rc"         sort -rc "hello" "$CORPUS/mix"
    compare_grep "binary_mix_rIc"        sort -rIc "hello" "$CORPUS/mix"

    # ReDoS `(a+)+b` on 100 'a's
    python3 -c 'import sys; sys.stdout.write("a" * 100 + "\n")' > "$TMPDIR/redos_a100.txt"
    t_r0=$(date +%s%3N)
    rc_redos=0
    timeout 30s "$GREP_BIN" "(a+)+b" "$TMPDIR/redos_a100.txt" >/dev/null || rc_redos=$?
    t_r1=$(date +%s%3N)
    redos_ms=$((t_r1 - t_r0))
    if [ "$rc_redos" -eq 1 ] && [ "$redos_ms" -lt 1000 ]; then
        printf '  INFO  glorious_grep (a+)+b on 100 a: %dms (rc=%d)\n' "$redos_ms" "$rc_redos"
        ok "grep_redos_nested_plus_100a"
    else
        bad "grep_redos_nested_plus_100a" "rc=$rc_redos elapsed=${redos_ms}ms"
    fi

    # 3 MB line of 'x' with `x+y` completing in < 2s
    python3 -c 'import sys; sys.stdout.write("x" * 3000000 + "\n")' > "$TMPDIR/3mb_x.txt"
    t_x0=$(date +%s%3N)
    rc_3mb=0
    timeout 30s "$GREP_BIN" "x+y" "$TMPDIR/3mb_x.txt" >/dev/null || rc_3mb=$?
    t_x1=$(date +%s%3N)
    xy_ms=$((t_x1 - t_x0))
    if [ "$rc_3mb" -eq 1 ] && [ "$xy_ms" -lt 2000 ]; then
        printf '  INFO  glorious_grep 3MB x+y: %dms (rc=%d)\n' "$xy_ms" "$rc_3mb"
        ok "grep_3mb_x_plus_y_linear_time"
    else
        bad "grep_3mb_x_plus_y_linear_time" "rc=$rc_3mb elapsed=${xy_ms}ms"
    fi
else
    bad "grep_build" "$(cat "$TMPDIR/grep.build.log")"
fi

echo "=== [3] Flagship App 3: glorious_render (160x90 PPM 1T==2T + PTX & WGSL compile, SKIP_GPU=1) ==="
if ! grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_render/main.glorious" | grep -qw "unsafe" \
    && ! grep -v '^[[:space:]]*//' "$ROOT/packages/apps/glorious_render/gpu_kernel.glorious" | grep -qw "unsafe"; then
    ok "render_zero_unsafe"
else
    bad "render_zero_unsafe" "found unsafe in glorious_render"
fi

RENDER_BIN="$TMPDIR/glorious_render"
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" native --library "$LIB" \
    "$ROOT/packages/apps/glorious_render/main.glorious" -o "$RENDER_BIN" > "$TMPDIR/render.build.log" 2>&1); then
    ok "render_build"

    PPM1="$TMPDIR/scene_1t.ppm"
    PPM2="$TMPDIR/scene_2t.ppm"
    if timeout 30s "$RENDER_BIN" -w 160 -h 90 -t 1 --spp 2 -o "$PPM1" > "$TMPDIR/render_1t.log" 2>&1 \
        && timeout 30s "$RENDER_BIN" -w 160 -h 90 -t 2 --spp 2 -o "$PPM2" > "$TMPDIR/render_2t.log" 2>&1; then
        ok "render_run_1t_and_2t"

        hdr=$(head -n 3 "$PPM1" | tr '\n' '|')
        sz1=$(wc -c < "$PPM1")
        # Header "P6\n160 90\n255\n" is 14 bytes + 160*90*3 = 43200 bytes = 43214 bytes
        if [ "$hdr" = "P6|160 90|255|" ] && [ "$sz1" -eq 43214 ]; then
            ok "render_valid_ppm_header_and_size"
        else
            bad "render_valid_ppm_header_and_size" "hdr=[$hdr] size=$sz1 (expected 43214)"
        fi

        if cmp -s "$PPM1" "$PPM2"; then
            ok "render_1t_2t_byte_identical"
        else
            bad "render_1t_2t_byte_identical" "1-thread and 2-thread PPM outputs differ"
        fi
    else
        bad "render_run_1t_and_2t" "render failed: $(cat "$TMPDIR/render_1t.log" "$TMPDIR/render_2t.log" 2>/dev/null)"
    fi
else
    bad "render_build" "$(cat "$TMPDIR/render.build.log")"
fi

# Compile GPU kernel to PTX (sm_86) and WGSL — strictly CPU-only compilation!
PTX_OUT="$TMPDIR/trace_spheres_gpu.ptx"
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" ptx --sm sm_86 --library "$LIB" \
    "$ROOT/packages/apps/glorious_render/gpu_kernel.glorious" -o "$PTX_OUT" > "$TMPDIR/ptx.log" 2>&1) \
    && grep -q '\.visible \.entry trace_spheres_gpu' "$PTX_OUT" \
    && ! grep -q '\.local' "$PTX_OUT"; then
    ok "render_gpu_kernel_ptx_zero_spills"
else
    bad "render_gpu_kernel_ptx_zero_spills" "$(cat "$TMPDIR/ptx.log")"
fi

WGSL_OUT="$TMPDIR/trace_spheres_gpu.wgsl"
if (ulimit -c 0; nice -n 19 ionice -c 3 "$GLORIOUS" wgsl --library "$LIB" \
    "$ROOT/packages/apps/glorious_render/gpu_kernel.glorious" -o "$WGSL_OUT" > "$TMPDIR/wgsl.log" 2>&1) \
    && grep -q '@compute' "$WGSL_OUT" \
    && grep -q 'fn trace_spheres_gpu' "$WGSL_OUT"; then
    ok "render_gpu_kernel_wgsl"
else
    bad "render_gpu_kernel_wgsl" "$(cat "$TMPDIR/wgsl.log")"
fi

echo "=== APPS SUITE: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
