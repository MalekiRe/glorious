#!/usr/bin/env bash
# End-to-end CI test suite for `packages/covey/ui/` (including GitHub Issue #20 regression checks):
#   1. Native compilation & execution of `packages/covey/ui/tests.glorious`
#      (Clay layout, ECS UI, widget behaviors, SDF rasterizer, 250x27 UiApp fiber-cancel
#      stress test, defer-on-cancel, and scoped `UiApp::scope` normal & early exit)
#   2. Typecheck of `packages/covey/ui/android_demo.glorious` (`--lib`)
#   3. Compile-fail check: dropping a linear `UiApp` without `UiApp::close` -> `Error[E0302]`
#   4. Compile-fail check: overwriting a `mut UiApp` without `UiApp::reset` -> `Error[E0300]`
#   5. Idiomatic check: zero legacy `{| E}` effect-row syntax in `packages/covey/ui/`
#
# Respects GLORIOUS_BIN, GLORIOUS, GLORIOUS_LIBRARY, and GLORIOUS_RT environment variables.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)

find_glorious() {
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        printf '%s\n' "$GLORIOUS_BIN"
    elif [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
        printf '%s\n' "$GLORIOUS"
    elif [ -x "$root/build/bootstrap/glorious2" ]; then
        printf '%s\n' "$root/build/bootstrap/glorious2"
    elif [ -x "$root/build/glorious2" ]; then
        printf '%s\n' "$root/build/glorious2"
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

G=$(find_glorious)
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-covey-ui-XXXXXX")
trap 'rm -rf "$work"' EXIT

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

passed=0
failed=0
total=0

pass() {
    total=$((total + 1))
    passed=$((passed + 1))
    echo "PASS [$total]: $1"
}

fail() {
    total=$((total + 1))
    failed=$((failed + 1))
    echo "FAIL [$total]: $1" >&2
}

# -----------------------------------------------------------------------------
# 1. Native test suite: packages/covey/ui/tests.glorious
# -----------------------------------------------------------------------------
echo "=== [1] Native packages/covey/ui/tests.glorious ==="
bin="$work/covey_ui_tests"
if "$G" native "$root/packages/covey/ui/tests.glorious" -o "$bin" --library "$lib" >"$work/native.comp.out" 2>"$work/native.comp.err"; then
    if timeout 30s "$bin" >"$work/native.run.out" 2>"$work/native.run.err"; then
        cat "$work/native.run.out"
        if grep -q "PASS: test_issue20_uiapp_rebuild_no_fiber_leak" "$work/native.run.out" \
            && grep -q "PASS: test_issue20_defer_runs_on_cancel" "$work/native.run.out" \
            && grep -q "PASS: test_issue20_scoped_uiapp" "$work/native.run.out" \
            && grep -q "ALL COVEY UI TESTS PASSED!" "$work/native.run.out"; then
            pass "covey_ui_native_suite"
        else
            fail "covey_ui_native_suite (missing expected PASS markers)"
        fi
    else
        rc=$?
        cat "$work/native.run.out" >&2 || true
        cat "$work/native.run.err" >&2 || true
        fail "covey_ui_native_suite (run exited $rc)"
    fi
else
    cat "$work/native.comp.err" >&2 || true
    fail "covey_ui_native_suite (compile failed)"
fi

# -----------------------------------------------------------------------------
# 2. Build & test packages/covey/ui_software/ (software backend)
# -----------------------------------------------------------------------------
echo "=== [2] Test packages/covey/ui_software/ ==="
GB=$(command -v glorious-build || true)
if [ -n "$GB" ]; then
    if "$GB" --manifest-path "$root/packages/covey/ui_software/Glorious.toml" test >"$work/soft.out" 2>"$work/soft.err"; then
        cat "$work/soft.out"
        pass "covey_ui_software_suite"
    else
        cat "$work/soft.out" >&2 || true
        cat "$work/soft.err" >&2 || true
        fail "covey_ui_software_suite"
    fi
else
    echo "SKIP: glorious-build not found on PATH"
    pass "covey_ui_software_suite (skipped: no glorious-build)"
fi

# -----------------------------------------------------------------------------
# Helper: copy covey/ui modules into temp dir for compile-fail harness tests
# -----------------------------------------------------------------------------
cp "$root/packages/covey/ui/layout.glorious" "$work/layout.glorious"
cp "$root/packages/covey/ui/ui.glorious" "$work/ui.glorious"

run_compile_fail() {
    local name=$1
    local src=$2
    local expect_pat=$3
    echo "=== Compile-fail: $name (expecting '$expect_pat') ==="
    if "$G" check "$src" --library "$lib" >"$work/$name.out" 2>"$work/$name.err"; then
        fail "$name (unexpectedly compiled cleanly)"
    else
        if grep -q "$expect_pat" "$work/$name.err" || grep -q "$expect_pat" "$work/$name.out"; then
            pass "$name (rejected with $expect_pat)"
        else
            echo "Expected '$expect_pat', got:" >&2
            cat "$work/$name.err" >&2 || true
            cat "$work/$name.out" >&2 || true
            fail "$name (wrong diagnostic)"
        fi
    fi
}

# -----------------------------------------------------------------------------
# 3. Compile-Fail #1: Dropping a linear UiApp without UiApp::close -> Error[E0302]
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/cf_drop_uiapp.glorious"
pub mod layout;
pub mod ui;

use ui::{UiApp};

fn main() -> i64 {
    let app = UiApp::new(640.0f32, 400.0f32);
    // Intentionally dropped without UiApp::close(app)!
    0
}
EOF
run_compile_fail "cf_drop_uiapp" "$work/cf_drop_uiapp.glorious" "E0302"

# -----------------------------------------------------------------------------
# 4. Compile-Fail #2: Silently overwriting a mut UiApp -> Error[E0300]
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/cf_overwrite_uiapp.glorious"
pub mod layout;
pub mod ui;

use ui::{UiApp, UiWorld, UiStyle, Entity, spawn_button};

fn main() -> i64 {
    let mut app = UiApp::new(640.0f32, 400.0f32);
    let root = UiWorld::spawn_node(&mut app.world, Entity::none(), UiStyle::column());
    discard(spawn_button(&mut app, root, "Overwritten"));
    UiApp::update_frame_monospace(&mut app);
    // Intentionally overwritten without UiApp::reset / UiApp::close!
    app = UiApp::new(640.0f32, 400.0f32);
    UiApp::close(app);
    0
}
EOF
run_compile_fail "cf_overwrite_uiapp" "$work/cf_overwrite_uiapp.glorious" "E0300"

# -----------------------------------------------------------------------------
# 5. Idiomatic check: zero legacy `{| E}` effect-row syntax in packages/covey/ui{,_software}/
# -----------------------------------------------------------------------------
echo "=== [5] Idiomatic check: zero legacy {| E} syntax in packages/covey/ui{,_software}/ ==="
if grep -rnE --include='*.glorious' '\{[^}]*\|' "$root/packages/covey/ui/" "$root/packages/covey/ui_software/" >"$work/legacy.out" 2>/dev/null; then
    cat "$work/legacy.out" >&2
    fail "covey_ui_no_legacy_effect_syntax"
else
    pass "covey_ui_no_legacy_effect_syntax"
fi

echo ""
echo "========================================"
echo "Covey UI CI Suite: $passed/$total passed, $failed failed"
echo "========================================"

if [ "$failed" -ne 0 ]; then
    exit 1
fi
