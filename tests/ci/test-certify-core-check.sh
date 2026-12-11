#!/usr/bin/env bash
# End-to-end Milestone 1 CI suite:
#   - Zero-Lean verification of live `compiler/stage2/formal/core_check.glorious`
#     (13 #[verify::lean] obligations, 1,012 real pure-CIC decls exported from Lean 4)
#   - Multi-domain code-vs-proof drift detection (linearity, scope, closure-drop)
#   - Adversarial .gproof tampering & strict pure-CIC axiom gate (sorryAx / propext)
#   - Live Lean 4 `glorious-verify update-certs` full regeneration + CIC kernel re-check
#   - Native compilation & execution of live `compiler/stage2/formal/core_check.glorious`
set -euo pipefail

export SKIP_GPU=1

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
else
    G="$root/build/bootstrap/glorious2"
fi
export GLORIOUS="$G"
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"

if [ ! -x "$G" ]; then
    echo "FAIL: compiler binary not found at $G" >&2
    exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-certify-core-check.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

rt="${GLORIOUS_RT:-}"
if [ -z "$rt" ] && [ -f "$root/compiler/runtime/libglorious_rt.a" ] && [ ! "$root/compiler/runtime/libglorious_rt.a" -ot "$G" ]; then
    rt="$root/compiler/runtime/libglorious_rt.a"
elif [ -z "$rt" ] && [ -f "$root/build/libglorious_rt.a" ] && [ ! "$root/build/libglorious_rt.a" -ot "$G" ]; then
    rt="$root/build/libglorious_rt.a"
elif [ -z "$rt" ]; then
    echo "=== Building temporary libglorious_rt.a in $tmp ==="
    rt="$tmp/libglorious_rt.a"
    ulimit -c 0
    nice -n 19 ionice -c 3 env SKIP_GPU=1 GLORIOUSC="$G" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" \
        sh "$root/compiler/runtime/build.sh" "$rt"
fi
export GLORIOUS_RT="$rt"
export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$root/build/tools-cache}"

pass=0
fail=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1: $2" >&2; }

assert_contains() {
    local name=$1 haystack=$2 needle=$3
    if printf '%s\n' "$haystack" | grep -Fq -- "$needle"; then
        ok "$name"
    else
        bad "$name" "missing expected substring: $needle"
        printf '%s\n' "$haystack" >&2
    fi
}

assert_fails_with() {
    local name=$1 needle=$2
    shift 2
    set +e
    local out
    out=$("$@" 2>&1)
    local rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        ok "$name (exit $rc)"
        assert_contains "$name diag" "$out" "$needle"
    else
        bad "$name" "expected non-zero exit, got 0"
        printf '%s\n' "$out" >&2
    fi
}

mkdir -p "$root/build/bootstrap"
vbin="${GLORIOUS_VERIFY_BIN:-$root/build/bootstrap/glorious-verify}"
if [ ! -x "$vbin" ]; then
    ulimit -c 0
    nice -n 19 ionice -c 3 sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/verify" verify "$vbin"
fi
ok "glorious-verify ready ($vbin)"

cc_src="$root/compiler/stage2/formal/core_check.glorious"

echo "=== [1/5] Zero-Lean Pure-CIC Verification of Live compiler/stage2/formal/core_check.glorious ==="
chk_out=$(env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$cc_src" 2>&1)
printf '%s\n' "$chk_out"
assert_contains "zero-Lean check VERIFIED 13 obligations" "$chk_out" "VERIFIED: 13 #[verify::lean] obligation(s)"
for fn in use_satisfies use_meet use_may_copy use_may_drop use_must_use check_use_count \
          check_span_bounds check_var_in_scope check_ctor_and_data_idx \
          check_op_resumption_oneshot check_handler_arm_arity check_lend_borrow_sig \
          check_closure_drop_sig; do
    assert_contains "binding verified: $fn" "$chk_out" "PASS binding \`$fn\` == certificate \`$fn\`"
done

echo "=== [2/5] Code-vs-Proof Drift Detection on Live core_check (Zero Lean!) ==="
mkdir -p "$tmp/drift/proofs"
cp "$root/compiler/stage2/formal/proofs"/*.gproof "$tmp/drift/proofs/"

# 2a. Linearity drift: loosen Affine max_uses <= 1 -> max_uses <= 2
sed 's/max_uses <= 1/max_uses <= 2/' "$cc_src" > "$tmp/drift/core_check_lin.glorious"
assert_fails_with "drift: loosen linearity max_uses<=1" "CODE-VS-PROOF DRIFT DETECTED" \
    env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$tmp/drift/core_check_lin.glorious"

# 2b. Scope drift: loosen var_idx < depth -> var_idx <= depth
sed 's/var_idx < depth/var_idx <= depth/' "$cc_src" > "$tmp/drift/core_check_scope.glorious"
assert_fails_with "drift: loosen scope var_idx<depth" "CODE-VS-PROOF DRIFT DETECTED" \
    env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$tmp/drift/core_check_scope.glorious"

# 2c. Closure drop-destructor drift: mutate drop_caps == 0 -> drop_caps != 0
sed 's/drop_caps == 0/drop_caps != 0/' "$cc_src" > "$tmp/drift/core_check_drop.glorious"
assert_fails_with "drift: mutate closure drop_caps==0" "CODE-VS-PROOF DRIFT DETECTED" \
    env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$tmp/drift/core_check_drop.glorious"

# 2d. Handler arm arity drift: mutate op_params + 1 -> op_params + 2
sed 's/op_params + 1/op_params + 2/' "$cc_src" > "$tmp/drift/core_check_handler.glorious"
assert_fails_with "drift: mutate handler arm op_params+1" "CODE-VS-PROOF DRIFT DETECTED" \
    env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$tmp/drift/core_check_handler.glorious"

echo "=== [3/5] Certificate Tamper Rejection (Zero Lean!) ==="
cp "$root/compiler/stage2/formal/proofs/check_var_in_scope.gproof" "$tmp/tamper_scope.gproof"
# Flip the last #THM proof expression id to a wrong id (1)
sed -i 's/^\(#THM [0-9]* [0-9]*\) [0-9]*$/\1 1/' "$tmp/tamper_scope.gproof"
assert_fails_with "tampered real .gproof rejected by CIC kernel" "CERTIFICATE REJECTED by CIC kernel" \
    env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$cc_src" --fn check_var_in_scope --cert "$tmp/tamper_scope.gproof"

echo "=== [4/5] Live Lean 4 ExportGproof Pure-CIC Gate & Full update-certs Regeneration ==="
LEAN_BIN=""
if command -v lean >/dev/null 2>&1; then
    LEAN_BIN=$(command -v lean)
elif [ -x "$HOME/.elan/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/bin/lean"
fi

if [ -n "$LEAN_BIN" ]; then
    exporter="$root/packages/tools/verify/lean/ExportGproof.lean"

    # 4a. ExportGproof MUST reject sorryAx
    cat > "$tmp/bad_sorry.lean" <<'EOF'
def f_bad (n : Nat) : Nat := n
theorem f_bad_sorry (n : Nat) : f_bad n = n + 1 := sorry
EOF
    assert_fails_with "ExportGproof rejects sorryAx" "REJECTED forbidden unsound axiom" \
        timeout 30s "$LEAN_BIN" --run "$exporter" --file "$tmp/bad_sorry.lean" \
        --theorem f_bad_sorry --bind f_bad f_bad --out "$tmp/bad_sorry.gproof"

    # 4b. ExportGproof MUST reject propext under default pure-CIC policy
    cat > "$tmp/bad_propext.lean" <<'EOF'
def f_px (n : Nat) : Nat := n
theorem f_px_thm : (True = (True ∧ True)) := propext ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
EOF
    assert_fails_with "ExportGproof rejects propext under pure CIC" "REJECTED axiom \`propext\`" \
        timeout 30s "$LEAN_BIN" --run "$exporter" --file "$tmp/bad_propext.lean" \
        --theorem f_px_thm --bind f_px f_px --out "$tmp/bad_propext.gproof"

    # 4c. Full end-to-end `glorious-verify update-certs` regeneration from scratch in temp dir!
    regen="$tmp/regen"
    mkdir -p "$regen/proofs"
    cp "$cc_src" "$regen/core_check.glorious"
    cp "$root/compiler/stage2/formal/proofs/CoreCheckProofs.lean" "$regen/proofs/CoreCheckProofs.lean"
    uc_out=$(env LEAN="$LEAN_BIN" GLORIOUS_EXPORT_GPROOF="$exporter" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" \
        timeout 60s "$vbin" update-certs "$regen/core_check.glorious" -o "$regen/proofs/Extracted.lean" 2>&1)
    printf '%s\n' "$uc_out"
    assert_contains "update-certs Lean checked Extracted.lean" "$uc_out" "PASS Lean 4 checked"
    assert_contains "update-certs exported all 13 .gproof certs" "$uc_out" "EXPORTED 13 .gproof cert(s)"
    assert_contains "update-certs pure-Glorious CIC verified all 13" "$uc_out" "VERIFIED: 13 #[verify::lean] obligation(s)"

    # Confirm all 13 regenerated .gproof files exist & pass ZERO-Lean check
    regen_chk=$(env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" \
        timeout 30s "$vbin" check "$regen/core_check.glorious" 2>&1)
    assert_contains "regenerated .gproofs pass ZERO-Lean check" "$regen_chk" "VERIFIED: 13 #[verify::lean] obligation(s)"
else
    echo "NOTE: lean not installed locally; skipping live Lean 4 export regeneration sub-checks"
fi

echo "=== [5/5] Native Compile & Execute Live Certified core_check.glorious ==="
ulimit -c 0
nice -n 19 ionice -c 3 "$G" native "$cc_src" -o "$tmp/core_check_bin" --library "$GLORIOUS_LIBRARY"
timeout 30s "$tmp/core_check_bin"
ok "native build & run certified compiler/stage2/formal/core_check.glorious"

echo ""
echo "=== Result: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
