#!/usr/bin/env bash
# Comprehensive end-to-end test suite for the standalone `glorious-verify` tool
# and `glorious-build verify` hook:
#   - Pure-Glorious CIC Kernel v2 (hash-consing, memoization, Proj, StringLit,
#     Quot, lean4export v2, strict positivity, universe checks, Prop large-elim,
#     strict axiom gate rejecting sorryAx/Lean.trustCompiler/Lean.ofReduceBool)
#   - Full Core-IR -> Lean 4 + CIC Extractor (pure call graphs, struct/enum/Option/
#     Result/tuples/match/bitvec, &mut state-passing, CompCert Glorious.Mem model,
#     #[verify::requires/ensures/lean/mem] attributes)
#   - Zero-Lean attribute-driven `check`, `extract`, `update-certs`, and `glorious-build verify`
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

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-verify-tool-ci.XXXXXX")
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

echo "=== [1/8] Zero-unsafe audit & native builds (glorious-verify + glorious-build) ==="
if find "$root/packages/tools/verify" -name '*.glorious' -print0 | xargs -0 sed 's|//.*||' | grep -n '\bunsafe\b'; then
    bad "zero-unsafe audit" "found forbidden unsafe keyword in packages/tools/verify/"
else
    ok "zero unsafe in packages/tools/verify/"
fi

mkdir -p "$root/build/bootstrap"
vbin="${GLORIOUS_VERIFY_BIN:-$root/build/bootstrap/glorious-verify}"
if [ ! -x "$vbin" ]; then
    ulimit -c 0
    nice -n 19 ionice -c 3 sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/verify" verify "$vbin"
fi
ok "glorious-verify ready ($vbin)"

bbin="${GLORIOUS_BUILD_BIN:-$root/build/bootstrap/glorious-build}"
if [ ! -x "$bbin" ]; then
    ulimit -c 0
    nice -n 19 ionice -c 3 sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/build" build "$bbin"
fi
ok "glorious-build ready ($bbin)"

echo "=== [2/8] Pure-Glorious CIC Kernel v2 Self-Test (20/20 Accept + Adversarial Reject) ==="
st_out=$(timeout 30s "$vbin" selftest 2>&1)
printf '%s\n' "$st_out"
assert_contains "selftest 10/10 + 10/10 v2" "$st_out" "10/10 PASSED (5 accept + 5 adversarial reject) + 10/10 v2 kernel checks"
assert_contains "v2 Expr::Proj" "$st_out" "PASS [v2 accept 1/4]"
assert_contains "v2 StringLit" "$st_out" "PASS [v2 accept 2/4]"
assert_contains "v2 Quot.lift" "$st_out" "PASS [v2 accept 3/4]"
assert_contains "v2 lean4export parser" "$st_out" "PASS [v2 accept 4/4]"
assert_contains "v2 strict positivity reject" "$st_out" "PASS [v2 reject 1/6]"
assert_contains "v2 inductive universe reject" "$st_out" "PASS [v2 reject 2/6]"
assert_contains "v2 Prop large elim reject" "$st_out" "PASS [v2 reject 3/6]"
assert_contains "v2 sorryAx reject" "$st_out" "PASS [v2 reject 4/6]"
assert_contains "v2 trustCompiler/ofReduceBool reject" "$st_out" "PASS [v2 reject 5/6]"
assert_contains "v2 unlisted axiom reject" "$st_out" "PASS [v2 reject 6/6]"

echo "=== [3/8] Full Core-IR -> Lean 4 Extraction (structs, enums, Option, Result, tuples, bitvec, &mut, topo call graph, specs) ==="
rb_src="$root/packages/tools/verify/examples/ring_buf.glorious"
ext_lean="$tmp/Extracted.lean"
ext_out=$(timeout 30s "$vbin" extract "$rb_src" -o "$ext_lean" --library "$GLORIOUS_LIBRARY" 2>&1)
printf '%s\n' "$ext_out"
assert_contains "extract summary" "$ext_out" "EXTRACTED: 12 function(s)"
ext_txt=$(cat "$ext_lean")
assert_contains "extracted struct Cursor" "$ext_txt" "structure Cursor where"
assert_contains "extracted enum Status" "$ext_txt" "inductive Status where"
assert_contains "extracted push_index" "$ext_txt" "def push_index (head : Nat) (cap : Nat) : Nat :="
assert_contains "extracted push_index_spec" "$ext_txt" "def push_index_spec (head : Nat) (cap : Nat) : Prop :="
assert_contains "extracted requires/ensures implication" "$ext_txt" "(cap > 0) → ((push_index head cap) < cap)"
assert_contains "extracted topo callee next_slot" "$ext_txt" "def next_slot (head : Nat) (cap : Nat) : Nat :="
assert_contains "extracted topo caller double_step" "$ext_txt" "next_slot (next_slot head cap) cap"
assert_contains "extracted enum match" "$ext_txt" "| Status.Active"
assert_contains "extracted Option match" "$ext_txt" "| Option.some"
assert_contains "extracted Result match" "$ext_txt" "| Except.error"
assert_contains "extracted tuple swap" "$ext_txt" "(p.2, p.1)"
assert_contains "extracted bitvec ops" "$ext_txt" "&&&"
assert_contains "extracted &mut scalar state-passing" "$ext_txt" "def inc_counter (c : Nat) (d : Nat) : Nat × Nat :="
assert_contains "extracted &mut struct state-passing" "$ext_txt" "def advance_cursor (c : Cursor) (step : Nat) : Nat × Cursor :="
assert_contains "extracted inc_counter_spec" "$ext_txt" "def inc_counter_spec (c : Nat) (d : Nat) : Prop :="

echo "=== [4/8] Zero-Lean Attribute-Driven Verification (pure push_index + &mut inc_counter) ==="
# Run with minimal PATH (no lean/elan!) to prove ZERO Lean is needed for `check`
chk_out=$(env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$rb_src" 2>&1)
printf '%s\n' "$chk_out"
assert_contains "zero-Lean check push_index binding" "$chk_out" "PASS binding \`push_index\` == certificate \`push_index\` (structurally identical)"
assert_contains "zero-Lean check &mut inc_counter binding" "$chk_out" "PASS binding \`inc_counter\` == certificate \`inc_counter\` (structurally identical)"
assert_contains "zero-Lean check VERIFIED 2 obligations" "$chk_out" "VERIFIED: 2 #[verify::lean] obligation(s)"

echo "=== [5/8] CompCert-Style Glorious.Mem Raw-Pointer Extraction & UB Verification ==="
cat > "$tmp/raw_mem.glorious" <<'EOF'
use std::intrinsics::*;
#[verify::mem]
#[verify::ensures(result == v + 1)]
pub fn raw_rw(v: usize) -> usize {
    unsafe {
        let p: *mut usize = ptr_mut_at(mem_alloc(8, 8));
        overwrite(ptr_mut_ref(p), v + 1);
        let r: usize = read_out(ptr_ref(p));
        mem_free(ptr_mut_address(p));
        r
    }
}

#[verify::mem]
pub fn raw_arr_rw(v: usize) -> usize {
    unsafe {
        let base = mem_alloc(16, 8);
        let p0: *mut usize = ptr_mut_at(base);
        let p1: *mut usize = ptr_mut_at(base + 8);
        overwrite(ptr_mut_ref(p0), v);
        overwrite(ptr_mut_ref(p1), v + 10);
        let r = read_out(ptr_ref(p0)) + read_out(ptr_ref(p1));
        mem_free(base);
        r
    }
}

pub fn bad_oob(v: usize) -> usize {
    unsafe {
        let base = mem_alloc(8, 8);
        let p_oob: *mut usize = ptr_mut_at(base + 8);
        overwrite(ptr_mut_ref(p_oob), v);
        mem_free(base);
        v
    }
}

pub fn bad_uaf(v: usize) -> usize {
    unsafe {
        let p: *mut usize = ptr_mut_at(mem_alloc(8, 8));
        overwrite(ptr_mut_ref(p), v);
        mem_free(ptr_mut_address(p));
        let r: usize = read_out(ptr_ref(p));
        r
    }
}

pub fn bad_double_free() -> usize {
    unsafe {
        let base = mem_alloc(8, 8);
        mem_free(base);
        mem_free(base);
        0
    }
}

pub fn bad_misaligned(v: usize) -> usize {
    unsafe {
        let base = mem_alloc(16, 8);
        let p_bad: *mut usize = ptr_mut_at(base + 1);
        overwrite(ptr_mut_ref(p_bad), v);
        mem_free(base);
        v
    }
}

pub fn main() -> () {
    let _ = raw_rw(5);
    let _ = raw_arr_rw(5);
    let _ = bad_oob(1);
    let _ = bad_uaf(1);
    let _ = bad_double_free();
    let _ = bad_misaligned(1);
    ()
}
EOF

# Pure mode (without --mem) must reject raw memory ops on unannotated `bad_oob`
assert_fails_with "reject raw-ptr without --mem" "pass --mem" \
    timeout 30s "$vbin" emit-lean "$tmp/raw_mem.glorious" --fn bad_oob --library "$GLORIOUS_LIBRARY"

# --mem mode extracts all 6 raw-pointer functions + GloriousMem.lean prelude
mem_lean="$tmp/ExtractedMem.lean"
mem_out=$(timeout 30s "$vbin" extract "$tmp/raw_mem.glorious" --mem -o "$mem_lean" --library "$GLORIOUS_LIBRARY" 2>&1)
printf '%s\n' "$mem_out"
assert_contains "extract --mem 6 functions" "$mem_out" "EXTRACTED: 6 function(s)"
if [ -f "$tmp/GloriousMem.lean" ]; then
    ok "emitted reusable GloriousMem.lean alongside ExtractedMem.lean"
else
    bad "GloriousMem.lean" "expected $tmp/GloriousMem.lean to be emitted"
fi
mem_txt=$(cat "$mem_lean")
assert_contains "mem model MemM alloc/store/load/free" "$mem_txt" "Glorious.MemM.alloc"
assert_contains "mem model ptrOffset" "$mem_txt" "Glorious.Mem.ptrOffset"
assert_contains "mem model raw_rw_spec" "$mem_txt" "def raw_rw_spec (v : Nat) (m : Glorious.Mem) : Prop :="

echo "=== [6/8] Live Lean 4 Verification (Extracted.lean + Mem Refinement + Negative UB Rejection) ==="
LEAN_BIN=""
if command -v lean >/dev/null 2>&1; then
    LEAN_BIN=$(command -v lean)
elif [ -x "$HOME/.elan/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/bin/lean"
fi

if [ -n "$LEAN_BIN" ]; then
    echo "Detected live Lean: $("$LEAN_BIN" --version)"
    timeout 30s "$LEAN_BIN" "$ext_lean"
    ok "live Lean 4 type-checked Extracted.lean (all 12 defs + structs + enums + specs)"

    # Prove auto-generated specs push_index_spec & inc_counter_spec in live Lean 4!
    cat "$ext_lean" > "$tmp/Proofs.lean"
    cat >> "$tmp/Proofs.lean" <<'EOF'

theorem push_index_correct (head cap : Nat) : push_index_spec head cap := by
  intro hcap
  exact Nat.mod_lt (head + 1) hcap

theorem inc_counter_correct (c d : Nat) : inc_counter_spec c d := by
  rfl

theorem advance_cursor_correct (c : Cursor) (step : Nat) (hcap : c.cap > 0) :
    (advance_cursor c step).1 < c.cap ∧ (advance_cursor c step).2.head = (advance_cursor c step).1 := by
  constructor
  · exact Nat.mod_lt (c.head + step) hcap
  · rfl
EOF
    timeout 30s "$LEAN_BIN" "$tmp/Proofs.lean"
    ok "live Lean 4 proved push_index_spec, inc_counter_spec, and &mut advance_cursor_correct"

    # Prove GloriousMem.lean + raw_rw/raw_arr_rw UB-freedom & pure-spec refinement + UB detection!
    timeout 30s "$LEAN_BIN" "$tmp/GloriousMem.lean"
    ok "live Lean 4 type-checked standalone GloriousMem.lean"

    cat "$mem_lean" > "$tmp/MemProofs.lean"
    cat >> "$tmp/MemProofs.lean" <<'EOF'

theorem raw_rw_refines_spec (v : Nat) (m : Glorious.Mem) :
    (raw_rw v m).map Prod.fst = some (v + 1) := by
  simp [raw_rw, Glorious.MemM.bind, Glorious.MemM.alloc, Glorious.MemM.store,
        Glorious.MemM.load, Glorious.MemM.free, Glorious.MemM.pure,
        Glorious.Mem.alloc, Glorious.Mem.store, Glorious.Mem.load, Glorious.Mem.free]

theorem raw_arr_rw_refines_spec (v : Nat) (m : Glorious.Mem) :
    (raw_arr_rw v m).map Prod.fst = some (v + (v + 10)) := by
  simp [raw_arr_rw, Glorious.MemM.bind, Glorious.MemM.alloc, Glorious.MemM.store,
        Glorious.MemM.load, Glorious.MemM.free, Glorious.MemM.pure, Glorious.Mem.ptrOffset,
        Glorious.Mem.alloc, Glorious.Mem.store, Glorious.Mem.load, Glorious.Mem.free]

theorem bad_oob_is_ub (v : Nat) (m : Glorious.Mem) : bad_oob v m = none := by
  simp [bad_oob, Glorious.MemM.bind, Glorious.MemM.alloc, Glorious.MemM.store,
        Glorious.Mem.ptrOffset, Glorious.Mem.alloc, Glorious.Mem.store]

theorem bad_uaf_is_ub (v : Nat) (m : Glorious.Mem) : bad_uaf v m = none := by
  simp [bad_uaf, Glorious.MemM.bind, Glorious.MemM.alloc, Glorious.MemM.store,
        Glorious.MemM.load, Glorious.MemM.free,
        Glorious.Mem.alloc, Glorious.Mem.store, Glorious.Mem.load, Glorious.Mem.free]

theorem bad_double_free_is_ub (m : Glorious.Mem) : bad_double_free m = none := by
  simp [bad_double_free, Glorious.MemM.bind, Glorious.MemM.alloc, Glorious.MemM.free,
        Glorious.Mem.alloc, Glorious.Mem.free]

theorem bad_misaligned_is_ub (v : Nat) (m : Glorious.Mem) : bad_misaligned v m = none := by
  simp [bad_misaligned, Glorious.MemM.bind, Glorious.MemM.alloc, Glorious.MemM.store,
        Glorious.Mem.ptrOffset, Glorious.Mem.alloc, Glorious.Mem.store]
EOF
    timeout 30s "$LEAN_BIN" "$tmp/MemProofs.lean"
    ok "live Lean 4 proved raw_rw & raw_arr_rw UB-free + pure-spec refinement AND OOB/UAF/double-free/misaligned = none (UB)"

    # Negative Lean test: attempting to prove OOB/UAF/double-free is UB-free MUST be rejected by Lean!
    for bad_fn in bad_oob bad_uaf; do
        cat "$mem_lean" > "$tmp/Neg_${bad_fn}.lean"
        cat >> "$tmp/Neg_${bad_fn}.lean" <<EOF
theorem false_ub_free : (${bad_fn} 1 Glorious.Mem.empty).isSome = true := by decide
EOF
        assert_fails_with "Lean rejects false UB-freedom of $bad_fn" "is false" timeout 30s "$LEAN_BIN" "$tmp/Neg_${bad_fn}.lean"
    done
    cat "$mem_lean" > "$tmp/Neg_df.lean"
    cat >> "$tmp/Neg_df.lean" <<'EOF'
theorem false_df_free : (bad_double_free Glorious.Mem.empty).isSome = true := by decide
EOF
    assert_fails_with "Lean rejects false UB-freedom of bad_double_free" "is false" timeout 30s "$LEAN_BIN" "$tmp/Neg_df.lean"
else
    echo "NOTE: lean not installed locally; skipping live Lean 4 sub-checks"
fi

echo "=== [7/8] Adversarial Security & Tamper Tests (Drift, Cert Tamper, Forbidden Axioms, Ariadne Diagnostics) ==="
cp "$root/packages/tools/verify/examples/ring_buf.gproof" "$tmp/ring_buf.gproof"
cp "$root/packages/tools/verify/examples/inc_counter.gproof" "$tmp/inc_counter.gproof"

# 7a. 1-token code drift on pure push_index -> Ariadne diagnostic + drift rejection
sed 's/(head + 1) % cap/(head + 2) % cap/' "$rb_src" > "$tmp/drift_push.glorious"
assert_fails_with "1-token drift push_index" "CODE-VS-PROOF DRIFT DETECTED" \
    env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$tmp/drift_push.glorious"
drift_out=$(env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$tmp/drift_push.glorious" 2>&1 || true)
assert_contains "Ariadne diagnostic box-drawing" "$drift_out" "Error[V0007]"

# 7b. 1-token code drift on &mut inc_counter
sed 's/\*c = \*c + d;/*c = *c + d + 1;/' "$rb_src" > "$tmp/drift_mut.glorious"
assert_fails_with "1-token drift &mut inc_counter" "CODE-VS-PROOF DRIFT DETECTED" \
    env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$tmp/drift_mut.glorious"

# 7c. 1-token .gproof tamper (claim push_index 7 8 = 1 instead of 0)
sed 's/^#EA 36 35 6$/#EA 36 35 7/' "$tmp/ring_buf.gproof" > "$tmp/tamper_rb.gproof"
assert_fails_with "1-token .gproof tamper" "CERTIFICATE REJECTED by CIC kernel" \
    timeout 30s "$vbin" check "$rb_src" --fn push_index --cert "$tmp/tamper_rb.gproof" --library "$GLORIOUS_LIBRARY"

# 7d. Forbidden axioms: sorryAx, Lean.trustCompiler, Lean.ofReduceBool, unlisted custom axiom
for bad_ax in sorryAx Lean.trustCompiler Lean.ofReduceBool evil_custom_axiom; do
    cat > "$tmp/ax_${bad_ax}.gproof" <<EOF
#PRELUDE
#NS 1 0 ${bad_ax}
#ES 1 0
#AX 1 1
EOF
    # Handle dotted names cleanly
    if printf '%s' "$bad_ax" | grep -q '\.'; then
        p1="${bad_ax%%.*}"
        p2="${bad_ax#*.}"
        cat > "$tmp/ax_${bad_ax}.gproof" <<EOF
#PRELUDE
#NS 1 0 ${p1}
#NS 2 1 ${p2}
#ES 1 0
#AX 2 1
EOF
    fi
    assert_fails_with "reject axiom $bad_ax (pure CIC)" "rejected by strict" \
        timeout 30s "$vbin" check "$rb_src" --fn push_index --cert "$tmp/ax_${bad_ax}.gproof" --library "$GLORIOUS_LIBRARY"
    assert_fails_with "reject axiom $bad_ax (even with --allow-standard-axioms)" "rejected by strict" \
        timeout 30s "$vbin" check "$rb_src" --fn push_index --cert "$tmp/ax_${bad_ax}.gproof" --allow-standard-axioms --library "$GLORIOUS_LIBRARY"
done

# 7e. Standard axiom `propext`: rejected in default PureCIC, allowed ONLY with --allow-standard-axioms
cat "$tmp/ring_buf.gproof" > "$tmp/with_propext.gproof"
cat >> "$tmp/with_propext.gproof" <<'EOF'
#NS 99 0 propext
#ES 99 0
#AX 99 99
EOF
assert_fails_with "propext rejected in default PureCIC mode" "rejected by strict pure-CIC axiom gate" \
    timeout 30s "$vbin" check "$rb_src" --fn push_index --cert "$tmp/with_propext.gproof" --library "$GLORIOUS_LIBRARY"
px_ok=$(timeout 30s "$vbin" check "$rb_src" --fn push_index --cert "$tmp/with_propext.gproof" --allow-standard-axioms --library "$GLORIOUS_LIBRARY" 2>&1)
assert_contains "propext allowed with --allow-standard-axioms" "$px_ok" "VERIFIED:"

# 7f. Missing theorem requested by #[verify::lean(theorem = "no_such_thm")]
sed 's/push_index_wrap_at_last/no_such_thm/' "$rb_src" > "$tmp/missing_thm.glorious"
assert_fails_with "missing #[verify::lean(theorem=...)]" "required theorem \`no_such_thm\` not found" \
    env PATH=/usr/bin:/bin GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" check "$tmp/missing_thm.glorious"

echo "=== [8/8] update-certs (with & without Lean) + glorious-build verify Hook ==="
# 8a. update-certs with NO lean installed -> clear actionable message
mkdir -p "$tmp/no_lean_home"
assert_fails_with "update-certs without lean" "not found in PATH" \
    env PATH=/usr/bin:/bin HOME="$tmp/no_lean_home" LEAN="" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" \
    timeout 30s "$vbin" update-certs "$rb_src" -o "$tmp/NoLeanExt.lean"

# 8b. update-certs with live Lean -> extract + Lean 4 check + cert check
if [ -n "$LEAN_BIN" ]; then
    uc_out=$(env LEAN="$LEAN_BIN" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$vbin" update-certs "$rb_src" -o "$tmp/UpdatedExt.lean" 2>&1)
    printf '%s\n' "$uc_out"
    assert_contains "update-certs Lean checked" "$uc_out" "PASS Lean 4 checked"
    assert_contains "update-certs certs verified" "$uc_out" "VERIFIED: 2 #[verify::lean] obligation(s)"
fi

# 8c. glorious-build verify dispatch hook on a real Glorious package
pkg="$tmp/demo_pkg"
mkdir -p "$pkg/src"
cat > "$pkg/Glorious.toml" <<'EOF'
[package]
name = "demo_verify"
version = "0.1.0"
entry = "src/main.glorious"
EOF
cp "$rb_src" "$pkg/src/main.glorious"
cp "$root/packages/tools/verify/examples/ring_buf.gproof" "$pkg/src/ring_buf.gproof"
cp "$root/packages/tools/verify/examples/inc_counter.gproof" "$pkg/src/inc_counter.gproof"

gb_out=$(cd "$pkg" && env PATH=/usr/bin:/bin GLORIOUS_VERIFY="$vbin" GLORIOUS_LIBRARY="$GLORIOUS_LIBRARY" timeout 30s "$bbin" verify 2>&1)
printf '%s\n' "$gb_out"
assert_contains "glorious-build verify VERIFIED" "$gb_out" "VERIFIED: 2 #[verify::lean] obligation(s)"
assert_contains "glorious-build verify status" "$gb_out" "Verified demo_verify"

echo ""
echo "=== Result: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
