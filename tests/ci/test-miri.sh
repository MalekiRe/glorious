#!/usr/bin/env bash
# End-to-end verification suite for glorious-vm --miri strict UB checker mode.
set -euo pipefail

root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"

ulimit -c 0

echo "=== [1/3] Cargo unit tests (compiler/vm) ==="
nice -n 19 ionice -c 3 cargo test --manifest-path compiler/vm/Cargo.toml

echo "=== [2/3] Cargo release build (compiler/vm) ==="
nice -n 19 ionice -c 3 cargo build --release --manifest-path compiler/vm/Cargo.toml

vm="$root/compiler/vm/target/release/glorious-vm"
if [ ! -x "$vm" ]; then
    echo "FAIL: glorious-vm release binary not found at $vm" >&2
    exit 1
fi

echo "=== [3/3] CLI smoke tests for --miri and --miri-check-leaks ==="
tmp="$(mktemp -d "${TMPDIR:-/tmp}/glorious-miri-ci.XXXXXX")"
cleanup() { rm -rf "$tmp"; }
trap cleanup EXIT

# Generate compact GLLOAD images matching compiler/vm/src/image.rs for CLI smoke testing.
python3 - "$tmp" << 'PYEOF'
import os, sys

out_dir = sys.argv[1]

def nat(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7f
        n >>= 7
        if n == 0:
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)

def zigzag_int(n: int) -> bytes:
    z = (n << 1) if n >= 0 else (((-(n + 1)) << 1) | 1)
    return nat(z)

def atom_var(i: int) -> bytes:
    return b"\x00" + nat(i)

def atom_int(n: int) -> bytes:
    return b"\x01" + zigzag_int(n)

def atoms(xs) -> bytes:
    return nat(len(xs)) + b"".join(xs)

def instr_mem(op: int, xs) -> bytes:
    return b"\x10" + bytes([op]) + atoms(xs)

def instr_ret(a: bytes) -> bytes:
    return b"\x03" + a

def instr_int_op(op: int, width: int, xs) -> bytes:
    # Instr::Op(0) -> Rhs::Prim(1) -> tag 47 -> op -> zigzag(width) -> atoms
    return b"\x00\x01" + bytes([47, op]) + zigzag_int(width) + atoms(xs)

def write_image(path: str, fn_name: str, instrs) -> None:
    buf = bytearray(b"GLLOAD")
    buf += nat(0)                               # names
    buf += nat(1) + nat(len(fn_name)) + fn_name.encode("utf-8")  # fn_names
    buf += nat(1)                               # 1 code body
    buf += nat(len(instrs)) + b"".join(instrs)  # instructions
    buf += nat(1)                               # starts: Some(0) -> 0 + 1
    buf += nat(0)                               # main = 0
    buf += nat(0)                               # drops
    buf += nat(0)                               # statics
    with open(path, "wb") as f:
        f.write(buf)

# MemOp tags from image.rs:
# 5=Alloc, 6=Free, 7=ReadBits, 8=WriteBits, 22=AllocUnset
# IntOp tags: 0=Add

# 1. Clean valid program: alloc(8,8), write 42, read back, free, ret 42
write_image(os.path.join(out_dir, "valid.glload"), "main", [
    instr_mem(5, [atom_int(8), atom_int(8)]),
    instr_mem(8, [atom_var(0), atom_int(64), atom_int(42)]),
    instr_mem(7, [atom_var(0), atom_int(64)]),
    instr_mem(6, [atom_var(0)]),
    instr_ret(atom_var(2)),
])

# 2. Use-After-Free
write_image(os.path.join(out_dir, "uaf.glload"), "uaf_smoke", [
    instr_mem(5, [atom_int(8), atom_int(8)]),
    instr_mem(6, [atom_var(0)]),
    instr_mem(7, [atom_var(0), atom_int(64)]),
    instr_ret(atom_var(2)),
])

# 3. Double-Free
write_image(os.path.join(out_dir, "double_free.glload"), "df_smoke", [
    instr_mem(5, [atom_int(8), atom_int(8)]),
    instr_mem(6, [atom_var(0)]),
    instr_mem(6, [atom_var(0)]),
    instr_ret(atom_int(0)),
])

# 4. Out-of-Bounds
write_image(os.path.join(out_dir, "oob.glload"), "oob_smoke", [
    instr_mem(5, [atom_int(8), atom_int(8)]),
    instr_int_op(0, 64, [atom_var(0), atom_int(8)]),
    instr_mem(7, [atom_var(1), atom_int(64)]),
    instr_ret(atom_var(2)),
])

# 5. Invalid Provenance (forged integer)
write_image(os.path.join(out_dir, "forged.glload"), "forged_smoke", [
    instr_mem(7, [atom_int(0x12340000), atom_int(64)]),
    instr_ret(atom_var(0)),
])

# 6. Unaligned Access
write_image(os.path.join(out_dir, "unaligned.glload"), "align_smoke", [
    instr_mem(5, [atom_int(16), atom_int(8)]),
    instr_int_op(0, 64, [atom_var(0), atom_int(1)]),
    instr_mem(7, [atom_var(1), atom_int(64)]),
    instr_ret(atom_var(2)),
])

# 7. Uninitialized Read (AllocUnset)
write_image(os.path.join(out_dir, "uninit.glload"), "uninit_smoke", [
    instr_mem(22, [atom_int(16), atom_int(8)]),
    instr_mem(7, [atom_var(0), atom_int(64)]),
    instr_ret(atom_var(1)),
])

# 8. Memory Leak
write_image(os.path.join(out_dir, "leak.glload"), "leak_smoke", [
    instr_mem(5, [atom_int(32), atom_int(8)]),
    instr_ret(atom_int(99)),
])
PYEOF

# 1. Valid image must pass both --miri and --miri --miri-check-leaks with output "42"
out="$(timeout 30s "$vm" --miri --miri-check-leaks "$tmp/valid.glload")"
if [ "$out" != "42" ]; then
    echo "FAIL: expected valid.glload output '42', got '$out'" >&2
    exit 1
fi
echo "  PASS: valid.glload (--miri --miri-check-leaks) -> 42"

expect_miri_ub() {
    local img="$1"
    local expected_tag="$2"
    shift 2
    local errfile="$tmp/stderr.txt"
    set +e
    timeout 30s "$vm" "$@" "$img" > /dev/null 2> "$errfile"
    local rc=$?
    set -e
    if [ "$rc" -ne 2 ]; then
        echo "FAIL: expected exit code 2 for $(basename "$img"), got $rc" >&2
        cat "$errfile" >&2
        exit 1
    fi
    if ! grep -q "$expected_tag" "$errfile"; then
        echo "FAIL: expected '$expected_tag' in stderr for $(basename "$img"), got:" >&2
        cat "$errfile" >&2
        exit 1
    fi
    echo "  PASS: $(basename "$img") -> $expected_tag"
}

expect_miri_ub "$tmp/uaf.glload"         "error\[miri::use-after-free\]"    --miri
expect_miri_ub "$tmp/double_free.glload" "error\[miri::double-free\]"       --miri
expect_miri_ub "$tmp/oob.glload"         "error\[miri::out-of-bounds\]"     --miri
expect_miri_ub "$tmp/forged.glload"      "error\[miri::invalid-provenance\]" --miri
expect_miri_ub "$tmp/unaligned.glload"   "error\[miri::unaligned-access\]"  --miri
expect_miri_ub "$tmp/uninit.glload"      "error\[miri::uninitialized-read\]" --miri

# Leak passes without --miri-check-leaks and fails with --miri-check-leaks
out_leak="$(timeout 30s "$vm" --miri "$tmp/leak.glload")"
if [ "$out_leak" != "99" ]; then
    echo "FAIL: expected leak.glload without --miri-check-leaks to print '99', got '$out_leak'" >&2
    exit 1
fi
echo "  PASS: leak.glload (--miri without leak check) -> 99"
expect_miri_ub "$tmp/leak.glload"        "error\[miri::memory-leak\]"       --miri --miri-check-leaks

echo "MIRI_CI_ALL_OK"
