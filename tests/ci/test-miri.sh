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

echo "=== [3/3] CLI smoke & Tree Borrows end-to-end tests ==="
tmp="$(mktemp -d "${TMPDIR:-/tmp}/glorious-miri-ci.XXXXXX")"
cleanup() { rm -rf "$tmp"; }
trap cleanup EXIT

# Generate compact GLLOAD images matching compiler/vm/src/image.rs for CLI testing.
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

LAY_I64 = b"\x00" + nat(8) + b"\x01"

def instr_mem(op: int, xs) -> bytes:
    return b"\x10" + bytes([op]) + atoms(xs)

def instr_mem_lay(op: int, lay: bytes, xs) -> bytes:
    return b"\x10" + bytes([op]) + lay + atoms(xs)

def instr_ret(a: bytes) -> bytes:
    return b"\x03" + a

def instr_int_op(op: int, width: int, xs) -> bytes:
    # Instr::Op(0) -> Rhs::Prim(1) -> tag 47 -> op -> zigzag(width) -> atoms
    return b"\x00\x01" + bytes([47, op]) + zigzag_int(width) + atoms(xs)

def instr_cast(a: bytes) -> bytes:
    # Instr::Op(0) -> Rhs::Prim(1) -> tag 45 (Cast) -> bits(0) -> into(0) -> atoms([a])
    return b"\x00\x01" + bytes([45]) + zigzag_int(0) + b"\x00" + atoms([a])

def instr_place(var: int, path) -> bytes:
    return b"\x00\x03" + nat(var) + nat(len(path)) + b"".join(nat(p) for p in path)

def instr_closure(fn_idx: int, caps) -> bytes:
    return b"\x00\x04" + nat(fn_idx) + atoms(caps)

def instr_cell_i64(init: bytes, thunk: bytes) -> bytes:
    # Instr::Cell(20 = laid, non-tail) -> size(8), align(8), LAY_I64, init, thunk
    return bytes([20]) + nat(8) + nat(8) + LAY_I64 + init + thunk

def instr_lend(uniq: int, r: bytes, thunk: bytes, pre=(), post=()) -> bytes:
    # Instr::Lend(19) -> uniq (0=&T, 1=&mut T, 2=&UnsafeCell<T>), r, thunk, pre, post
    return bytes([19, uniq]) + r + thunk + atoms(pre) + atoms(post)

def write_program(path: str, fns) -> None:
    buf = bytearray(b"GLLOAD")
    buf += nat(0)  # names
    buf += nat(len(fns))
    for fn_name, _ in fns:
        b = fn_name.encode("utf-8")
        buf += nat(len(b)) + b
    buf += nat(len(fns))
    for _, instrs in fns:
        buf += nat(len(instrs)) + b"".join(instrs)
    for _ in fns:
        buf += nat(0)  # starts: None
    buf += nat(len(fns) - 1)  # main = last function
    buf += nat(0)  # drops
    buf += nat(0)  # statics
    with open(path, "wb") as f:
        f.write(buf)

def write_image(path: str, fn_name: str, instrs) -> None:
    write_program(path, [(fn_name, instrs)])

# MemOp tags from image.rs:
# 5=Alloc, 6=Free, 7=ReadBits, 8=WriteBits, 10=LoadL, 11=StoreL, 19=AddressOf, 22=AllocUnset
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

# ---- Tree Borrows End-to-End Programs ----

# 9. Valid concurrent shared borrows (&i64, &i64) -> 42 + 42 = 84
write_program(os.path.join(out_dir, "tb_valid_shared.glload"), [
    ("escape", [instr_ret(atom_var(0))]),
    ("owner", [
        instr_closure(0, []),                                    # var 1: escape
        instr_lend(0, atom_var(0), atom_var(1)),                 # var 2: s1 (&i64)
        instr_lend(0, atom_var(0), atom_var(1)),                 # var 3: s2 (&i64)
        instr_mem_lay(10, LAY_I64, [atom_var(2)]),               # var 4: *s1 (42)
        instr_mem_lay(10, LAY_I64, [atom_var(3)]),               # var 5: *s2 (42)
        instr_int_op(0, 64, [atom_var(4), atom_var(5)]),         # var 6: 84
        instr_ret(atom_var(6)),
    ]),
    ("main", [
        instr_closure(1, []),
        instr_cell_i64(atom_int(42), atom_var(0)),
        instr_ret(atom_var(1)),
    ]),
])

# 10. Valid two-phase borrow (Reserved survives foreign read before first write) -> 77
write_program(os.path.join(out_dir, "tb_valid_two_phase.glload"), [
    ("escape", [instr_ret(atom_var(0))]),
    ("owner", [
        instr_closure(0, []),                                    # var 1: escape
        instr_lend(1, atom_var(0), atom_var(1)),                 # var 2: r_mut (Reserved)
        instr_mem_lay(10, LAY_I64, [atom_var(0)]),               # var 3: foreign read via root (Reserved survives!)
        instr_mem_lay(11, LAY_I64, [atom_var(2), atom_int(77)]), # var 4: first write -> Active
        instr_mem_lay(10, LAY_I64, [atom_var(2)]),               # var 5: read r_mut -> 77
        instr_ret(atom_var(5)),
    ]),
    ("main", [
        instr_closure(1, []),
        instr_cell_i64(atom_int(10), atom_var(0)),
        instr_ret(atom_var(1)),
    ]),
])

# 11. Valid mutable reborrow chain (&mut x -> &mut *r -> write -> parent read/write -> root read) -> 333
write_program(os.path.join(out_dir, "tb_valid_reborrow_chain.glload"), [
    ("leaf", [
        instr_mem_lay(11, LAY_I64, [atom_var(0), atom_int(111)]),
        instr_ret(atom_int(0)),
    ]),
    ("mid", [
        instr_closure(0, []),                                    # var 1: leaf
        instr_lend(1, atom_var(0), atom_var(1)),                 # var 2: &mut *r1 -> writes 111
        instr_mem_lay(10, LAY_I64, [atom_var(0)]),               # var 3: parent read (111)
        instr_mem_lay(11, LAY_I64, [atom_var(0), atom_int(222)]),# var 4: parent write (222)
        instr_ret(atom_var(3)),                                  # returns 111
    ]),
    ("owner", [
        instr_closure(1, []),                                    # var 1: mid
        instr_lend(1, atom_var(0), atom_var(1)),                 # var 2: 111
        instr_mem_lay(10, LAY_I64, [atom_var(0)]),               # var 3: root read (222)
        instr_int_op(0, 64, [atom_var(2), atom_var(3)]),         # var 4: 333
        instr_ret(atom_var(4)),
    ]),
    ("main", [
        instr_closure(2, []),
        instr_cell_i64(atom_int(1), atom_var(0)),
        instr_ret(atom_var(1)),
    ]),
])

# 12. Valid UnsafeCell interior mutability (&UnsafeCell<i64> -> sibling *mut i64 writes) -> 200
write_program(os.path.join(out_dir, "tb_valid_unsafe_cell.glload"), [
    ("cell_user", [
        instr_mem(19, [atom_var(0), atom_int(0)]),               # var 1: PtrMut(p1)
        instr_place(1, [0]),                                     # var 2: p1
        instr_mem(19, [atom_var(0), atom_int(0)]),               # var 3: PtrMut(p2)
        instr_place(3, [0]),                                     # var 4: p2
        instr_mem(8, [atom_var(2), atom_int(64), atom_int(100)]),# *p1 = 100
        instr_mem(8, [atom_var(4), atom_int(64), atom_int(200)]),# *p2 = 200
        instr_mem(7, [atom_var(2), atom_int(64)]),               # var 7: *p1 -> 200
        instr_ret(atom_var(7)),
    ]),
    ("owner", [
        instr_closure(0, []),
        instr_lend(2, atom_var(0), atom_var(1)),                 # uniq=2: &UnsafeCell<i64>
        instr_ret(atom_var(2)),
    ]),
    ("main", [
        instr_closure(1, []),
        instr_cell_i64(atom_int(5), atom_var(0)),
        instr_ret(atom_var(1)),
    ]),
])

# 13. UB: Aliasing &mut references (r1 = &mut x, r2 = &mut x, write r1, write r2) -> aliasing-violation
write_program(os.path.join(out_dir, "tb_ub_aliasing_mut.glload"), [
    ("escape", [instr_ret(atom_var(0))]),
    ("owner", [
        instr_closure(0, []),                                    # var 1: escape
        instr_lend(1, atom_var(0), atom_var(1)),                 # var 2: r1 (&mut)
        instr_lend(1, atom_var(0), atom_var(1)),                 # var 3: r2 (&mut)
        instr_mem_lay(11, LAY_I64, [atom_var(2), atom_int(11)]), # write r1 (disables r2!)
        instr_mem_lay(11, LAY_I64, [atom_var(3), atom_int(22)]), # write r2 -> UB!
        instr_ret(atom_int(0)),
    ]),
    ("main", [
        instr_closure(1, []),
        instr_cell_i64(atom_int(0), atom_var(0)),
        instr_ret(atom_var(1)),
    ]),
])

# 14. UB: Write through shared &i64 cast via AddressOf + transmute (Prim::Cast) to *mut i64 -> write-through-shared-ref
write_program(os.path.join(out_dir, "tb_ub_write_through_shared.glload"), [
    ("bad_writer", [
        instr_mem(19, [atom_var(0), atom_int(0)]),               # var 1: PtrMut from &i64
        instr_place(1, [0]),                                     # var 2: addr
        instr_cast(atom_var(2)),                                 # var 3: transmute(addr) preserves Frozen ancestor!
        instr_mem(8, [atom_var(3), atom_int(64), atom_int(999)]),# write -> UB!
        instr_mem(7, [atom_var(3), atom_int(64)]),               # var 5: 999 (when --miri-no-tree-borrows)
        instr_ret(atom_var(5)),
    ]),
    ("owner", [
        instr_closure(0, []),
        instr_lend(0, atom_var(0), atom_var(1)),                 # uniq=0: &i64 (Frozen)
        instr_ret(atom_var(2)),
    ]),
    ("main", [
        instr_closure(1, []),
        instr_cell_i64(atom_int(5), atom_var(0)),
        instr_ret(atom_var(1)),
    ]),
])

# 15. UB: Raw *mut mutation while shared r = &x is live, then read *r -> aliasing-violation (Disabled)
write_program(os.path.join(out_dir, "tb_ub_raw_mut_invalidates_shared.glload"), [
    ("escape", [instr_ret(atom_var(0))]),
    ("owner", [
        instr_mem(19, [atom_var(0), atom_int(0)]),               # var 1: PtrMut
        instr_place(1, [0]),                                     # var 2: raw_p
        instr_closure(0, []),                                    # var 3: escape
        instr_lend(0, atom_var(0), atom_var(3)),                 # var 4: r (&i64, Frozen)
        instr_mem(8, [atom_var(2), atom_int(64), atom_int(777)]),# raw write -> disables r!
        instr_mem_lay(10, LAY_I64, [atom_var(4)]),               # read *r -> UB!
        instr_ret(atom_var(6)),
    ]),
    ("main", [
        instr_closure(1, []),
        instr_cell_i64(atom_int(1), atom_var(0)),
        instr_ret(atom_var(1)),
    ]),
])

# 16. UB: Protector violation during function call (foreign write while &mut arg is protected)
write_program(os.path.join(out_dir, "tb_ub_protector.glload"), [
    ("callee", [
        # var 0: protected &mut i64; var 1: captured raw_p
        instr_mem(8, [atom_var(1), atom_int(64), atom_int(55)]), # foreign write invalidates protected &mut -> UB!
        instr_ret(atom_int(0)),
    ]),
    ("owner", [
        instr_mem(19, [atom_var(0), atom_int(0)]),               # var 1: PtrMut
        instr_place(1, [0]),                                     # var 2: raw_p
        instr_closure(0, [atom_var(2)]),                         # var 3: callee(cap: raw_p)
        instr_lend(1, atom_var(0), atom_var(3)),                 # Lend(&mut) installs protector!
        instr_ret(atom_var(4)),
    ]),
    ("main", [
        instr_closure(1, []),
        instr_cell_i64(atom_int(9), atom_var(0)),
        instr_ret(atom_var(1)),
    ]),
])
PYEOF

expect_miri_ok() {
    local img="$1"
    local expected_out="$2"
    shift 2
    local out
    out="$(timeout 30s "$vm" "$@" "$img")"
    if [ "$out" != "$expected_out" ]; then
        echo "FAIL: expected $(basename "$img") ($*) output '$expected_out', got '$out'" >&2
        exit 1
    fi
    echo "  PASS: $(basename "$img") ($*) -> $expected_out"
}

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
    echo "  PASS: $(basename "$img") ($*) -> $expected_tag"
}

# Core memory/provenance/init/leak checks
expect_miri_ok "$tmp/valid.glload" "42" --miri --miri-check-leaks
expect_miri_ub "$tmp/uaf.glload"         "error\[miri::use-after-free\]"     --miri
expect_miri_ub "$tmp/double_free.glload" "error\[miri::double-free\]"        --miri
expect_miri_ub "$tmp/oob.glload"         "error\[miri::out-of-bounds\]"      --miri
expect_miri_ub "$tmp/forged.glload"      "error\[miri::invalid-provenance\]" --miri
expect_miri_ub "$tmp/unaligned.glload"   "error\[miri::unaligned-access\]"   --miri
expect_miri_ub "$tmp/uninit.glload"      "error\[miri::uninitialized-read\]" --miri
expect_miri_ok "$tmp/leak.glload"  "99" --miri
expect_miri_ub "$tmp/leak.glload"        "error\[miri::memory-leak\]"        --miri --miri-check-leaks

# Tree Borrows valid programs (must pass under default --miri and explicit --miri-tree-borrows)
expect_miri_ok "$tmp/tb_valid_shared.glload"         "84"  --miri --miri-check-leaks
expect_miri_ok "$tmp/tb_valid_two_phase.glload"      "77"  --miri --miri-tree-borrows --miri-check-leaks
expect_miri_ok "$tmp/tb_valid_reborrow_chain.glload" "333" --miri --miri-tree-borrows --miri-check-leaks
expect_miri_ok "$tmp/tb_valid_unsafe_cell.glload"    "200" --miri --miri-tree-borrows --miri-check-leaks

# Tree Borrows UB programs (must be caught under default --miri)
expect_miri_ub "$tmp/tb_ub_aliasing_mut.glload"               "error\[miri::aliasing-violation\]"       --miri
expect_miri_ub "$tmp/tb_ub_write_through_shared.glload"       "error\[miri::write-through-shared-ref\]" --miri
expect_miri_ub "$tmp/tb_ub_raw_mut_invalidates_shared.glload" "error\[miri::aliasing-violation\]"       --miri
expect_miri_ub "$tmp/tb_ub_protector.glload"                  "error\[miri::aliasing-violation\]"       --miri

# Tree Borrows opt-out flag (--miri-no-tree-borrows)
expect_miri_ok "$tmp/tb_ub_write_through_shared.glload" "999" --miri --miri-no-tree-borrows

echo "MIRI_CI_ALL_OK"
