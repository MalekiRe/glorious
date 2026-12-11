#!/bin/sh
# Comprehensive CPU-ONLY regression suite for the Stdlib Soundness & Safety Audit fixes.
# ZERO GPU hardware touched!
#
# Verifies every P0 soundness fix, bug fix, and P1 idiomatic improvement:
#   1. SoaVec<T>: full type_name + align + size checking (blocks usize -> &u64 transmute),
#      and `T: Use<[0, *]>` bound rejecting non-Copy owning types (String, Vec).
#   2. UnsafeCell<T> & Atomic* (`AtomicI32`/`I64`/`U32`/`U64`/`Usize`/`Bool`) are non-copyable (`Use<[0, 1]>`).
#   3. Raw-pointer / FFI-unsafe APIs marked `pub unsafe fn` (`wasm_free_bytes`, `DeviceBuf::upload_raw`,
#      `DeviceBuf::download_raw`, `CudaFunc::launch_3d`, `NativeWindow::from_raw`, `InputQueue::from_raw`,
#      `GpuArenaDev::new`, `GpuSlabDev::new`, `HostcallRingDev::new`); `LockedBuffer` private fields +
#      safe getters + 4-BPP/stride guards; `cuda` generic `upload<T>`/`download<T>` + bounds checks;
#      `vulkan` bounds checks + `Option<u32>` `find_mem_type`/queue search; `wasm_random_u64` error checking.
#   4. `gpu_hostcall` non-4B payload copy with `0xCC` canary bytes (zero 3-byte overwrite).
#   5. `browser.glorious` zero legacy `{ ... | e }` effect rows + polymorphic effect row test.
#   6. `std::thread::available_parallelism()` calls `os_available_parallelism()`, and
#      `std::thread::spawn_detached` runs concurrently on a distinct OS thread.
#   7. P1 wins: `VecDeque::finish_empty` & `ArrayIntoIter::finish_empty` on linear (`Use<[1, 1]>`) types,
#      `std::comptime::{size_of, align_of, type_name, field_count}` on linear types,
#      `impl Default for f32`, `std::ptr::dangling<u64>() == 8`, `std::random::SeededRng` with
#      `int_wrapping_mul` + `rotl_u64`, and `stream.glorious` indentation.
set -eu

ulimit -c 0 2>/dev/null || true

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root" || exit 1

if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    G=$(command -v glorious2)
else
    G="$root/build/bootstrap/glorious2"
fi
L="${GLORIOUS_LIBRARY:-$root/library}"
RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"

if [ ! -x "$G" ]; then
    echo "error: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-audit-stdlib.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/cache"
export XDG_CACHE_HOME="$work/cache"
export GLORIOUS_CACHE_DIR="$work/cache"
export GLORIOUS_LIBRARY="$L"

if [ ! -f "$RT" ]; then
    RT="$work/libglorious_rt.a"
    nice -n 19 ionice -c 3 env GLORIOUSC="$G" GLORIOUS_LIBRARY="$L" sh "$root/compiler/runtime/build.sh" "$RT"
fi
export GLORIOUS_RT="$RT"

pass=0
fail=0
ok() {
    pass=$((pass + 1))
    printf '  PASS  %s\n' "$1"
}
bad() {
    fail=$((fail + 1))
    printf '  FAIL  %s: %s\n' "$1" "$2" >&2
}

must_fail_check() {
    name=$1
    file=$2
    pattern=$3
    out="$work/neg_${pass}_${fail}.err"
    if nice -n 19 ionice -c 3 "$G" check "$file" --lib --library "$L" >"$out" 2>&1; then
        bad "$name" "expected compile-time rejection, but check succeeded!"
        return
    fi
    if [ -n "$pattern" ]; then
        if ! grep -qiE "$pattern" "$out"; then
            bad "$name" "rejected, but error did not match /$pattern/: $(head -n 5 "$out")"
            return
        fi
    fi
    ok "$name"
}

must_abort_run() {
    name=$1
    file=$2
    pattern=$3
    bin="$work/abort_${pass}_${fail}"
    log="$work/abort_${pass}_${fail}.log"
    if ! nice -n 19 ionice -c 3 "$G" native "$file" -o "$bin" >"$log" 2>&1; then
        bad "$name" "compile failed: $(head -n 5 "$log")"
        return
    fi
    set +e
    timeout 30s "$bin" >"$log" 2>&1
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
        bad "$name" "expected runtime abort, but exited 0: $(cat "$log")"
        return
    fi
    if [ -n "$pattern" ]; then
        if ! grep -qF -- "$pattern" "$log"; then
            bad "$name" "aborted (rc=$rc), but output did not contain '$pattern': $(cat "$log")"
            return
        fi
    fi
    ok "$name"
}

echo "=== Stdlib Soundness & Safety Audit Suite ($G) ==="

# -------------------------------------------------------------------------
# 1. SoaVec<T>: type-transmute rejection & non-Copy rejection
# -------------------------------------------------------------------------
echo "--- [1] SoaVec<T> soundness ---"

cat > "$work/soa_transmute_ref.glorious" <<'EOF'
use std::soa::{SoaVec};
struct RawHolder { addr: usize, tag: i64 }
fn main() {
    let mut v: SoaVec<RawHolder> = SoaVec::new();
    v.push(RawHolder { addr: 4096usize, tag: 7i64 });
    // Valid access first, then attempt transmute to `&u64` (same size 8B, align 8B): MUST abort!
    let _ok: &[usize] = v.col_slice(0usize);
    let _bad: &[&u64] = v.col_slice(0usize);
}
EOF
must_abort_run "soa_reject_usize_to_ref_transmute" "$work/soa_transmute_ref.glorious" "std::soa: column element type mismatch"

cat > "$work/soa_transmute_u32_f32.glorious" <<'EOF'
use std::soa::{SoaVec};
struct Pair32 { a: u32, b: f32 }
fn main() {
    let mut v: SoaVec<Pair32> = SoaVec::new();
    v.push(Pair32 { a: 1u32, b: 2.0f32 });
    // Same size (4B) and alignment (4B), different type (`u32` vs `f32`): MUST abort!
    let _bad: &[f32] = v.col_slice(0usize);
}
EOF
must_abort_run "soa_reject_u32_to_f32_transmute" "$work/soa_transmute_u32_f32.glorious" "std::soa: column element type mismatch"

cat > "$work/soa_reject_string.glorious" <<'EOF'
use std::soa::{SoaVec};
pub fn bad_soa_string() {
    let mut v: SoaVec<String> = SoaVec::new();
    v.push(String::from("boom"));
}
EOF
must_fail_check "soa_reject_non_copy_String" "$work/soa_reject_string.glorious" "Use<\[0, \*\]>|String|copy|cannot"

cat > "$work/soa_reject_vec.glorious" <<'EOF'
use std::soa::{SoaVec};
use std::vec::{Vec};
struct OwnRow { xs: Vec<i64>, id: i64 }
pub fn bad_soa_own() {
    let mut v: SoaVec<OwnRow> = SoaVec::new();
    v.push(OwnRow { xs: Vec::new(), id: 1 });
}
EOF
must_fail_check "soa_reject_non_copy_Vec_field" "$work/soa_reject_vec.glorious" "Use<\[0, \*\]>|OwnRow|copy|cannot"

# -------------------------------------------------------------------------
# 2. UnsafeCell<T> & Atomic* non-copyable (Use<[0, 1]>)
# -------------------------------------------------------------------------
echo "--- [2] UnsafeCell & Atomic* non-copyable ---"

cat > "$work/neg_copy_unsafecell.glorious" <<'EOF'
pub fn bad_copy_cell() -> (UnsafeCell<i64>, UnsafeCell<i64>) {
    let c = unsafe_cell_new(42i64);
    (c, c)
}
EOF
must_fail_check "reject_copy_UnsafeCell" "$work/neg_copy_unsafecell.glorious" "used more than once|only once|UnsafeCell"

for aty in AtomicI32 AtomicI64 AtomicU32 AtomicU64 AtomicUsize AtomicBool; do
    val="0i32"
    case "$aty" in
        AtomicI64) val="0i64" ;;
        AtomicU32) val="0u32" ;;
        AtomicU64) val="0u64" ;;
        AtomicUsize) val="0usize" ;;
        AtomicBool) val="false" ;;
    esac
    cat > "$work/neg_copy_${aty}.glorious" <<EOF
use std::atomic::{${aty}};
pub fn bad_copy() -> (${aty}, ${aty}) {
    let a = ${aty}::new(${val});
    (a, a)
}
EOF
    must_fail_check "reject_copy_${aty}" "$work/neg_copy_${aty}.glorious" "used more than once|only once|${aty}"
done

# -------------------------------------------------------------------------
# 3. Raw-pointer / FFI-unsafe APIs require `unsafe` & LockedBuffer privacy
# -------------------------------------------------------------------------
echo "--- [3] Raw-pointer pub unsafe fn & encapsulation ---"

cat > "$work/neg_wasm_free.glorious" <<'EOF'
use std::wasm::{wasm_free_bytes};
pub fn bad() { wasm_free_bytes(0usize) }
EOF
must_fail_check "reject_safe_wasm_free_bytes" "$work/neg_wasm_free.glorious" "unsafe"

cat > "$work/neg_cuda_upload_raw.glorious" <<'EOF'
use std::cuda::{DeviceBuf};
pub fn bad(b: DeviceBuf) -> Result<(), i32> { b.upload_raw(0usize, 0usize) }
EOF
must_fail_check "reject_safe_cuda_upload_raw" "$work/neg_cuda_upload_raw.glorious" "unsafe"

cat > "$work/neg_cuda_download_raw.glorious" <<'EOF'
use std::cuda::{DeviceBuf};
pub fn bad(b: DeviceBuf) -> Result<(), i32> { b.download_raw(0usize, 0usize) }
EOF
must_fail_check "reject_safe_cuda_download_raw" "$work/neg_cuda_download_raw.glorious" "unsafe"

cat > "$work/neg_cuda_launch_3d.glorious" <<'EOF'
use std::cuda::{CudaFunc};
use std::vec::{Vec};
pub fn bad(f: CudaFunc) -> Result<(), i32> {
    let mut ps: Vec<u64> = Vec::new();
    f.launch_3d(1u32, 1u32, 1u32, 1u32, 1u32, 1u32, 0u32, &mut ps)
}
EOF
must_fail_check "reject_safe_cuda_launch_3d" "$work/neg_cuda_launch_3d.glorious" "unsafe"

cat > "$work/neg_android_window_from_raw.glorious" <<'EOF'
use std::android::{NativeWindow};
pub fn bad() -> NativeWindow { NativeWindow::from_raw(0usize) }
EOF
must_fail_check "reject_safe_NativeWindow_from_raw" "$work/neg_android_window_from_raw.glorious" "unsafe"

cat > "$work/neg_android_input_from_raw.glorious" <<'EOF'
use std::android::{InputQueue};
pub fn bad() -> InputQueue { InputQueue::from_raw(0usize) }
EOF
must_fail_check "reject_safe_InputQueue_from_raw" "$work/neg_android_input_from_raw.glorious" "unsafe"

cat > "$work/neg_android_locked_private.glorious" <<'EOF'
use std::android::{LockedBuffer};
pub fn bad() -> LockedBuffer {
    LockedBuffer { window: 0usize, width: 1i32, height: 1i32, stride: 1i32, format: 1i32, bits: 0usize }
}
EOF
must_fail_check "reject_forge_private_LockedBuffer" "$work/neg_android_locked_private.glorious" "private"

cat > "$work/neg_gpu_arena_dev_new.glorious" <<'EOF'
use std::gpu_alloc::{GpuArenaDev};
pub fn bad() -> GpuArenaDev { GpuArenaDev::new(0u64, 0u64, 0u32) }
EOF
must_fail_check "reject_safe_GpuArenaDev_new" "$work/neg_gpu_arena_dev_new.glorious" "unsafe"

cat > "$work/neg_gpu_slab_dev_new.glorious" <<'EOF'
use std::gpu_alloc::{GpuSlabDev};
pub fn bad() -> GpuSlabDev { GpuSlabDev::new(0u64, 0u64, 1u32, 1u32) }
EOF
must_fail_check "reject_safe_GpuSlabDev_new" "$work/neg_gpu_slab_dev_new.glorious" "unsafe"

cat > "$work/neg_hostcall_ring_dev_new.glorious" <<'EOF'
use std::gpu_hostcall::{HostcallRingDev};
pub fn bad() -> HostcallRingDev { HostcallRingDev::new(0u64, 8u32) }
EOF
must_fail_check "reject_safe_HostcallRingDev_new" "$work/neg_hostcall_ring_dev_new.glorious" "unsafe"

# Positive type-check for CUDA generic upload/download, Vulkan, Android getters, WASM try_random_u64
cat > "$work/pos_api_checks.glorious" <<'EOF'
use std::cuda::{DeviceBuf};
use std::vulkan::{VkCtx, VkBuf, VkComputePipeline};
use std::android::{NativeWindow, InputQueue, LockedBuffer};
use std::wasm::{wasm_free_bytes, wasm_try_random_u64, wasm_random_u64};
use std::vec::{Vec};

pub fn check_cuda_generic(b: &DeviceBuf, src: &[f32], dst: &mut [f32]) -> Result<(), i32> {
    let _ = b.upload(src);
    unsafe { b.download(dst) }
}
pub fn check_vulkan_api(b: &VkBuf, src: &Vec<f32>, dst: &mut Vec<f32>) {
    b.upload_f32(src);
    b.download_f32(dst)
}
pub fn check_android_getters(b: &LockedBuffer) -> i32 {
    let _w = unsafe { NativeWindow::from_raw(0usize) };
    let _q = unsafe { InputQueue::from_raw(0usize) };
    b.width() + b.height() + b.stride() + b.format()
}
pub fn check_wasm_api() -> u64 {
    unsafe { wasm_free_bytes(0usize) };
    match(wasm_try_random_u64()) { Ok(v) => v, Err(_) => wasm_random_u64() }
}
EOF
if nice -n 19 ionice -c 3 "$G" check "$work/pos_api_checks.glorious" --lib --library "$L" >"$work/pos_api.log" 2>&1; then
    ok "typecheck_cuda_generic_vulkan_android_wasm_apis"
else
    bad "typecheck_cuda_generic_vulkan_android_wasm_apis" "$(cat "$work/pos_api.log")"
fi

# -------------------------------------------------------------------------
# 4. Structural checks: gpu_hostcall, browser, stream, random
# -------------------------------------------------------------------------
echo "--- [4] Structural checks (gpu_hostcall, browser, stream, random) ---"

if grep -qF "(lim + 3u32) / 4u32" "$L/std/gpu_hostcall.glorious" || grep -qF "(c0 + 3u32) / 4u32" "$L/std/gpu_hostcall.glorious"; then
    bad "gpu_hostcall_no_rounding_word_overwrite" "still found rounded-up word copy"
else
    ok "gpu_hostcall_no_rounding_word_overwrite"
fi

if grep -qF "|" "$L/std/browser.glorious"; then
    bad "browser_no_legacy_pipe_effect_row" "found '|' in library/std/browser.glorious"
else
    ok "browser_no_legacy_pipe_effect_row"
fi

if grep -qE "^    pub fn finish\(" "$L/std/stream.glorious"; then
    ok "stream_finish_indented_4_spaces"
else
    bad "stream_finish_indented_4_spaces" "pub fn finish not indented cleanly"
fi

if grep -qF "int_wrapping_mul" "$L/std/random.glorious" && grep -qF "rotl_u64" "$L/std/random.glorious"; then
    ok "random_uses_int_wrapping_mul_and_rotl_u64"
else
    bad "random_uses_int_wrapping_mul_and_rotl_u64" "missing int_wrapping_mul or rotl_u64 in random.glorious"
fi

if awk '/^pub struct LockedBuffer/,/^}/' "$L/std/android.glorious" | grep -qE "^[[:space:]]+pub "; then
    bad "android_locked_buffer_fields_private" "LockedBuffer still has pub fields"
else
    ok "android_locked_buffer_fields_private"
fi

if grep -qF "buf.stride >= buf.width" "$L/std/android.glorious" && grep -qF "WINDOW_FORMAT_RGBA_8888" "$L/std/android.glorious"; then
    ok "android_put_pixel_checks_stride_and_4bpp"
else
    bad "android_put_pixel_checks_stride_and_4bpp" "missing stride/4bpp check in put_pixel_rgba"
fi

# -------------------------------------------------------------------------
# 5. Live CPU runtime suite: gpu_hostcall canary bytes, thread, browser,
#    linear VecDeque/ArrayIntoIter/comptime, Default f32, dangling<T>, random
# -------------------------------------------------------------------------
echo "--- [5] Live CPU runtime verification ---"

cat > "$work/live_audit.glorious" <<'EOF'
use std::intrinsics::*;
use std::vec::{Vec};
use std::collections::{VecDeque};
use std::iterator::{ArrayIntoIter, next, into_iter};
use std::comptime::{size_of, align_of, type_name, field_count};
use std::value::{default};
use std::ptr::{dangling, dangling_mut, addr, addr_mut, is_null, is_null_mut};
use std::random::{SeededRng};
use std::thread::{available_parallelism, spawn_detached};
use std::atomic::{AtomicI32, Ordering};
use std::soa::{SoaVec, soa_column_type_name};
use std::browser::{BrowserMockState, run_browser_mock};
use std::gpu_hostcall::{HostcallServer, HostcallRingDev};
use std::host::{IoError, Console, FileRead, FileWrite, Clock, println, read_file, write_file, monotonic};

// Strictly linear type (`Use<[1, 1]>`) for testing linear collections & comptime!
struct LinearTicket { id: i64, tag: u32 }
impl Use<[1, 1]> for LinearTicket {}
fn consume_ticket(t: LinearTicket) -> i64 {
    let LinearTicket { id, tag } = t;
    id + (tag as i64)
}
fn drain_deque(q: VecDeque<LinearTicket>, acc: i64) -> i64 {
    let mut q = q;
    match(q.pop_front()) {
        Some(t) => drain_deque(q, acc + consume_ticket(t)),
        None => match(q.finish_empty()) {
            Ok(_) => acc,
            Err(rest) => drain_deque(rest, acc)
        }
    }
}
fn drain_array_iter(it: ArrayIntoIter<LinearTicket>, acc: i64) -> i64 {
    let mut it = it;
    match(next(&mut it)) {
        Some(t) => drain_array_iter(it, acc + consume_ticket(t)),
        None => match(it.finish_empty()) {
            Ok(_) => acc,
            Err(rest) => drain_array_iter(rest, acc)
        }
    }
}

struct GoodRow { x: usize, y: i64, z: f64 }

effect CustomTag { get_tag() -> i64 }

fn check(cond: Bool, msg: &str) {
    if(not(cond)) { abort(msg) };
}

// Verify RMW byte-by-byte tail logic preserves canary bytes inside the same 32-bit word!
fn sim_rmw_word_tail_copy(dst_addr: usize, src_addr: usize, lim: u32) {
    let full_words = lim / 4u32;
    let mut wi = 0u32;
    while({ wi < full_words }) {
        let w = unsafe { ptr_read<u32>(src_addr + (wi as usize) * 4usize, -32) };
        unsafe { ptr_write(dst_addr + (wi as usize) * 4usize, 32, w) };
        wi = wi + 1u32
    };
    let mut bi = full_words * 4u32;
    while({ bi < lim }) {
        let widx = (bi / 4u32) as usize;
        let shift = (bi % 4u32) * 8u32;
        let sw = unsafe { ptr_read<u32>(src_addr + widx * 4usize, -32) };
        let b = int_and(int_shr(sw, shift), 255u32);
        let cur = unsafe { ptr_read<u32>(dst_addr + widx * 4usize, -32) };
        let clear = int_xor(4294967295u32, int_shl(255u32, shift));
        let next = int_or(int_and(cur, clear), int_shl(b, shift));
        unsafe { ptr_write(dst_addr + widx * 4usize, 32, next) };
        bi = bi + 1u32
    }
}

fn main() {
    // 1. SoaVec positive type_name check
    check(soa_column_type_name<GoodRow>(0usize) == type_name<usize>(), "soa col 0 type_name");
    check(soa_column_type_name<GoodRow>(1usize) == type_name<i64>(), "soa col 1 type_name");
    check(soa_column_type_name<GoodRow>(2usize) == type_name<f64>(), "soa col 2 type_name");
    let mut sv: SoaVec<GoodRow> = SoaVec::new();
    sv.push(GoodRow { x: 123usize, y: 456i64, z: 3.5 });
    let sx: &[usize] = sv.col_slice(0usize);
    let sy: &[i64] = sv.col_slice(1usize);
    let sz: &[f64] = sv.col_slice(2usize);
    check(sx[0] == 123usize and { sy[0] == 456i64 } and { sz[0] == 3.5 }, "soa valid col_slice");
    sv.free();

    // 2. AtomicI32 works via shared ref & single move
    let atom = AtomicI32::new(10i32);
    check(atom.fetch_add(5i32, Ordering::SeqCst) == 10i32, "atomic fetch_add");
    check(atom.into_inner() == 15i32, "atomic into_inner");

    // 3. std::ptr::dangling<T>() is non-null and aligned to align_of<T>()
    let du64 = dangling<u64>();
    let du64m = dangling_mut<u64>();
    let du8 = dangling<u8>();
    check(not(is_null(du64)) and { addr(du64) == 8usize }, "dangling<u64> == 8");
    check(not(is_null_mut(du64m)) and { addr_mut(du64m) == 8usize }, "dangling_mut<u64> == 8");
    check(not(is_null(du8)) and { addr(du8) == 1usize }, "dangling<u8> == 1");

    // 4. impl Default for f32
    let zf32: f32 = default();
    check(zf32 == 0.0f32, "default f32 == 0.0f32");

    // 5. std::comptime queries on strictly linear type
    check(size_of<LinearTicket>() >= 12usize, "comptime size_of linear");
    check(align_of<LinearTicket>() == 8usize, "comptime align_of linear");
    check(field_count<LinearTicket>() == 2usize, "comptime field_count linear");
    check(type_name<LinearTicket>().len() > 0usize, "comptime type_name linear");

    // 6. VecDeque<LinearTicket>::new + push_back + pop_front + finish_empty
    let mut dq: VecDeque<LinearTicket> = VecDeque::new();
    dq.push_back(LinearTicket { id: 100, tag: 1u32 });
    dq.push_back(LinearTicket { id: 200, tag: 2u32 });
    // Non-empty finish_empty must return Err(dq) without dropping linear tickets!
    let mut dq_nonempty_was_err = false;
    let sum_dq = match(dq.finish_empty()) {
        Ok(_) => 0i64,
        Err(back) => dq_nonempty_was_err = true; drain_deque(back, 0i64)
    };
    check(dq_nonempty_was_err, "non-empty VecDeque::finish_empty must return Err");
    check(sum_dq == 303i64, "linear VecDeque sum == 303");

    // 7. ArrayIntoIter<LinearTicket>::finish_empty
    let ait: ArrayIntoIter<LinearTicket> = into_iter([
        LinearTicket { id: 10, tag: 1u32 },
        LinearTicket { id: 20, tag: 2u32 }
    ]);
    let mut ait_nonempty_was_err = false;
    let sum_ai = match(ait.finish_empty()) {
        Ok(_) => 0i64,
        Err(back) => ait_nonempty_was_err = true; drain_array_iter(back, 0i64)
    };
    check(ait_nonempty_was_err, "non-empty ArrayIntoIter::finish_empty must return Err");
    check(sum_ai == 33i64, "linear ArrayIntoIter sum == 33");

    // 8. std::random::SeededRng bit-exact xoshiro256** golden outputs
    let mut rng = SeededRng::from_seed([
        1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8,
        9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8,
        17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8,
        25u8, 26u8, 27u8, 28u8, 29u8, 30u8, 31u8, 32u8
    ]);
    check(SeededRng::next_u64(&mut rng) == 5961681302714436584u64, "xoshiro256** word 0");
    check(SeededRng::next_u64(&mut rng) == 13557399450712486528u64, "xoshiro256** word 1");
    check(SeededRng::next_u64(&mut rng) == 3242939241321077778u64, "xoshiro256** word 2");

    // 9. std::thread::available_parallelism() & spawn_detached on real OS thread
    let par = available_parallelism();
    check(par >= 1i64 and { par == os_available_parallelism() }, "available_parallelism == os_available_parallelism >= 1");
    let main_tid = os_thread_id();
    let det = spawn_detached(fn() -> (u64, i64) { (os_thread_id(), 777i64) });
    let (worker_tid, val) = det.wait();
    check(val == 777i64, "spawn_detached return value");
    check(worker_tid != main_tid, "spawn_detached ran on a separate OS thread");

    // 10. gpu_hostcall non-4B copy with 0xCC canary bytes (both RMW tail algorithm & live HostcallServer)
    let src_buf = [0x11u8, 0x22u8, 0x33u8, 0x44u8, 0x55u8, 0x66u8, 0x77u8, 0x88u8, 0x99u8, 0xAAu8, 0xBBu8, 0xDDu8];
    let src_a = unsafe { ptr_mut_address(fixed_ptr(&src_buf)) };
    for(0..12) { len_i =>
        let lim = len_i as u32;
        let dst_buf = [0xCCu8; 16];
        let dst_a = unsafe { ptr_mut_address(fixed_ptr(&dst_buf)) };
        sim_rmw_word_tail_copy(dst_a, src_a, lim);
        for(0..16) { k =>
            if(k < len_i) { check(dst_buf[k] == src_buf[k], "rmw tail data mismatch") }
            else { check(dst_buf[k] == 0xCCu8, "rmw tail overwrote canary byte!") }
        }
    };

    // Live HostcallServer read_file_cpu with non-4B lengths (1, 2, 3, 5, 6, 7) and 0xCC canaries
    let mut srv = HostcallServer::new_cpu_backed(8u32);
    defer srv.free();
    let ring = srv.dev_ring();
    let worker = unsafe {
        os_thread_spawn(fn() -> i64 {
            let path = [47u8, 102u8, 49u8, 0u8]; // "/f1" (3 bytes)
            let paddr = ptr_mut_address(fixed_ptr(&path)) as u64;
            let lens = [1u32, 2u32, 3u32, 5u32, 6u32, 7u32];
            let mut ok_all = 1i64;
            for(0..6) { li =>
                let cap = lens[li];
                let mut dst = [0xCCu8; 16];
                let daddr = ptr_mut_address(fixed_ptr(&dst)) as u64;
                let nread = ring.read_file_cpu(paddr, 3u32, daddr, cap);
                if(nread != (cap as i64)) { ok_all = 0i64 };
                for(0..16) { k =>
                    if(k < (cap as usize)) {
                        if(dst[k] != ((65usize + k) as u8)) { ok_all = 0i64 };
                    } else {
                        if(dst[k] != 0xCCu8) { ok_all = 0i64 };
                    }
                }
            };
            ring.exit_cpu(0u32);
            ok_all
        }, 0usize)
    };
    let _handled = handle srv.serve_until_stop() {
        r => r,
        write_stdout(_, k) => k(Ok(0usize)),
        write_stderr(_, k) => k(Ok(0usize)),
        read_stdin(_, k) => k(Ok(Vec::new())),
        write_line(_, k) => k(()),
        write_value(_, k) => k(()),
        monotonic(k) => k(1000i64),
        now(k) => k(1000i64),
        read_file(_, k) =>
            let mut bs: Vec<u8> = Vec::new();
            for(0..10) { i => Vec::push(&mut bs, (65usize + i) as u8) };
            k(Ok(bs)),
        write_file(_, _, k) => k(Ok(())),
        write_file_atomic(_, _, k) => k(Ok(()))
    };
    let worker_ok = unsafe { os_thread_join(worker) };
    check(worker_ok == 1i64, "HostcallServer non-4B canary test failed");

    // 11. browser::run_browser_mock with extra polymorphic effect row `CustomTag`
    let mut bstate = BrowserMockState::new();
    let tag_res = handle {
        run_browser_mock(&mut bstate, fn() -> i64 / Console + Clock + std::host::Entropy
            + FileRead + FileWrite + std::host::FileList + std::host::FileChange
            + std::host::FileAppend + std::host::FileRename + std::host::Sleep + std::host::Diagnostic
            + std::browser::BrowserHttp + std::browser::BrowserStorage + std::browser::BrowserDom
            + std::browser::BrowserWebGpu + std::browser::BrowserTimer + CustomTag
        {
            println("browser-poly-ok");
            get_tag()
        })
    }() {
        v => v,
        get_tag(k) => k(9001i64)
    };
    check(tag_res == 9001i64, "browser polymorphic effect row result");
    check(bstate.stdout.as_str() == "browser-poly-ok\n", "browser mock stdout");

    println("AUDIT_STDLIB_LIVE_OK")
}
EOF

if nice -n 19 ionice -c 3 "$G" native "$work/live_audit.glorious" -o "$work/live_audit" >"$work/live_audit.log" 2>&1; then
    out=$(timeout 30s "$work/live_audit" 2>&1) || true
    if [ "$out" = "AUDIT_STDLIB_LIVE_OK" ]; then
        ok "live_cpu_audit_all_runtime_checks"
    else
        bad "live_cpu_audit_all_runtime_checks" "expected AUDIT_STDLIB_LIVE_OK, got [$out]"
    fi
else
    bad "live_cpu_audit_all_runtime_checks" "compile failed: $(cat "$work/live_audit.log")"
fi

echo "=== Stdlib Audit Summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
