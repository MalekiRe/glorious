#!/bin/sh
# Linux CPU-only Windows cross-compilation, intrinsics linkage, runtime cache
# invalidation (`rt_key`), and `GLORIOUS_CACHE_DIR` shell-injection test suite.
#
# Usage:
#   GLORIOUS=/path/to/glorious2 GLORIOUS_RT=/path/to/libglorious_rt.a sh tests/ci/test-win-cross.sh
set -u

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
GLORIOUS=${GLORIOUS:-$repo/build/bootstrap/glorious2}
GLORIOUS_LIBRARY=${GLORIOUS_LIBRARY:-$repo/library}
GLORIOUS_RT=${GLORIOUS_RT:-$repo/compiler/runtime/libglorious_rt.a}
export GLORIOUS GLORIOUS_LIBRARY GLORIOUS_RT

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-win-cross.XXXXXX")
trap 'rm -rf "$work"' EXIT
export GLORIOUS_CACHE_DIR="$work/cache"
mkdir -p "$GLORIOUS_CACHE_DIR"

passed=0
failed=0
ok()  { passed=$((passed + 1)); echo "  PASS: $1"; }
bad() { failed=$((failed + 1)); echo "  FAIL: $1"; }

check_pe64() {
    label=$1
    path=$2
    if [ ! -f "$path" ]; then
        bad "$label (missing $path)"
        return 1
    fi
    desc=$(file "$path")
    if printf '%s\n' "$desc" | grep -qE "PE32\+ executable.*(MS Windows.*x86-64|x86-64.*MS Windows)"; then
        ok "$label -> $desc"
    else
        bad "$label (unexpected file type: $desc)"
        return 1
    fi
    if command -v llvm-objdump >/dev/null 2>&1; then
        dlls=$(llvm-objdump -p "$path" 2>/dev/null | grep -i "DLL Name:" || true)
        if printf '%s\n' "$dlls" | grep -qi "winpthread\|libgcc"; then
            bad "$label has unwanted non-system DLL dependency: $dlls"
            return 1
        else
            ok "$label has zero winpthread/libgcc DLL dependencies"
        fi
    fi
    return 0
}

echo "=== [1] Windows PE32+ cross-compile with intrinsics.c (std::atomic + std::bits) + effects + Vec + host ==="
cat >"$work/win_intr.glorious" <<'EOF'
use std::vec::{Vec};
use std::atomic::{AtomicI64, Ordering};
use std::bits::{ctz_u64, clz_u64, popcnt_u64, bswap_u32};
use std::host::{run_host, println, file_metadata, random_bytes, read_line};
use std::task::{run_inline, spawn, join};
use std::generator::{Yield, yield, generator, GeneratorStep, resume};

fn main() {
    run_host({
        let a = AtomicI64::new(7);
        let prev = AtomicI64::fetch_add(&a, 35, Ordering::SeqCst);
        let v = AtomicI64::load(&a, Ordering::SeqCst);
        let b = (ctz_u64(40u64) as i64) + (clz_u64(1u64) as i64) + (popcnt_u64(0xFFu64) as i64) + (bswap_u32(1u32) as i64);
        let mut xs: Vec<i64> = Vec::new();
        Vec::push(&mut xs, prev);
        Vec::push(&mut xs, v);
        Vec::push(&mut xs, b);
        let _ = file_metadata(String::from("."), true);
        let _ = random_bytes(16usize);
        let _ = read_line();
        let g = generator(fn() -> i64 / {Yield<i64, i64>} { let x = yield(1); x + 1 });
        let _ = match(resume(g, 0)) { GeneratorStep::Yielded { value: _, rest: g2 } => match(resume(g2, 2)) { GeneratorStep::Complete(r) => r, _ => 0 }, _ => 0 };
        let tr = run_inline(fn() -> i64 / {std::task::Spawn<i64>, std::task::TaskControl<i64>, std::host::Console} {
            let t = spawn(fn() -> i64 { 99 });
            match(join(t)) { Ok(r) => r, Err(_) => 0 }
        });
        println(str_cat(("win-intr=", xs.len(), " tr=", tr)).as_str())
    })
}
EOF

if "$GLORIOUS" native --target x86_64-windows-gnu "$work/win_intr.glorious" -o "$work/win_intr.exe" --library "$GLORIOUS_LIBRARY" --stats; then
    check_pe64 "win_intr.exe (intrinsics+effects+host+task)" "$work/win_intr.exe"
else
    bad "win_intr.exe cross-compile failed"
fi

echo "=== [2] Cross-compile compiler/glorious2.glorious itself to glorious2.exe ==="
if "$GLORIOUS" native --target x86_64-windows-gnu "$repo/compiler/glorious2.glorious" -o "$work/glorious2.exe" --library "$GLORIOUS_LIBRARY" --stats; then
    check_pe64 "self-hosted glorious2.exe" "$work/glorious2.exe"
else
    bad "glorious2.exe cross-compile failed"
fi

echo "=== [3] Verify cross-runtime content-hash (rt_key) invalidation ==="
rt_copy="$work/rt_src"
cp -R "$repo/compiler/runtime" "$rt_copy"
rt_cache="$work/rt_inv_cache"
mkdir -p "$rt_cache"
if GLORIOUS_CACHE_DIR="$rt_cache" GLORIOUS_RT_SRC="$rt_copy" \
    "$GLORIOUS" native --target x86_64-windows-gnu "$work/win_intr.glorious" -o "$work/inv1.exe" --library "$GLORIOUS_LIBRARY"; then
    a1=""
    for f in "$rt_cache"/rt/libglorious_rt_x86_64-windows-gnu_*.a; do
        if [ -f "$f" ]; then a1=$f; break; fi
    done
    if [ -n "$a1" ] && [ -f "$a1" ]; then
        ok "built initial cached win64 runtime: $(basename "$a1")"
        printf '\n/* rt_key invalidation probe */\n' >> "$rt_copy/intrinsics.c"
        if GLORIOUS_CACHE_DIR="$rt_cache" GLORIOUS_RT_SRC="$rt_copy" \
            "$GLORIOUS" native --target x86_64-windows-gnu "$work/win_intr.glorious" -o "$work/inv2.exe" --library "$GLORIOUS_LIBRARY"; then
            count=0
            for f in "$rt_cache"/rt/libglorious_rt_x86_64-windows-gnu_*.a; do
                if [ -f "$f" ]; then count=$((count + 1)); fi
            done
            if [ "$count" -ge 2 ]; then
                ok "editing intrinsics.c invalidated rt_key and produced a fresh runtime archive ($count archives)"
            else
                bad "editing intrinsics.c did NOT invalidate rt_key (count=$count)"
            fi
        else
            bad "rebuild after intrinsics.c edit failed"
        fi
    else
        bad "missing cached runtime archive in $rt_cache/rt"
    fi
else
    bad "initial build for rt_key invalidation test failed"
fi

echo "=== [4] Verify GLORIOUS_CACHE_DIR shell-injection immunity ==="
pwn_file="$work/PWNED"
evil_cache="$work/cache \$(touch $pwn_file) \"quoted\""
mkdir -p "$evil_cache"
cat >"$work/multi.glorious" <<'EOF'
use std::host::{run_host, println};
fn f1(x: i64) -> i64 { x + 1 }
fn f2(x: i64) -> i64 { f1(x) + 2 }
fn f3(x: i64) -> i64 { f2(x) + 3 }
fn main() { run_host({ println(str_cat(("safe=", f3(36))).as_str()) }) }
EOF
if GLORIOUS_CACHE_DIR="$evil_cache" GLORIOUS_SHARDS=4 \
    "$GLORIOUS" native "$work/multi.glorious" -o "$work/multi_bin" --library "$GLORIOUS_LIBRARY"; then
    if [ -e "$pwn_file" ]; then
        bad "SHELL INJECTION OCCURRED via GLORIOUS_CACHE_DIR!"
    else
        out_m=$(timeout 30s "$work/multi_bin")
        if [ "$out_m" = "safe=42" ]; then
            ok "GLORIOUS_CACHE_DIR with spaces/quotes/\$() compiled safely with zero shell injection"
        else
            bad "unexpected stdout from multi_bin: '$out_m'"
        fi
    fi
else
    bad "build with tricky GLORIOUS_CACHE_DIR failed"
fi

echo "=== [5] Cross-target intrinsics + ABI shims + buffered read_line + effect-poly run_inline (musl local exec + aarch64) ==="
cat >"$work/abi_check.glorious" <<'EOF'
use std::atomic::{AtomicI64, Ordering};
use std::bits::{ctz_u64, popcnt_u64};
use std::host::{run_host, println, file_metadata, Metadata, random_bytes, read_line};
use std::task::{run_inline, spawn, join};

fn main() {
    run_host({
        let a = AtomicI64::new(100);
        let _ = AtomicI64::fetch_add(&a, 23, Ordering::SeqCst);
        assert(AtomicI64::load(&a, Ordering::SeqCst) == 123);
        assert(ctz_u64(16u64) == 4u32 and { popcnt_u64(0x55u64) == 4u32 });
        let m = match(file_metadata(String::from("/etc"), true)) { Ok(v) => v, Err(_) => abort("stat /etc failed") };
        assert(Metadata::is_dir(m));
        let rnd = match(random_bytes(64usize)) { Ok(b) => b, Err(_) => abort("random_bytes failed") };
        assert(rnd.len() == 64usize);
        let l1 = match(read_line()) { Some(s) => s, None => String::new() };
        let l2 = match(read_line()) { Some(s) => s, None => String::new() };
        let l3 = match(read_line()) { Some(s) => s, None => String::new() };
        assert(l1.as_str() == "alpha" and { l2.as_str() == "beta" } and { l3.as_str() == "gamma" });
        let tr = run_inline(fn() -> i64 / {std::task::Spawn<i64>, std::task::TaskControl<i64>, std::host::Console} {
            let t = spawn(fn() -> i64 { 7 * 6 });
            match(join(t)) { Ok(r) => r, Err(_) => 0 }
        });
        assert(tr == 42);
        println(str_cat(("abi-ok ", l1.as_str(), "/", l2.as_str(), "/", l3.as_str(), " tr=", tr)).as_str())
    })
}
EOF

if "$GLORIOUS" native --target x86_64-linux-musl "$work/abi_check.glorious" -o "$work/abi_musl" --library "$GLORIOUS_LIBRARY"; then
    out_musl=$(printf 'alpha\r\nbeta\ngamma\n' | timeout 30s "$work/abi_musl")
    if [ "$out_musl" = "abi-ok alpha/beta/gamma tr=42" ]; then
        ok "x86_64-linux-musl intrinsics + abi_shims + buffered read_line + run_inline executed -> $out_musl"
    else
        bad "x86_64-linux-musl unexpected output: '$out_musl'"
    fi
else
    bad "x86_64-linux-musl abi_check compile failed"
fi

if "$GLORIOUS" native --target aarch64-linux-gnu "$work/abi_check.glorious" -o "$work/abi_arm64" --library "$GLORIOUS_LIBRARY"; then
    desc=$(file "$work/abi_arm64")
    if printf '%s\n' "$desc" | grep -qE "ELF 64-bit.*ARM aarch64"; then
        ok "aarch64-linux-gnu intrinsics + abi_shims linked cleanly -> $desc"
    else
        bad "aarch64-linux-gnu unexpected file type: $desc"
    fi
else
    bad "aarch64-linux-gnu abi_check compile failed"
fi

echo "win-cross-suite: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
