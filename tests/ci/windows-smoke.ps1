# Native Windows end-to-end smoke test suite (`tests/ci/windows-smoke.ps1`).
# Runs on GitHub Actions `windows-latest` (or any Windows x86-64 host) using the
# Linux->Windows cross-compiled `glorious2.exe` and `libglorious_rt_win64.a`.

$ErrorActionPreference = "Stop"

$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..\..")).Path
$Glorious = if ($env:GLORIOUS) { $env:GLORIOUS } else { Join-Path $RepoRoot "build\bootstrap\glorious2.exe" }
$LibDir   = if ($env:GLORIOUS_LIBRARY) { $env:GLORIOUS_LIBRARY } else { Join-Path $RepoRoot "library" }
$RtPath   = if ($env:GLORIOUS_RT) { $env:GLORIOUS_RT } else { Join-Path $RepoRoot "build\bootstrap\libglorious_rt_win64.a" }

$env:GLORIOUS_LIBRARY = $LibDir
$env:GLORIOUS_RT = $RtPath

$Work = Join-Path ([System.IO.Path]::GetTempPath()) ("glorious-win-smoke-" + [System.Guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Force -Path $Work | Out-Null
$env:GLORIOUS_CACHE_DIR = Join-Path $Work "cache"
New-Item -ItemType Directory -Force -Path $env:GLORIOUS_CACHE_DIR | Out-Null

$script:Passed = 0
$script:Failed = 0

function Pass($msg) {
    $script:Passed++
    Write-Host "  PASS: $msg"
}

function Fail($msg) {
    $script:Failed++
    Write-Host "  FAIL: $msg" -ForegroundColor Red
}

function Run-Check($name, [scriptblock]$body) {
    try {
        & $body
    } catch {
        Fail "$name -> $($_.Exception.Message)"
    }
}

Write-Host "=== Glorious Native Windows Smoke Suite ==="
Write-Host "  Compiler : $Glorious"
Write-Host "  Runtime  : $RtPath"
Write-Host "  Library  : $LibDir"
Write-Host "  Workdir  : $Work"

if (-not (Test-Path $Glorious)) {
    Write-Host "ERROR: glorious2.exe not found at $Glorious" -ForegroundColor Red
    exit 1
}
if (-not (Test-Path $RtPath)) {
    Write-Host "ERROR: libglorious_rt_win64.a not found at $RtPath" -ForegroundColor Red
    exit 1
}
$clangVer = (& clang --version 2>&1 | Select-Object -First 1)
Write-Host "  Clang    : $clangVer"

try {
    Write-Host "`n--- [1] Frontend & IR backends (check, core, wasm, wgsl, ptx) ---"

    Run-Check "glorious2.exe check tests/formal/coerce.glorious" {
        & $Glorious check (Join-Path $RepoRoot "tests\formal\coerce.glorious") --library $LibDir
        if ($LASTEXITCODE -ne 0) { throw "exit code $LASTEXITCODE" }
        Pass "check tests/formal/coerce.glorious"
    }

    Run-Check "glorious2.exe check tests/formal/effect_row.glorious" {
        & $Glorious check (Join-Path $RepoRoot "tests\formal\effect_row.glorious") --library $LibDir
        if ($LASTEXITCODE -ne 0) { throw "exit code $LASTEXITCODE" }
        Pass "check tests/formal/effect_row.glorious"
    }

    Run-Check "glorious2.exe core" {
        $coreOut = Join-Path $Work "coerce.core"
        & $Glorious core (Join-Path $RepoRoot "tests\formal\coerce.glorious") -o $coreOut --library $LibDir
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $coreOut) -or (Get-Item $coreOut).Length -lt 64) {
            throw "core emission failed (exit=$LASTEXITCODE)"
        }
        Pass "core IR emission ($((Get-Item $coreOut).Length) bytes)"
    }

    Run-Check "glorious2.exe wasm" {
        $wasmSrc = Join-Path $Work "pure_wasm.glorious"
        $wasmOut = Join-Path $Work "pure.wasm"
        @"
fn sum_to(n: i64) -> i64 {
    let mut s = 0;
    let mut i = 1;
    while({ i <= n }) { s = s + i; i = i + 1 };
    s
}
fn main() { let _ = sum_to(100); () }
"@ | Set-Content -Encoding UTF8 $wasmSrc
        & $Glorious wasm $wasmSrc -o $wasmOut --library $LibDir
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $wasmOut)) { throw "wasm emission failed" }
        $bytes = [System.IO.File]::ReadAllBytes($wasmOut)
        if ($bytes.Length -lt 8 -or $bytes[0] -ne 0 -or $bytes[1] -ne 0x61 -or $bytes[2] -ne 0x73 -or $bytes[3] -ne 0x6D) {
            throw "invalid wasm magic header"
        }
        Pass "wasm emission ($($bytes.Length) bytes, valid \0asm header)"
    }

    Run-Check "glorious2.exe wgsl + ptx" {
        $gpuSrc = Join-Path $Work "gpu_add.glorious"
        $wgslOut = Join-Path $Work "gpu_add.wgsl"
        $ptxOut  = Join-Path $Work "gpu_add.ptx"
        @"
use std::gpu::{global_id_x, gpu_ld_global_f32, gpu_st_global_f32, gpu_f32_add};

#[gpu_kernel]
pub fn vadd(a: u64, b: u64, out: u64, n: u32) {
    let i = global_id_x();
    when(i < n) {
        unsafe {
            let av = gpu_ld_global_f32(a, i as u64);
            let bv = gpu_ld_global_f32(b, i as u64);
            gpu_st_global_f32(out, i as u64, gpu_f32_add(av, bv))
        }
    }
}
fn main() {}
"@ | Set-Content -Encoding UTF8 $gpuSrc
        & $Glorious wgsl $gpuSrc -o $wgslOut --library $LibDir
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $wgslOut) -or (Get-Item $wgslOut).Length -lt 32) {
            throw "wgsl emission failed (exit=$LASTEXITCODE)"
        }
        & $Glorious ptx $gpuSrc -o $ptxOut --library $LibDir
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $ptxOut) -or (Get-Item $ptxOut).Length -lt 32) {
            throw "ptx emission failed (exit=$LASTEXITCODE)"
        }
        Pass "wgsl ($((Get-Item $wgslOut).Length) B) + ptx ($((Get-Item $ptxOut).Length) B) emission"
    }

    Write-Host "`n--- [2] Native Windows executable compilation & execution ---"

    # Test 1: Arithmetic, recursion, Vec, String, println
    Run-Check "native exe: hello + fib + Vec" {
        $src = Join-Path $Work "win_hello.glorious"
        $exe = Join-Path $Work "win_hello.exe"
        @"
use std::vec::{Vec};
use std::host::{run_host, println};

fn fib(n: i64) -> i64 {
    if(n <= 1) { n } else { fib(n - 1) + fib(n - 2) }
}

fn main() {
    run_host({
        let mut xs: Vec<i64> = Vec::new();
        let mut i = 1;
        while({ i <= 10 }) { Vec::push(&mut xs, fib(i)); i = i + 1 };
        let mut sum = 0;
        let mut j = 0usize;
        while({ j < xs.len() }) { sum = sum + xs[j]; j = j + 1usize };
        println(str_cat(("win-hello fib10=", fib(10), " sum=", sum)).as_str())
    })
}
"@ | Set-Content -Encoding UTF8 $src
        & $Glorious native $src -o $exe --library $LibDir --stats
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $exe)) { throw "native compile failed (exit=$LASTEXITCODE)" }
        $out = (& $exe | Out-String).Trim()
        if ($LASTEXITCODE -ne 0) { throw "exe exited with $LASTEXITCODE" }
        if ($out -ne "win-hello fib10=55 sum=143") { throw "unexpected stdout: '$out'" }
        Pass "native exe hello+fib+Vec -> $out"
    }

    # Test 2: Fibers/resumable effects (Win64 glo3_switch + aligned fiber alloc/free!) + std::atomic + std::bits + effect-polymorphic std::task::run_inline
    Run-Check "native exe: effects, fibers, intrinsics, task::run_inline" {
        $src = Join-Path $Work "win_effects_intr.glorious"
        $exe = Join-Path $Work "win_effects_intr.exe"
        @"
use std::host::{run_host, println};
use std::atomic::{AtomicI64, Ordering};
use std::bits::{ctz_u64, clz_u64, popcnt_u64, bswap_u32};
use std::task::{run_inline, spawn, join};
use std::generator::{Yield, yield, generator, GeneratorStep, resume};

fn main() {
    run_host({
        // 1. std::atomic & std::bits (exercises archived intrinsics.c)
        let a = AtomicI64::new(10);
        let prev = AtomicI64::fetch_add(&a, 32, Ordering::SeqCst);
        let cur = AtomicI64::load(&a, Ordering::SeqCst);
        assert(prev == 10 and { cur == 42 });
        assert(ctz_u64(40u64) == 3u32);
        assert(popcnt_u64(0xF0F0u64) == 8u32);
        assert(bswap_u32(0x12345678u32) == 0x78563412u32);
        let _ = clz_u64(1u64);

        // 2. Resumable coroutine fiber (exercises Win64 glo3_switch, TEB StackBase/Limit, posix_memalign + glo3_win_free!)
        let g = generator(fn() -> i64 / {Yield<i64, i64>} {
            let x = yield(10);
            let y = yield(x + 5);
            y * 2
        });
        let s1 = resume(g, 0);
        let r_final = match(s1) {
            GeneratorStep::Yielded { value: v1, rest: g2 } =>
                assert(v1 == 10);
                match(resume(g2, 20)) {
                    GeneratorStep::Yielded { value: v2, rest: g3 } =>
                        assert(v2 == 25);
                        match(resume(g3, 30)) {
                            GeneratorStep::Complete(v3) => v3,
                            _ => 0
                        },
                    _ => 0
                },
            _ => 0
        };
        assert(r_final == 60);

        // 3. Effect-polymorphic std::task::run_inline (with Console effect!)
        let t_res = run_inline(fn() -> i64 / {std::task::Spawn<i64>, std::task::TaskControl<i64>, std::host::Console} {
            let t = spawn(fn() -> i64 { 21 * 2 });
            match(join(t)) { Ok(v) => v, Err(_) => 0 }
        });
        assert(t_res == 42);

        println(str_cat(("win-fx-ok cur=", cur, " gen=", r_final, " task=", t_res)).as_str())
    })
}
"@ | Set-Content -Encoding UTF8 $src
        & $Glorious native $src -o $exe --library $LibDir --stats
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $exe)) { throw "native compile failed (exit=$LASTEXITCODE)" }
        $out = (& $exe | Out-String).Trim()
        if ($LASTEXITCODE -ne 0) { throw "exe exited with $LASTEXITCODE" }
        if ($out -ne "win-fx-ok cur=42 gen=60 task=42") { throw "unexpected stdout: '$out'" }
        Pass "native exe effects+fibers+intrinsics+task -> $out"
    }

    # Test 3: std::host Windows OS operations (files, atomic rename, stat, list_dir, args, env, random_bytes, run_process)
    Run-Check "native exe: std::host OS operations on Windows" {
        $src = Join-Path $Work "win_host.glorious"
        $exe = Join-Path $Work "win_host.exe"
        $subDir = Join-Path $Work "host_dir"
        @"
use std::vec::{Vec};
use std::host::{
    run_host, println, args, env, make_dir, write_file, write_file_atomic,
    read_file, file_metadata, Metadata, list_dir, random_bytes, run_process
};

fn main() {
    run_host({
        let av = match(args()) { Ok(v) => v, Err(_) => Vec::new() };
        assert(av.len() >= 2);
        let dir = clone(&av[1]);
        let _ = make_dir(clone(&dir));
        let fpath = clone(&dir) + "/sample.txt";
        assert(match(write_file(clone(&fpath), String::into_bytes(String::from("first")))) { Ok(_) => true, Err(_) => false });
        // Overwrite via atomic rename (tests MoveFileExA MOVEFILE_REPLACE_EXISTING!)
        assert(match(write_file_atomic(clone(&fpath), String::into_bytes(String::from("second-win")))) { Ok(_) => true, Err(_) => false });
        let bytes = match(read_file(clone(&fpath))) { Ok(b) => b, Err(_) => Vec::new() };
        let txt = match(String::from_utf8(bytes)) { Ok(s) => s, Err(_) => String::new() };
        assert(txt.as_str() == "second-win");
        let meta = match(file_metadata(clone(&fpath), true)) { Ok(m) => m, Err(_) => abort("stat failed") };
        assert(Metadata::is_file(meta) and { Metadata::len(meta) == 10u64 });
        let entries = match(list_dir(clone(&dir))) { Ok(v) => v, Err(_) => Vec::new() };
        assert(entries.len() == 1 and { entries[0].as_str() == "sample.txt" });
        let rnd = match(random_bytes(32usize)) { Ok(b) => b, Err(_) => Vec::new() };
        assert(rnd.len() == 32usize);
        let ev = match(env(String::from("GLORIOUS_WIN_TEST_VAR"))) { Ok(Some(v)) => v, _ => String::new() };
        assert(ev.as_str() == "ok123");
        let pr = match(run_process(String::from("cmd.exe"), Vec::from_array([String::from("/c"), String::from("echo subproc-ok")]), Vec::new())) {
            Ok(r) => r,
            Err(_) => abort("run_process failed")
        };
        assert(pr.code == 0i32);
        let pout = match(String::from_utf8(pr.stdout)) { Ok(s) => s, Err(_) => String::new() };
        assert(pout.as_str().contains("subproc-ok"));
        println("win-host-ok")
    })
}
"@ | Set-Content -Encoding UTF8 $src
        & $Glorious native $src -o $exe --library $LibDir --stats
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $exe)) { throw "native compile failed (exit=$LASTEXITCODE)" }
        $env:GLORIOUS_WIN_TEST_VAR = "ok123"
        $out = (& $exe $subDir | Out-String).Trim()
        if ($LASTEXITCODE -ne 0) { throw "exe exited with $LASTEXITCODE" }
        if ($out -ne "win-host-ok") { throw "unexpected stdout: '$out'" }
        Pass "native exe std::host (files/atomic-rename/stat/list_dir/args/env/rng/run_process) -> $out"
    }

    # Test 4: Cached rebuild hit check
    Run-Check "native exe: warm cache hit" {
        $src = Join-Path $Work "win_hello.glorious"
        $exe2 = Join-Path $Work "win_hello_cached.exe"
        & $Glorious native $src -o $exe2 --library $LibDir --stats
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $exe2)) { throw "cached compile failed" }
        $out = (& $exe2 | Out-String).Trim()
        if ($LASTEXITCODE -ne 0 -or $out -ne "win-hello fib10=55 sum=143") { throw "cached exe output mismatch: '$out'" }
        Pass "warm cache rebuild + execute -> $out"
    }

} finally {
    Remove-Item -Recurse -Force -ErrorAction SilentlyContinue $Work
}

Write-Host "`nwindows-smoke: $script:Passed passed, $script:Failed failed"
if ($script:Failed -gt 0) {
    exit 1
}
exit 0
