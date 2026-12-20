<#
.SYNOPSIS
    Zero-Lean native Windows C99 bootstrap for the self-hosted Glorious compiler
    (`gloriousc.exe` + `glorious2.exe` + `libglorious_rt_win64.a`), with no WSL
    and no MSYS2.

.DESCRIPTION
    Native Windows counterpart of `compiler/bootstrap/bootstrap.sh`.

    Chain:
      1. Locate LLVM (clang >= 22 with MinGW-w64 runtime, llvm-ar, llvm-objcopy),
         or download the pinned llvm-mingw release (SHA-256 verified). Visual
         Studio / MSVC installs are detected and reported, but not used because
         their bundled clang is older than LLVM 22 and cl.exe cannot read LLVM
         bitcode.
      2. Obtain & SHA-256 verify the frozen C99 seeds (`gloriousc.c.gz`,
         `glorious_rt.c.gz`) from `compiler/bootstrap/seed.env`, shard
         `gloriousc.c` with `c99-shard.awk`, and compile Stage 0 in parallel.
      3. Build native `compiler/runtime/libglorious_rt_win64.a` from
         `compiler/runtime/rt.glorious` via Stage 0, using the Windows runtime
         shim from `compiler/native/native.glorious` and allocator symbol
         rewriting (`llvm-objcopy`).
      4. Build Stage 1 `glorious2.exe` directly from `compiler/glorious2.glorious`
         via Stage 0.
      5. Build optimized Stage 2 `glorious2.exe` via Stage 1 `glorious2.exe`.
      6. Build optimized Stage 2 `gloriousc.exe` via Stage 2 `glorious2.exe` and
         verify Stage 1 == Stage 2 Core IR bit-for-bit identity.

    Requirements: Windows PowerShell 5.1+ (or PowerShell 7+), `git`, and `awk`
    (on PATH or bundled with Git for Windows).

.PARAMETER OutDir      Output directory (default: `<repo>\build\bootstrap`).
.PARAMETER Library     Stdlib directory to bootstrap against (default: `<repo>\library`).
.PARAMETER Clang       Explicit `clang.exe` path (must be LLVM 22 with MinGW-w64 runtime).
.PARAMETER Compiler    Existing `glorious2.exe` to use with `-RuntimeOnly`.
.PARAMETER Jobs        Parallel compile jobs (default: `$env:GLORIOUS_JOBS` or logical CPUs).
.PARAMETER RuntimeOnly Fast path (~2s): rebuild only `libglorious_rt_win64.a` using an existing `glorious2.exe`.
.PARAMETER NoDownload  Fail instead of downloading the pinned llvm-mingw release.
.PARAMETER KeepTemp    Keep the temporary scratch directory for debugging.
#>
[CmdletBinding()]
param(
    [string]$OutDir,
    [string]$Library,
    [string]$Clang,
    [string]$Compiler,
    [int]$Jobs = 0,
    [switch]$RuntimeOnly,
    [switch]$NoDownload,
    [switch]$KeepTemp
)

$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'

$WantLlvmMajor = 22
$LlvmMingwTag  = '20260505'                               # LLVM 22.1.5
$LlvmMingwZip  = "llvm-mingw-$LlvmMingwTag-ucrt-x86_64.zip"
$LlvmMingwUrl  = "https://github.com/mstorsjo/llvm-mingw/releases/download/$LlvmMingwTag/$LlvmMingwZip"
$LlvmMingwSha  = '3E6919B3DA2B6BFC05D8CAF0AB10D5C0BE4DDBB873B3C33790A71FE43C09C51F'
$LlvmHome     = Join-Path $env:LOCALAPPDATA 'glorious\llvm'
$Triple       = 'x86_64-w64-windows-gnu'
$SysLibs      = @(
    '-lm', '-lws2_32', '-lbcrypt', '-lsecur32', '-lcrypt32',
    '-ladvapi32', '-lshell32', '-luser32', '-lole32', '-lntdll'
)

$Root   = (Resolve-Path (Join-Path $PSScriptRoot '..\..')).Path
$OutDir = if ($OutDir) { $OutDir } else { Join-Path $Root 'build\bootstrap' }
$LibDir = if ($Library) { $Library } else { Join-Path $Root 'library' }
$RtOut  = if ($env:GLORIOUS_RT_OUT) { $env:GLORIOUS_RT_OUT } else { Join-Path $Root 'compiler\runtime\libglorious_rt_win64.a' }

if ($Jobs -le 0) {
    if ($env:GLORIOUS_JOBS -match '^\d+$' -and [int]$env:GLORIOUS_JOBS -gt 0) {
        $Jobs = [int]$env:GLORIOUS_JOBS
    } else {
        $Jobs = [Math]::Max(1, [Environment]::ProcessorCount)
    }
}

$Stage0Shards = if ($env:GLORIOUS_STAGE0_SHARDS -match '^\d+$' -and [int]$env:GLORIOUS_STAGE0_SHARDS -gt 0) {
    [int]$env:GLORIOUS_STAGE0_SHARDS
} else {
    [Math]::Min(96, [Math]::Max(16, $Jobs * 3))
}

function Die([string]$Message) {
    Write-Host "bootstrap: $Message" -ForegroundColor Red
    exit 1
}

function Fwd([string]$Path) {
    $Path -replace '\\', '/'
}

function Format-Duration([TimeSpan]$Span) {
    $secs = [int][Math]::Floor($Span.TotalSeconds)
    if ($secs -ge 60) {
        return ('{0}m{1:D2}s' -f [int][Math]::Floor($secs / 60), ($secs % 60))
    }
    return ('{0}s' -f $secs)
}

function ConvertTo-ArgString([string[]]$Argv) {
    ($Argv | ForEach-Object {
        if ($_ -eq '') { '""' }
        elseif ($_ -match '[\s"]') {
            '"' + (($_ -replace '(\\*)"', '$1$1\"') -replace '(\\+)$', '$1$1') + '"'
        } else { $_ }
    }) -join ' '
}

function Start-Tool([string]$Exe, [string[]]$Argv, [string]$LogFile, [string]$OutFile) {
    $outPath = if ($OutFile) { $OutFile } else { "$LogFile.out" }
    $proc = Start-Process -FilePath $Exe -ArgumentList (ConvertTo-ArgString $Argv) `
        -NoNewWindow -PassThru -RedirectStandardOutput $outPath -RedirectStandardError $LogFile
    $null = $proc.Handle
    return [pscustomobject]@{ Proc = $proc; Exe = $Exe; Log = $LogFile; Out = $outPath; Args = $Argv }
}

function Wait-Tool($Task, [switch]$AllowFail) {
    $Task.Proc.WaitForExit()
    if ($Task.Proc.ExitCode -ne 0 -and -not $AllowFail) {
        Write-Host "--- failed: $($Task.Exe) $(ConvertTo-ArgString $Task.Args)" -ForegroundColor Red
        if (Test-Path $Task.Log) { Get-Content $Task.Log -Tail 40 | ForEach-Object { Write-Host $_ } }
        Die "command exited with code $($Task.Proc.ExitCode) (log: $($Task.Log))"
    }
    return $Task.Proc.ExitCode
}

function Invoke-Tool([string]$Exe, [string[]]$Argv, [string]$LogFile, [string]$OutFile) {
    $null = Wait-Tool (Start-Tool $Exe $Argv $LogFile $OutFile)
}

function Invoke-Pool($TaskSpecs, [int]$MaxParallel) {
    $running = New-Object System.Collections.ArrayList
    $idx = 0
    while ($idx -lt $TaskSpecs.Count -or $running.Count -gt 0) {
        while ($idx -lt $TaskSpecs.Count -and $running.Count -lt $MaxParallel) {
            $spec = $TaskSpecs[$idx]; $idx++
            [void]$running.Add((Start-Tool $spec.Exe $spec.Args $spec.Log $null))
        }
        foreach ($task in @($running)) {
            if ($task.Proc.HasExited) {
                $null = Wait-Tool $task
                $running.Remove($task)
            }
        }
        if ($running.Count -ge $MaxParallel -or $idx -ge $TaskSpecs.Count) {
            Start-Sleep -Milliseconds 100
        }
    }
}

$Tmp = Join-Path ([IO.Path]::GetTempPath()) ('glorious-boot-' + [Guid]::NewGuid().ToString('N').Substring(0, 8))
New-Item -ItemType Directory -Force $OutDir, (Split-Path -Parent $RtOut), $Tmp | Out-Null
$tBoot = [Diagnostics.Stopwatch]::StartNew()

try {
    # ---- Locate git and awk (only needed for full bootstrap) ---------------------------
    $Git = $null
    $Awk = $null
    if (-not $RuntimeOnly) {
        $gitCmd = Get-Command git -ErrorAction SilentlyContinue
        if (-not $gitCmd) { Die 'git not found on PATH' }
        $Git = $gitCmd.Source

        $awkCmd = Get-Command awk.exe -ErrorAction SilentlyContinue
        if ($awkCmd) {
            $Awk = $awkCmd.Source
        } else {
            $gitDir = Split-Path -Parent $Git
            foreach ($rel in '..\usr\bin\awk.exe', '..\..\usr\bin\awk.exe') {
                $cand = Join-Path $gitDir $rel
                if (Test-Path $cand) { $Awk = (Resolve-Path $cand).Path; break }
            }
        }
        if (-not $Awk) {
            Die 'awk.exe not found on PATH or in Git for Windows (<git>\usr\bin\awk.exe)'
        }
    }

    # ---- Locate LLVM >= 22 (MinGW-w64 target) ------------------------------------------
    $vswhere = Join-Path ${env:ProgramFiles(x86)} 'Microsoft Visual Studio\Installer\vswhere.exe'
    if (Test-Path $vswhere) {
        $vsOut = Join-Path $Tmp 'vswhere.out'
        Invoke-Tool $vswhere @('-all', '-products', '*', '-property', 'installationPath') (Join-Path $Tmp 'vswhere.err') $vsOut
        foreach ($vs in (Get-Content $vsOut | Where-Object { $_ })) {
            $vsc = Join-Path $vs 'VC\Tools\Llvm\x64\bin\clang.exe'
            $info = if (Test-Path $vsc) { "bundled clang: $((& $vsc --version | Select-Object -First 1))" } else { 'no bundled clang' }
            Write-Host "[bootstrap] MSVC detected at $vs ($info; skipped — needs LLVM $WantLlvmMajor with MinGW-w64 runtime)"
        }
    }

    function Test-Llvm([string]$ClangExe) {
        if (-not (Test-Path $ClangExe)) { return 'not found' }
        $dir = Split-Path -Parent $ClangExe
        $log = Join-Path $Tmp 'probe.err'
        $out = Join-Path $Tmp 'probe.out'
        Invoke-Tool $ClangExe @('--version') $log $out
        $verLine = Get-Content $out | Select-Object -First 1
        if ($verLine -notmatch 'clang version (\d+)\.') { return "cannot parse version ($verLine)" }
        if ([int]$Matches[1] -ne $WantLlvmMajor) { return "clang $($Matches[1]) (need LLVM $WantLlvmMajor)" }
        foreach ($tool in 'llvm-ar.exe', 'llvm-objcopy.exe') {
            if (-not (Test-Path (Join-Path $dir $tool))) { return "missing $tool next to clang" }
        }
        Invoke-Tool $ClangExe @("--target=$Triple", '-print-file-name=libmingw32.a') $log $out
        $lib = (Get-Content $out -Raw)
        if (-not $lib -or -not [IO.Path]::IsPathRooted($lib.Trim())) {
            return 'no MinGW-w64 runtime (MSVC-targeted clang)'
        }
        return $null
    }

    $candidates = New-Object System.Collections.ArrayList
    if ($Clang) { [void]$candidates.Add($Clang) }
    if ($env:GLORIOUS_CC) { [void]$candidates.Add($env:GLORIOUS_CC) }
    if ($env:CLANG) { [void]$candidates.Add($env:CLANG) }
    foreach ($c in @(Get-Command clang.exe -All -ErrorAction SilentlyContinue)) {
        [void]$candidates.Add($c.Source)
    }
    if (Test-Path $LlvmHome) {
        Get-ChildItem $LlvmHome -Directory -ErrorAction SilentlyContinue |
            Sort-Object Name -Descending |
            ForEach-Object { [void]$candidates.Add((Join-Path $_.FullName 'bin\clang.exe')) }
    }
    [void]$candidates.Add((Join-Path $env:ProgramFiles 'LLVM\bin\clang.exe'))

    $ClangExe = $null
    foreach ($cand in ($candidates | Select-Object -Unique)) {
        $reason = Test-Llvm $cand
        if (-not $reason) { $ClangExe = $cand; break }
    }

    if (-not $ClangExe) {
        if ($NoDownload) {
            Die "no usable LLVM $WantLlvmMajor (MinGW-w64) found and -NoDownload was set. Install $LlvmMingwUrl and pass -Clang."
        }
        Write-Host "[bootstrap] downloading pinned llvm-mingw $LlvmMingwTag (LLVM 22.1.5)..."
        New-Item -ItemType Directory -Force $LlvmHome | Out-Null
        $zip = Join-Path $LlvmHome $LlvmMingwZip
        if (-not (Test-Path $zip)) {
            Invoke-WebRequest -Uri $LlvmMingwUrl -OutFile $zip -UseBasicParsing
        }
        $got = (Get-FileHash $zip -Algorithm SHA256).Hash
        if ($got -ne $LlvmMingwSha) {
            Remove-Item $zip -Force
            Die "SHA-256 mismatch for $LlvmMingwZip (expected $LlvmMingwSha, got $got)"
        }
        Expand-Archive -Path $zip -DestinationPath $LlvmHome -Force
        Remove-Item $zip -Force
        $ClangExe = Join-Path $LlvmHome "llvm-mingw-$LlvmMingwTag-ucrt-x86_64\bin\clang.exe"
        $reason = Test-Llvm $ClangExe
        if ($reason) { Die "downloaded LLVM is not usable: $reason" }
    }

    $LlvmBin = Split-Path -Parent $ClangExe
    $ArExe = Join-Path $LlvmBin 'llvm-ar.exe'
    $ObjcopyExe = Join-Path $LlvmBin 'llvm-objcopy.exe'
    $env:Path = "$LlvmBin;$env:Path"
    $env:GLORIOUS_CC = $ClangExe
    Write-Host "[bootstrap] using $ClangExe"

    # ---- Read seed.env -----------------------------------------------------------------
    $Seed = @{}
    Get-Content (Join-Path $Root 'compiler\bootstrap\seed.env') | ForEach-Object {
        if ($_ -match '^\s*([A-Z0-9_]+)=(.*)$') { $Seed[$Matches[1]] = $Matches[2].Trim() }
    }
    $SeedBranch = $Seed['SEED_BRANCH']
    $SeedCommit = $Seed['SEED_COMMIT']

    function Copy-Or-Fetch-Seed([string]$DestDir) {
        if ($env:GLORIOUS_SEED_DIR -and
            (Test-Path (Join-Path $env:GLORIOUS_SEED_DIR 'gloriousc.c.gz')) -and
            (Test-Path (Join-Path $env:GLORIOUS_SEED_DIR 'glorious_rt.c.gz'))) {
            Copy-Item (Join-Path $env:GLORIOUS_SEED_DIR 'gloriousc.c.gz') (Join-Path $DestDir 'gloriousc.c.gz')
            Copy-Item (Join-Path $env:GLORIOUS_SEED_DIR 'glorious_rt.c.gz') (Join-Path $DestDir 'glorious_rt.c.gz')
            return
        }
        if ((Test-Path (Join-Path $Root 'compiler\bootstrap\gloriousc.c.gz')) -and
            (Test-Path (Join-Path $Root 'compiler\bootstrap\glorious_rt.c.gz'))) {
            Copy-Item (Join-Path $Root 'compiler\bootstrap\gloriousc.c.gz') (Join-Path $DestDir 'gloriousc.c.gz')
            Copy-Item (Join-Path $Root 'compiler\bootstrap\glorious_rt.c.gz') (Join-Path $DestDir 'glorious_rt.c.gz')
            return
        }
        $probe = Start-Tool $Git @('-C', $Root, 'cat-file', '-e', "$SeedCommit`:gloriousc.c.gz") (Join-Path $Tmp 'git.err') (Join-Path $Tmp 'git.out')
        if ((Wait-Tool $probe -AllowFail) -ne 0) {
            Write-Host "[bootstrap 1/5] fetching C99 seed ($SeedCommit) from origin/$SeedBranch..."
            $f1 = Start-Tool $Git @('-C', $Root, 'fetch', '--no-tags', '--depth', '1', 'origin', $SeedCommit) (Join-Path $Tmp 'fetch1.err') (Join-Path $Tmp 'fetch1.out')
            if ((Wait-Tool $f1 -AllowFail) -ne 0) {
                Invoke-Tool $Git @('-C', $Root, 'fetch', '--no-tags', '--depth', '1', 'origin', $SeedBranch) (Join-Path $Tmp 'fetch2.err') (Join-Path $Tmp 'fetch2.out')
            }
        }
        Invoke-Tool $Git @('-C', $Root, 'cat-file', 'blob', "$SeedCommit`:gloriousc.c.gz") (Join-Path $Tmp 'blob1.err') (Join-Path $DestDir 'gloriousc.c.gz')
        Invoke-Tool $Git @('-C', $Root, 'cat-file', 'blob', "$SeedCommit`:glorious_rt.c.gz") (Join-Path $Tmp 'blob2.err') (Join-Path $DestDir 'glorious_rt.c.gz')
    }

    function Expand-VerifiedGzip([string]$GzPath, [string]$WantSha, [string]$OutPath) {
        $got = (Get-FileHash $GzPath -Algorithm SHA256).Hash.ToLower()
        if ($got -ne $WantSha.ToLower()) {
            Die "SHA-256 mismatch for $GzPath (expected $WantSha, got $got)"
        }
        $inStream = [IO.File]::OpenRead($GzPath)
        $gzStream = New-Object IO.Compression.GZipStream($inStream, [IO.Compression.CompressionMode]::Decompress)
        $outStream = [IO.File]::Create($OutPath)
        try { $gzStream.CopyTo($outStream) } finally { $outStream.Close(); $gzStream.Close(); $inStream.Close() }
        Remove-Item $GzPath -Force
    }

    # ---- Extract Windows runtime shim from compiler/native/native.glorious -------------
    function Unescape-GloriousStr([string]$Raw) {
        [regex]::Replace($Raw, '\\(.)', {
            param($x)
            switch ($x.Groups[1].Value) {
                'n' { "`n" } 't' { "`t" } 'r' { "`r" } '0' { "`0" } default { $x.Groups[1].Value }
            }
        })
    }

    function Extract-WinShimC([string]$NativePath) {
        $src = Get-Content $NativePath -Raw
        $sb = New-Object Text.StringBuilder

        $mNew = [regex]::Match(
            $src,
            'fn rt_shim_c\(is_win:\s*Bool\)\s*->\s*String\s*\{(.*?)\r?\n\}\r?\n',
            [Text.RegularExpressions.RegexOptions]::Singleline
        )
        if ($mNew.Success) {
            $body = $mNew.Groups[1].Value
            # Strip the `else { ... }` (macOS) branches of `if(is_win)` blocks.
            $winOnly = [regex]::Replace(
                $body,
                '\}\s*else\s*\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}',
                '}',
                [Text.RegularExpressions.RegexOptions]::Singleline
            )
            $hdrMatch = [regex]::Match(
                $winOnly,
                'let\s+hdr\s*=(.*?);',
                [Text.RegularExpressions.RegexOptions]::Singleline
            )
            if (-not $hdrMatch.Success) { Die 'could not locate `let hdr` in rt_shim_c()' }
            foreach ($s in [regex]::Matches($hdrMatch.Groups[1].Value, '"((?:[^"\\]|\\.)*)"')) {
                [void]$sb.Append((Unescape-GloriousStr $s.Groups[1].Value))
            }
            $plBlocks = [regex]::Matches(
                $winOnly,
                'push_lines\s*\(\s*&mut\s+s\s*,\s*\[(.*?)\]\.as_slice\(\)\s*\)',
                [Text.RegularExpressions.RegexOptions]::Singleline
            )
            if ($plBlocks.Count -eq 0) { Die 'could not locate push_lines() blocks in rt_shim_c()' }
            foreach ($blk in $plBlocks) {
                foreach ($s in [regex]::Matches($blk.Groups[1].Value, '"((?:[^"\\]|\\.)*)"')) {
                    [void]$sb.Append((Unescape-GloriousStr $s.Groups[1].Value))
                    [void]$sb.Append("`n")
                }
            }
            return $sb.ToString()
        }

        $mOld = [regex]::Match(
            $src,
            'fn windows_rt_shim_c\(\) -> String \{(.*?)\r?\n\}\r?\n',
            [Text.RegularExpressions.RegexOptions]::Singleline
        )
        if ($mOld.Success) {
            $pushMatches = [regex]::Matches($mOld.Groups[1].Value, 's\.push_str\(\s*"((?:[^"\\]|\\.)*)"\s*\)')
            $totalPushes = [regex]::Matches($mOld.Groups[1].Value, 's\.push_str').Count
            if ($pushMatches.Count -ne $totalPushes) {
                Die "parsed $($pushMatches.Count) of $totalPushes push_str calls in windows_rt_shim_c()"
            }
            foreach ($pm in $pushMatches) {
                [void]$sb.Append((Unescape-GloriousStr $pm.Groups[1].Value))
            }
            return $sb.ToString()
        }

        Die 'neither rt_shim_c(is_win: Bool) nor windows_rt_shim_c() found in compiler/native/native.glorious'
    }

    $WinShimC = Join-Path $Tmp 'win_shim.c'
    [IO.File]::WriteAllText(
        $WinShimC,
        (Extract-WinShimC (Join-Path $Root 'compiler\native\native.glorious')),
        (New-Object Text.UTF8Encoding($false))
    )

    $RtDir = Join-Path $Root 'compiler\runtime'
    $SwO = Join-Path $Tmp 'sw.o'
    $IntrO = Join-Path $Tmp 'intrinsics.o'
    $AbiO = Join-Path $Tmp 'abi_shims.o'

    # ---- Fast path: -RuntimeOnly -------------------------------------------------------
    if ($RuntimeOnly) {
        $g2Cand = New-Object System.Collections.ArrayList
        if ($Compiler) { [void]$g2Cand.Add($Compiler) }
        [void]$g2Cand.Add((Join-Path $OutDir 'glorious2.exe'))
        if ($env:GLORIOUS) { [void]$g2Cand.Add($env:GLORIOUS) }
        $g2Path = Get-Command glorious2.exe -ErrorAction SilentlyContinue
        if ($g2Path) { [void]$g2Cand.Add($g2Path.Source) }
        $G2Bin = $null
        foreach ($c in ($g2Cand | Select-Object -Unique)) {
            if ($c -and (Test-Path $c)) { $G2Bin = $c; break }
        }
        if (-not $G2Bin) {
            Die 'no existing glorious2.exe found for -RuntimeOnly (pass -Compiler or run a full bootstrap first)'
        }
        $LibFwd = Fwd $LibDir
        Write-Host "[bootstrap runtime-only] rebuilding $RtOut using $G2Bin..."
        $RtBc = Join-Path $Tmp 'rt.bc'
        $RtO = Join-Path $Tmp 'rt.o'
        $irTask = Start-Tool $G2Bin @(
            'ir', (Fwd (Join-Path $RtDir 'rt.glorious')), '--raw-rt',
            '-o', (Fwd $RtBc), '--library', $LibFwd, '--stats'
        ) (Join-Path $Tmp 'rt-ir.log') $null
        Invoke-Pool @(
            @{ Exe = $ClangExe; Args = @("--target=$Triple", '-O2', '-c', $WinShimC, '-o', $SwO); Log = "$Tmp\sw.log" },
            @{ Exe = $ClangExe; Args = @("--target=$Triple", '-O2', '-ffunction-sections', '-fdata-sections', '-c', (Join-Path $RtDir 'intrinsics.c'), '-o', $IntrO); Log = "$Tmp\intr.log" },
            @{ Exe = $ClangExe; Args = @("--target=$Triple", '-O2', '-ffunction-sections', '-fdata-sections', '-c', (Join-Path $RtDir 'abi_shims.c'), '-o', $AbiO); Log = "$Tmp\abi.log" }
        ) $Jobs
        $null = Wait-Tool $irTask
        Invoke-Tool $ClangExe @(
            "--target=$Triple", '-O2', '-ffunction-sections', '-fdata-sections',
            '-Wno-override-module', '-c', $RtBc, '-o', $RtO
        ) (Join-Path $Tmp 'rt-cc.log')
        Invoke-Tool $ObjcopyExe @(
            '--redefine-sym', 'free=glo3_win_free',
            '--redefine-sym', 'realloc=glo3_win_realloc',
            $RtO
        ) (Join-Path $Tmp 'rt-objcopy.log')
        $RtTmp = Join-Path $Tmp 'libglorious_rt_win64.a'
        Invoke-Tool $ArExe @('rcs', $RtTmp, $RtO, $SwO, $IntrO, $AbiO) (Join-Path $Tmp 'rt-ar.log')
        Move-Item -Force $RtTmp $RtOut
        Write-Host "[bootstrap runtime-only] done in $(Format-Duration $tBoot.Elapsed): $RtOut"
        return
    }

    # ---- Step 1: Stage 0 (sharded parallel C99 compile) --------------------------------
    $tStep = [Diagnostics.Stopwatch]::StartNew()
    Write-Host "[bootstrap 1/5] obtaining and verifying C99 seeds, compiling Stage 0 ($Stage0Shards shards, $Jobs jobs)..."
    Copy-Or-Fetch-Seed $Tmp
    $SeedC = Join-Path $Tmp 'gloriousc.c'
    $SeedRtC = Join-Path $Tmp 'glorious_rt.c'
    Expand-VerifiedGzip (Join-Path $Tmp 'gloriousc.c.gz') $Seed['GLORIOUSC_SHA256'] $SeedC
    Expand-VerifiedGzip (Join-Path $Tmp 'glorious_rt.c.gz') $Seed['GLORIOUS_RT_SHA256'] $SeedRtC

    $SeedRtO = Join-Path $Tmp 's0-rt.o'

    $S0Dir = Join-Path $Tmp 's0'
    New-Item -ItemType Directory -Force $S0Dir | Out-Null
    $gcBytes = (Get-Item $SeedC).Length
    $awkTask = Start-Tool $Awk @(
        '-v', "dir=$(Fwd $S0Dir)",
        '-v', "shards=$Stage0Shards",
        '-v', "total=$gcBytes",
        '-f', (Fwd (Join-Path $Root 'compiler\bootstrap\c99-shard.awk')),
        (Fwd $SeedC)
    ) (Join-Path $Tmp 'awk.log') (Join-Path $Tmp 'awk.out')

    Invoke-Pool @(
        @{ Exe = $ClangExe; Args = @("--target=$Triple", '-O2', '-c', $WinShimC, '-o', $SwO); Log = "$Tmp\sw.log" },
        @{ Exe = $ClangExe; Args = @("--target=$Triple", '-O2', '-ffunction-sections', '-fdata-sections', '-c', (Join-Path $RtDir 'intrinsics.c'), '-o', $IntrO); Log = "$Tmp\intr.log" },
        @{ Exe = $ClangExe; Args = @("--target=$Triple", '-O2', '-ffunction-sections', '-fdata-sections', '-c', (Join-Path $RtDir 'abi_shims.c'), '-o', $AbiO); Log = "$Tmp\abi.log" },
        @{ Exe = $ClangExe; Args = @("--target=$Triple", '-std=c99', '-O1', '-w', '-c', $SeedRtC, '-o', $SeedRtO); Log = "$Tmp\s0-rt.log" }
    ) $Jobs
    $null = Wait-Tool $awkTask

    $shardList = Get-Content (Join-Path $S0Dir 'list') | Where-Object { $_ }
    $shardJobs = foreach ($f in $shardList) {
        $src = Join-Path $S0Dir $f
        @{
            Exe  = $ClangExe
            Args = @("--target=$Triple", '-std=c99', '-O1', '-w', '-c', $src, '-o', ($src -replace '\.c$', '.o'))
            Log  = "$src.log"
        }
    }
    Invoke-Pool @($shardJobs) $Jobs

    $Rsp = Join-Path $Tmp 'stage0.rsp'
    $s0Objs = @($shardList | ForEach-Object { Fwd ((Join-Path $S0Dir $_) -replace '\.c$', '.o') }) +
        @($SeedRtO, $SwO, $IntrO, $AbiO | ForEach-Object { Fwd $_ })
    Set-Content $Rsp ($s0Objs | ForEach-Object { '"' + $_ + '"' }) -Encoding Ascii
    $Stage0 = Join-Path $Tmp 'gloriousc-stage0.exe'
    Invoke-Tool $ClangExe (@("--target=$Triple", "@$Rsp") + $SysLibs + @('-o', $Stage0)) (Join-Path $Tmp 's0-link.log')
    Remove-Item $S0Dir -Recurse -Force
    Remove-Item $SeedC, $SeedRtC -Force
    Write-Host "[bootstrap 1/5] done in $(Format-Duration $tStep.Elapsed)"

    # ---- Step 2: Native Windows runtime archive ----------------------------------------
    $tStep.Restart()
    $LibFwd = Fwd $LibDir
    Write-Host "[bootstrap 2/5] building native $RtOut via Stage 0..."
    $RtBc = Join-Path $Tmp 'rt.bc'
    $RtO = Join-Path $Tmp 'rt.o'
    Invoke-Tool $Stage0 @(
        'ir', (Fwd (Join-Path $RtDir 'rt.glorious')), '--raw-rt',
        '-o', (Fwd $RtBc), '--library', $LibFwd, '--stats'
    ) (Join-Path $Tmp 'rt-ir.log')
    Invoke-Tool $ClangExe @(
        "--target=$Triple", '-O2', '-ffunction-sections', '-fdata-sections',
        '-Wno-override-module', '-c', $RtBc, '-o', $RtO
    ) (Join-Path $Tmp 'rt-cc.log')
    Invoke-Tool $ObjcopyExe @(
        '--redefine-sym', 'free=glo3_win_free',
        '--redefine-sym', 'realloc=glo3_win_realloc',
        $RtO
    ) (Join-Path $Tmp 'rt-objcopy.log')
    $RtTmp = Join-Path $Tmp 'libglorious_rt_win64.a'
    Invoke-Tool $ArExe @('rcs', $RtTmp, $RtO, $SwO, $IntrO, $AbiO) (Join-Path $Tmp 'rt-ar.log')
    Move-Item -Force $RtTmp $RtOut
    Write-Host "[bootstrap 2/5] done in $(Format-Duration $tStep.Elapsed)"

    # ---- Step 3: Stage 1 native glorious2 via Stage 0 ----------------------------------
    $tStep.Restart()
    Write-Host '[bootstrap 3/5] building Stage 1 native glorious2.exe via Stage 0...'
    $G2Src = Fwd (Join-Path $Root 'compiler\glorious2.glorious')
    $G1Bc = Join-Path $Tmp 'glorious2-stage1.bc'
    $G1O = Join-Path $Tmp 'glorious2-stage1.o'
    $Stage1 = Join-Path $Tmp 'glorious2-stage1.exe'
    Invoke-Tool $Stage0 @('ir', $G2Src, '-o', (Fwd $G1Bc), '--library', $LibFwd, '--stats') (Join-Path $Tmp 's1-ir.log')
    Invoke-Tool $ClangExe @("--target=$Triple", '-O0', '-Wno-override-module', '-c', $G1Bc, '-o', $G1O) (Join-Path $Tmp 's1-cc.log')
    Invoke-Tool $ClangExe (@("--target=$Triple", $G1O, $RtOut) + $SysLibs + @('-o', $Stage1)) (Join-Path $Tmp 's1-link.log')
    Remove-Item $G1Bc, $G1O -Force
    Write-Host "[bootstrap 3/5] done in $(Format-Duration $tStep.Elapsed)"

    # ---- Step 4: Stage 2 optimized glorious2 -------------------------------------------
    $tStep.Restart()
    Write-Host '[bootstrap 4/5] building Stage 2 optimized glorious2.exe via Stage 1 glorious2.exe...'
    $env:GLORIOUS_LIBRARY = $LibFwd
    $env:GLORIOUS_RT = (Fwd $RtOut)
    $env:GLORIOUS_JOBS = "$Jobs"
    Remove-Item Env:GLORIOUS_WIN_RT -ErrorAction SilentlyContinue

    $Stage2Tmp = Join-Path $Tmp 'glorious2-stage2.exe'
    $Stage2Out = Join-Path $OutDir 'glorious2.exe'
    $env:GLORIOUS_CACHE_DIR = Join-Path $Tmp 'cache-s2'
    New-Item -ItemType Directory -Force $env:GLORIOUS_CACHE_DIR | Out-Null
    Invoke-Tool $Stage1 @(
        'native', $G2Src, '-o', (Fwd $Stage2Tmp), '--library', $LibFwd, '--no-cache', '--stats'
    ) (Join-Path $Tmp 's2-g2.log')
    Move-Item -Force $Stage2Tmp $Stage2Out
    Write-Host "[bootstrap 4/5] done in $(Format-Duration $tStep.Elapsed)"

    # ---- Step 5: Stage 2 optimized gloriousc + Stage 1 == Stage 2 Core IR fixed point --
    $tStep.Restart()
    Write-Host '[bootstrap 5/5] building Stage 2 optimized gloriousc.exe and verifying Stage 1 == Stage 2 Core IR fixed point...'
    $GcSrc = Fwd (Join-Path $Root 'compiler\gloriousc.glorious')
    $Stage2CTmp = Join-Path $Tmp 'gloriousc-stage2.exe'
    $Stage2COut = Join-Path $OutDir 'gloriousc.exe'
    $env:GLORIOUS_CACHE_DIR = Join-Path $Tmp 'cache-s2c'
    New-Item -ItemType Directory -Force $env:GLORIOUS_CACHE_DIR | Out-Null
    Invoke-Tool $Stage2Out @(
        'native', $GcSrc, '-o', (Fwd $Stage2CTmp), '--library', $LibFwd, '--no-cache', '--stats'
    ) (Join-Path $Tmp 's2-gc.log')

    $Core1 = Join-Path $Tmp 'stage1.core'
    $Core2 = Join-Path $Tmp 'stage2.core'
    $tC1 = Start-Tool $Stage1 @('core', $GcSrc, '-o', (Fwd $Core1), '--library', $LibFwd, '--stats') (Join-Path $Tmp 'core1.log') $null
    $tC2 = Start-Tool $Stage2CTmp @('core', $GcSrc, '-o', (Fwd $Core2), '--library', $LibFwd, '--stats') (Join-Path $Tmp 'core2.log') $null
    $null = Wait-Tool $tC1
    $null = Wait-Tool $tC2
    if ((Get-FileHash $Core1 -Algorithm SHA256).Hash -ne (Get-FileHash $Core2 -Algorithm SHA256).Hash) {
        Die 'Stage 1 and Stage 2 Core IR differ!'
    }
    Move-Item -Force $Stage2CTmp $Stage2COut
    Write-Host "[bootstrap 5/5] Stage 1 == Stage 2 Core IR bit-for-bit identical! ($(Format-Duration $tStep.Elapsed))"

    Write-Host "[bootstrap] done in $(Format-Duration $tBoot.Elapsed):"
    Write-Host "  $RtOut"
    Write-Host "  $Stage2COut"
    Write-Host "  $Stage2Out"
} finally {
    if (-not $KeepTemp -and (Test-Path $Tmp)) {
        Remove-Item $Tmp -Recurse -Force -ErrorAction SilentlyContinue
    }
}
