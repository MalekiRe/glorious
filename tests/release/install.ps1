<#
.SYNOPSIS
    Glorious Toolchain Installer for Windows (gloriousup style).

.DESCRIPTION
    Downloads (or installs offline via -FromLocal) the Glorious compiler (`glorious2.exe`),
    standard library (`library\`), and runtime (`compiler\runtime\`), verifies the SHA-256
    checksum, and installs them into $env:USERPROFILE\.glorious\bin.

.EXAMPLE
    irm https://github.com/MalekiRe/glorious/releases/download/nightly/install.ps1 | iex

.EXAMPLE
    .\install.ps1 -FromLocal .\glorious-0.2.0-x86_64-windows.zip -GloriousHome C:\temp\glorious
#>
[CmdletBinding()]
param(
    [string]$Version = "nightly",
    [string]$ReleaseUrl = $env:GLORIOUS_RELEASE_URL,
    [string]$FromLocal = "",
    [string]$Sha256File = "",
    [string]$Toolchain = "",
    [string]$GloriousHome = $(if ($env:GLORIOUS_HOME) { $env:GLORIOUS_HOME } else { Join-Path $env:USERPROFILE ".glorious" }),
    [switch]$NoModifyPath
)

$ErrorActionPreference = "Stop"
$Repo = if ($env:GLORIOUS_REPO) { $env:GLORIOUS_REPO } else { "MalekiRe/glorious" }
$DefaultBaseUrl = "https://github.com/$Repo/releases/download/nightly"

function Write-Info([string]$Msg) {
    Write-Host "==> $Msg" -ForegroundColor Cyan
}

function Test-Sha256([string]$ArchivePath, [string]$ChecksumPath) {
    if (-not (Test-Path -LiteralPath $ChecksumPath)) {
        throw "SHA-256 checksum file not found: $ChecksumPath"
    }
    $firstLine = (Get-Content -LiteralPath $ChecksumPath | Where-Object { $_.Trim() -ne "" } | Select-Object -First 1)
    if (-not $firstLine) {
        throw "Checksum file is empty: $ChecksumPath"
    }
    $expected = ($firstLine.Trim() -split '\s+')[0].ToLowerInvariant()
    $actual = (Get-FileHash -LiteralPath $ArchivePath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($actual -ne $expected) {
        throw "SHA-256 mismatch for $ArchivePath!`n  expected: $expected`n  actual:   $actual"
    }
    Write-Info "SHA-256 verified: $actual"
}

$arch = if ([System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture -eq "Arm64") { "aarch64" } else { "x86_64" }
$target = "$arch-windows"

$work = Join-Path ([System.IO.Path]::GetTempPath()) ("glorious-install-" + [System.Guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path $work -Force | Out-Null

try {
    $archive = ""
    $csum = ""

    if ($FromLocal -ne "") {
        if (-not (Test-Path -LiteralPath $FromLocal)) {
            throw "Local archive not found: $FromLocal"
        }
        $archive = (Resolve-Path -LiteralPath $FromLocal).Path
        if ($Sha256File -ne "") {
            $csum = (Resolve-Path -LiteralPath $Sha256File).Path
        } elseif (Test-Path -LiteralPath "$archive.sha256") {
            $csum = "$archive.sha256"
        }
        if ($csum -ne "") {
            Test-Sha256 -ArchivePath $archive -ChecksumPath $csum
        } else {
            Write-Warning "No .sha256 file found alongside $archive; skipping checksum verification."
        }
    } else {
        $baseUrl = if ($ReleaseUrl) {
            $ReleaseUrl.TrimEnd("/")
        } elseif ($Version -eq "nightly") {
            $DefaultBaseUrl
        } else {
            "https://github.com/$Repo/releases/download/$Version"
        }
        $verClean = $Version.TrimStart("v")
        $zipName = "glorious-$verClean-$target.zip"
        $archive = Join-Path $work $zipName
        $csum = Join-Path $work "$zipName.sha256"

        Write-Info "Downloading Glorious ($Version) for $target from $baseUrl"
        Invoke-WebRequest -Uri "$baseUrl/$zipName" -OutFile $archive -UseBasicParsing
        Invoke-WebRequest -Uri "$baseUrl/$zipName.sha256" -OutFile $csum -UseBasicParsing
        Test-Sha256 -ArchivePath $archive -ChecksumPath $csum
    }

    $unpackDir = Join-Path $work "unpack"
    New-Item -ItemType Directory -Path $unpackDir -Force | Out-Null
    Write-Info "Extracting archive..."
    if ($archive.EndsWith(".zip")) {
        Expand-Archive -LiteralPath $archive -DestinationPath $unpackDir -Force
    } elseif ($archive.EndsWith(".tar.gz") -or $archive.EndsWith(".tgz")) {
        & tar -xzf $archive -C $unpackDir
        if ($LASTEXITCODE -ne 0) { throw "tar extraction failed with exit code $LASTEXITCODE" }
    } else {
        throw "Unsupported archive format: $archive (expected .zip or .tar.gz)"
    }

    $entries = Get-ChildItem -LiteralPath $unpackDir -Directory
    $srcDir = if ($entries.Count -eq 1) { $entries[0].FullName } else { $unpackDir }

    if (-not (Test-Path -LiteralPath (Join-Path $srcDir "library"))) {
        throw "Invalid Glorious release archive: missing library\ directory"
    }

    $tcName = if ($Toolchain -ne "") {
        $Toolchain
    } elseif (Test-Path -LiteralPath (Join-Path $srcDir "VERSION")) {
        (Get-Content -LiteralPath (Join-Path $srcDir "VERSION") -TotalCount 1).Trim()
    } else {
        $Version
    }

    $tcDir = Join-Path (Join-Path $GloriousHome "toolchains") $tcName
    $binDir = Join-Path $GloriousHome "bin"
    New-Item -ItemType Directory -Path $binDir -Force | Out-Null
    if (Test-Path -LiteralPath $tcDir) {
        Remove-Item -LiteralPath $tcDir -Recurse -Force
    }
    New-Item -ItemType Directory -Path $tcDir -Force | Out-Null
    Copy-Item -Path (Join-Path $srcDir "*") -Destination $tcDir -Recurse -Force

    Set-Content -LiteralPath (Join-Path $GloriousHome "default") -Value $tcName -Encoding ASCII

    # Install glorious2.cmd / glorious.cmd wrappers into $GloriousHome\bin
    $shimCmd = @'
@echo off
setlocal
if "%GLORIOUS_HOME%"=="" set "GLORIOUS_HOME=%USERPROFILE%\.glorious"
if "%GLORIOUS_TOOLCHAIN%"=="" (
    if exist "%GLORIOUS_HOME%\default" set /p GLORIOUS_TOOLCHAIN=<"%GLORIOUS_HOME%\default"
)
set "TC_DIR=%GLORIOUS_HOME%\toolchains\%GLORIOUS_TOOLCHAIN%"
if "%GLORIOUS_LIBRARY%"=="" set "GLORIOUS_LIBRARY=%TC_DIR%\library"
if "%GLORIOUS_RT%"=="" set "GLORIOUS_RT=%TC_DIR%\compiler\runtime\libglorious_rt_win64.a"
if exist "%TC_DIR%\lib\glorious\glorious2.exe" (
    "%TC_DIR%\lib\glorious\glorious2.exe" %*
) else (
    "%TC_DIR%\bin\glorious2.exe" %*
)
'@
    Set-Content -LiteralPath (Join-Path $binDir "glorious2.cmd") -Value $shimCmd -Encoding ASCII
    Set-Content -LiteralPath (Join-Path $binDir "glorious.cmd") -Value $shimCmd -Encoding ASCII

    foreach ($tool in @("glorious-build", "glorious-lsp", "glorious-fmt", "glorious-lint", "glorious-vm")) {
        $hasLib = Test-Path -LiteralPath (Join-Path $tcDir "lib\glorious\$tool.exe")
        $hasBin = Test-Path -LiteralPath (Join-Path $tcDir "bin\$tool.exe")
        if ($hasLib -or $hasBin) {
            $toolCmd = @"
@echo off
setlocal
if "%GLORIOUS_HOME%"=="" set "GLORIOUS_HOME=%USERPROFILE%\.glorious"
if "%GLORIOUS_TOOLCHAIN%"=="" (
    if exist "%GLORIOUS_HOME%\default" set /p GLORIOUS_TOOLCHAIN=<"%GLORIOUS_HOME%\default"
)
set "TC_DIR=%GLORIOUS_HOME%\toolchains\%GLORIOUS_TOOLCHAIN%"
if "%GLORIOUS_LIBRARY%"=="" set "GLORIOUS_LIBRARY=%TC_DIR%\library"
if "%GLORIOUS_RT%"=="" set "GLORIOUS_RT=%TC_DIR%\compiler\runtime\libglorious_rt_win64.a"
if "%GLORIOUS%"=="" set "GLORIOUS=%GLORIOUS_HOME%\bin\glorious2.cmd"
if exist "%TC_DIR%\lib\glorious\$tool.exe" (
    "%TC_DIR%\lib\glorious\$tool.exe" %*
) else (
    "%TC_DIR%\bin\$tool.exe" %*
)
"@
            Set-Content -LiteralPath (Join-Path $binDir "$tool.cmd") -Value $toolCmd -Encoding ASCII
        }
    }

    Write-Info "Glorious ($tcName) installed into $GloriousHome"
    Write-Host "  Compiler: $binDir\glorious2.cmd"
    Write-Host "  Stdlib:   $tcDir\library"

    if (-not $NoModifyPath) {
        $userPath = [Environment]::GetEnvironmentVariable("Path", "User")
        if (-not $userPath) { $userPath = "" }
        $parts = $userPath -split ';' | Where-Object { $_ -ne "" }
        if ($parts -notcontains $binDir) {
            $newPath = if ($userPath) { "$binDir;$userPath" } else { $binDir }
            [Environment]::SetEnvironmentVariable("Path", $newPath, "User")
            Write-Info "Added $binDir to your user PATH (restart your terminal to take effect)."
        }
    }
} finally {
    if (Test-Path -LiteralPath $work) {
        Remove-Item -LiteralPath $work -Recurse -Force -ErrorAction SilentlyContinue
    }
}
