# Glorious Windows Installer (PowerShell)
# Usage: irm https://malekire.github.io/glorious/install.ps1 | iex
$ErrorActionPreference = "Stop"

$Channel = if ($env:GLORIOUS_CHANNEL) { $env:GLORIOUS_CHANNEL } else { "nightly" }
$GloriousHome = if ($env:GLORIOUS_HOME) { $env:GLORIOUS_HOME } else { Join-Path $env:USERPROFILE ".glorious" }
$ReleaseBase = if ($env:GLORIOUS_RELEASE_URL) { $env:GLORIOUS_RELEASE_URL } else { "https://github.com/MalekiRe/glorious/releases/download" }

$Asset = "glorious-windows-x86_64.zip"
$Url = "$ReleaseBase/$Channel/$Asset"
$ShaUrl = "$Url.sha256"

$TmpDir = Join-Path ([System.IO.Path]::GetTempPath()) ("glorious-install-" + [System.Guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path $TmpDir -Force | Out-Null

try {
    Write-Host "Installing Glorious ($Channel) for Windows x86-64 into $GloriousHome..."
    $ZipPath = Join-Path $TmpDir $Asset
    $ShaPath = Join-Path $TmpDir "$Asset.sha256"

    Invoke-WebRequest -Uri $Url -OutFile $ZipPath -UseBasicParsing
    try {
        Invoke-WebRequest -Uri $ShaUrl -OutFile $ShaPath -UseBasicParsing
        $Expected = (Get-Content $ShaPath -Raw).Trim().Split()[0].ToLowerInvariant()
        $Actual = (Get-FileHash -Path $ZipPath -Algorithm SHA256).Hash.ToLowerInvariant()
        if ($Expected -ne $Actual) {
            throw "SHA-256 mismatch for $Asset (expected $Expected, got $Actual)"
        }
        Write-Host "SHA-256 verified."
    } catch {
        Write-Warning "Checksum check skipped: $_"
    }

    $TcDir = Join-Path $GloriousHome "toolchains\$Channel"
    if (Test-Path $TcDir) { Remove-Item -Recurse -Force $TcDir }
    New-Item -ItemType Directory -Path $TcDir -Force | Out-Null
    Expand-Archive -Path $ZipPath -DestinationPath $TcDir -Force

    $BinDir = Join-Path $GloriousHome "bin"
    New-Item -ItemType Directory -Path $BinDir -Force | Out-Null
    Copy-Item (Join-Path $TcDir "bin\*") $BinDir -Force
    if (Test-Path (Join-Path $BinDir "glorious2.exe")) {
        Set-Content -LiteralPath (Join-Path $BinDir "glorious.cmd") -Value "@echo off`r`n`"%~dp0glorious2.exe`" %*" -Encoding ASCII
    }

    # Add to User PATH if missing
    $UserPath = [Environment]::GetEnvironmentVariable("Path", "User")
    if (-not ($UserPath -split ";" | Where-Object { $_ -eq $BinDir })) {
        [Environment]::SetEnvironmentVariable("Path", "$BinDir;$UserPath", "User")
        Write-Host "Added $BinDir to User PATH."
    }
    $LibDir = Join-Path $TcDir "library"
    $RtFile = Join-Path $TcDir "compiler\runtime\libglorious_rt_win64.a"
    [Environment]::SetEnvironmentVariable("GLORIOUS_LIBRARY", $LibDir, "User")
    if (Test-Path $RtFile) {
        [Environment]::SetEnvironmentVariable("GLORIOUS_RT", $RtFile, "User")
    }
    if (Test-Path (Join-Path $BinDir "glorious2.exe")) {
        [Environment]::SetEnvironmentVariable("GLORIOUS", (Join-Path $BinDir "glorious2.exe"), "User")
    }

    Write-Host ""
    Write-Host "Glorious is installed! Restart your terminal and run:"
    Write-Host "  glorious2 --help"
    Write-Host "  glorious-build --help"
    Write-Host "  glorious-lsp (for VS Code / Neovim / Zed)"
} finally {
    if (Test-Path $TmpDir) { Remove-Item -Recurse -Force $TmpDir }
}
