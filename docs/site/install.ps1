<#
.SYNOPSIS
    Glorious Toolchain Installer for Windows (gloriousup style).

.DESCRIPTION
    Downloads (or installs offline via -FromLocal) the Glorious Windows x86-64 toolchain
    (`glorious2.exe`, `glorious-build.exe`, `glorious-lsp.exe`, `glorious-fmt.exe`,
    `glorious-lint.exe`, `glorious-doc.exe`, `glorious-verify.exe`), standard library
    (`library\`), and runtime (`compiler\runtime\`), verifies the SHA-256 checksum,
    installs all shipped `.exe` tools and `glorious.cmd` into `$env:USERPROFILE\.glorious\bin`,
    and configures user environment variables.

.EXAMPLE
    irm https://malekire.github.io/glorious/install.ps1 | iex

.EXAMPLE
    .\install.ps1 -FromLocal .\glorious-windows-x86_64.zip -GloriousHome C:\temp\glorious -NoModifyPath
#>
[CmdletBinding()]
param(
    [Alias("Version")]
    [string]$Channel = $(if ($env:GLORIOUS_CHANNEL) { $env:GLORIOUS_CHANNEL } else { "nightly" }),
    [string]$ReleaseUrl = $env:GLORIOUS_RELEASE_URL,
    [string]$FromLocal = "",
    [string]$Sha256File = "",
    [string]$Toolchain = "",
    [string]$GloriousHome = $(if ($env:GLORIOUS_HOME) { $env:GLORIOUS_HOME } else { Join-Path $env:USERPROFILE ".glorious" }),
    [switch]$NoModifyPath,
    [switch]$DryRun
)

$ErrorActionPreference = "Stop"
$Repo = if ($env:GLORIOUS_REPO) { $env:GLORIOUS_REPO } else { "MalekiRe/glorious" }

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
$asset = "glorious-windows-$arch.zip"
$downloadUrl = if ($ReleaseUrl) {
    $trimmed = $ReleaseUrl.TrimEnd("/")
    if ($trimmed.EndsWith("/download")) {
        "$trimmed/$Channel/$asset"
    } else {
        "$trimmed/$asset"
    }
} else {
    "https://github.com/$Repo/releases/download/$Channel/$asset"
}

if ($DryRun) {
    Write-Info "Dry run — no files or environment variables will be modified."
    Write-Host "  Channel:       $Channel"
    Write-Host "  Source:        $(if ($FromLocal -ne '') { $FromLocal } else { $downloadUrl })"
    Write-Host "  GloriousHome:  $GloriousHome"
    Write-Host "  BinDir:        $(Join-Path $GloriousHome 'bin')"
    Write-Host "  Tools:         glorious2, glorious (glorious.cmd), glorious-build, glorious-lsp, glorious-fmt, glorious-lint, glorious-doc, glorious-verify"
    return
}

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
        $archive = Join-Path $work $asset
        $csum = Join-Path $work "$asset.sha256"
        Write-Info "Installing Glorious ($Channel) for Windows $arch into $GloriousHome..."
        Write-Info "Downloading $downloadUrl"
        Invoke-WebRequest -Uri $downloadUrl -OutFile $archive -UseBasicParsing
        $hasChecksum = $false
        try {
            Invoke-WebRequest -Uri "$downloadUrl.sha256" -OutFile $csum -UseBasicParsing
            $hasChecksum = $true
        } catch {
            Write-Warning "Checksum file unavailable ($downloadUrl.sha256); skipping verification."
        }
        if ($hasChecksum) {
            Test-Sha256 -ArchivePath $archive -ChecksumPath $csum
        }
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

    $entries = Get-ChildItem -LiteralPath $unpackDir
    $srcDir = if ($entries.Count -eq 1 -and $entries[0].PSIsContainer) { $entries[0].FullName } else { $unpackDir }

    if (-not (Test-Path -LiteralPath (Join-Path $srcDir "library"))) {
        throw "Invalid Glorious release archive: missing library\ directory"
    }

    $tcName = if ($Toolchain -ne "") {
        $Toolchain
    } elseif (Test-Path -LiteralPath (Join-Path $srcDir "VERSION")) {
        (Get-Content -LiteralPath (Join-Path $srcDir "VERSION") -TotalCount 1).Trim()
    } else {
        $Channel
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

    # Install all shipped .exe tools directly into $GloriousHome\bin
    $installedTools = New-Object System.Collections.Generic.List[string]
    foreach ($subDir in @("bin", "lib\glorious")) {
        $candidateDir = Join-Path $tcDir $subDir
        if (Test-Path -LiteralPath $candidateDir) {
            foreach ($exe in Get-ChildItem -LiteralPath $candidateDir -Filter "*.exe" -File) {
                Copy-Item -LiteralPath $exe.FullName -Destination (Join-Path $binDir $exe.Name) -Force
                $baseName = [System.IO.Path]::GetFileNameWithoutExtension($exe.Name)
                if (-not $installedTools.Contains($baseName)) {
                    $installedTools.Add($baseName)
                }
            }
        }
    }

    $g2Exe = Join-Path $binDir "glorious2.exe"
    if (Test-Path -LiteralPath $g2Exe) {
        Set-Content -LiteralPath (Join-Path $binDir "glorious.cmd") -Value "@echo off`r`n`"%~dp0glorious2.exe`" %*" -Encoding ASCII
    }

    $libDir = Join-Path $tcDir "library"
    $rtFile = Join-Path $tcDir "compiler\runtime\libglorious_rt_win64.a"

    if (-not $NoModifyPath) {
        $userPath = [Environment]::GetEnvironmentVariable("Path", "User")
        if (-not $userPath) { $userPath = "" }
        $parts = $userPath -split ';' | Where-Object { $_ -ne "" }
        if ($parts -notcontains $binDir) {
            $newPath = if ($userPath) { "$binDir;$userPath" } else { $binDir }
            [Environment]::SetEnvironmentVariable("Path", $newPath, "User")
            Write-Info "Added $binDir to your user PATH."
        }
        [Environment]::SetEnvironmentVariable("GLORIOUS_LIBRARY", $libDir, "User")
        if (Test-Path -LiteralPath $rtFile) {
            [Environment]::SetEnvironmentVariable("GLORIOUS_RT", $rtFile, "User")
        }
        if (Test-Path -LiteralPath $g2Exe) {
            [Environment]::SetEnvironmentVariable("GLORIOUS", $g2Exe, "User")
        }
    }

    Write-Host ""
    Write-Info "Glorious ($tcName) is installed into $GloriousHome!"
    Write-Host "  Binaries: $binDir"
    Write-Host "  Stdlib:   $libDir"
    Write-Host "  Tools:    glorious2, glorious-build, glorious-lsp, glorious-fmt, glorious-lint, glorious-doc, glorious-verify"
    if ($installedTools.Count -gt 0) {
        Write-Host "  Shipped:  $($installedTools -join ', ')"
    }
    Write-Host ""
    Write-Host "Restart your terminal and run:"
    Write-Host "  glorious2 --help"
    Write-Host "  glorious-build --help"
    Write-Host "  glorious-lsp --help"
    Write-Host "  glorious-fmt --help"
    Write-Host "  glorious-lint --help"
    Write-Host "  glorious-doc --help"
    Write-Host "  glorious-verify selftest"
    Write-Host ""
    Write-Host "VS Code extension (.vsix):"
    Write-Host "  https://github.com/$Repo/releases/download/$Channel/glorious-vscode.vsix"
} finally {
    if (Test-Path -LiteralPath $work) {
        Remove-Item -LiteralPath $work -Recurse -Force -ErrorAction SilentlyContinue
    }
}
