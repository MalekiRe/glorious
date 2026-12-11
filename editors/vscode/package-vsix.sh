#!/bin/sh
# package-vsix.sh — Zero-dependency deterministic VSIX packager for editors/vscode/.
#
# Produces a valid VS Code / OpenVSX `.vsix` archive (`[Content_Types].xml`,
# `extension.vsixmanifest`, `extension/...`) directly from `editors/vscode/`
# using only POSIX sh and Python 3's standard library (no npm/node/vsce needed).
#
# Usage:
#   sh editors/vscode/package-vsix.sh [-o OUTPUT.vsix] [--sha256]
set -eu

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)
OUT_PATH="$SCRIPT_DIR/glorious-vscode.vsix"
WRITE_SHA256=0

usage() {
    cat <<'EOF'
usage: sh editors/vscode/package-vsix.sh [-o OUTPUT.vsix] [--sha256]

Packages editors/vscode/ into a valid VS Code / OpenVSX .vsix archive
with zero external npm/Node dependencies.
EOF
}

while [ $# -gt 0 ]; do
    case "$1" in
        -o|--output)
            [ $# -ge 2 ] || { echo "package-vsix.sh: error: $1 requires a path" >&2; exit 2; }
            OUT_PATH=$2
            shift 2
            ;;
        --sha256)
            WRITE_SHA256=1
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        -*)
            echo "package-vsix.sh: error: unknown option: $1" >&2
            usage >&2
            exit 2
            ;;
        *)
            OUT_PATH=$1
            shift
            ;;
    esac
done

command -v python3 >/dev/null 2>&1 || {
    echo "package-vsix.sh: error: python3 is required to package .vsix archive" >&2
    exit 1
}

OUT_DIR=$(dirname "$OUT_PATH")
mkdir -p "$OUT_DIR"

python3 - "$SCRIPT_DIR" "$REPO_ROOT" "$OUT_PATH" <<'PY'
import json
import os
import sys
import xml.sax.saxutils as sax
import zipfile

vs_dir, repo_root, out_path = sys.argv[1], sys.argv[2], sys.argv[3]

pkg_path = os.path.join(vs_dir, "package.json")
with open(pkg_path, "r", encoding="utf-8") as f:
    pkg = json.load(f)

name = pkg["name"]
publisher = pkg["publisher"]
version = pkg["version"]
display_name = pkg.get("displayName", name)
description = pkg.get("description", "")
engine = pkg.get("engines", {}).get("vscode", "^1.85.0")
categories = ",".join(pkg.get("categories", ["Programming Languages"]))
tags = ",".join(pkg.get("keywords", []))
repo_url = ""
if isinstance(pkg.get("repository"), dict):
    repo_url = pkg["repository"].get("url", "")
elif isinstance(pkg.get("repository"), str):
    repo_url = pkg["repository"]

required_files = [
    ("extension/package.json", os.path.join(vs_dir, "package.json")),
    ("extension/extension.js", os.path.join(vs_dir, "extension.js")),
    ("extension/language-configuration.json", os.path.join(vs_dir, "language-configuration.json")),
    ("extension/syntaxes/glorious.tmLanguage.json", os.path.join(vs_dir, "syntaxes", "glorious.tmLanguage.json")),
]

for arcname, src in required_files:
    if not os.path.isfile(src):
        sys.stderr.write(f"package-vsix.sh: error: missing required file {src}\n")
        sys.exit(1)

readme_candidates = [
    os.path.join(vs_dir, "README.md"),
    os.path.join(repo_root, "editors", "README.md"),
]
readme_bytes = None
for cand in readme_candidates:
    if os.path.isfile(cand):
        with open(cand, "rb") as rf:
            readme_bytes = rf.read()
        break
if readme_bytes is None:
    readme_bytes = f"# {display_name}\n\n{description}\n".encode("utf-8")

license_candidates = [
    os.path.join(vs_dir, "LICENSE"),
    os.path.join(repo_root, "LICENSE"),
]
license_bytes = None
for cand in license_candidates:
    if os.path.isfile(cand):
        with open(cand, "rb") as lf:
            license_bytes = lf.read()
        break
if license_bytes is None:
    license_bytes = (
        f"Glorious VS Code Extension ({publisher}.{name})\n"
        f"License: {pkg.get('license', 'MIT')}\n"
        f"Repository: {repo_url}\n"
    ).encode("utf-8")

content_types_xml = """<?xml version="1.0" encoding="utf-8"?>
<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">
  <Default Extension=".json" ContentType="application/json"/>
  <Default Extension=".js" ContentType="application/javascript"/>
  <Default Extension=".md" ContentType="text/markdown"/>
  <Default Extension=".txt" ContentType="text/plain"/>
  <Default Extension=".vsixmanifest" ContentType="text/xml"/>
</Types>
""".encode("utf-8")

def esc(v: str) -> str:
    return sax.escape(v, {'"': "&quot;", "'": "&apos;"})

repo_props = ""
if repo_url:
    repo_props = (
        f'      <Property Id="Microsoft.VisualStudio.Services.Links.Source" Value="{esc(repo_url)}"/>\n'
        f'      <Property Id="Microsoft.VisualStudio.Services.Links.Git" Value="{esc(repo_url)}"/>\n'
    )

vsixmanifest_xml = f"""<?xml version="1.0" encoding="utf-8"?>
<PackageManifest Version="2.0.0" xmlns="http://schemas.microsoft.com/developer/vsx-schema/2011" xmlns:d="http://schemas.microsoft.com/developer/vsx-schema-design/2011">
  <Metadata>
    <Identity Language="en-US" Id="{esc(name)}" Version="{esc(version)}" Publisher="{esc(publisher)}"/>
    <DisplayName>{esc(display_name)}</DisplayName>
    <Description xml:space="preserve">{esc(description)}</Description>
    <Tags>{esc(tags)}</Tags>
    <Categories>{esc(categories)}</Categories>
    <GalleryFlags>Public</GalleryFlags>
    <Properties>
      <Property Id="Microsoft.VisualStudio.Code.Engine" Value="{esc(engine)}"/>
      <Property Id="Microsoft.VisualStudio.Code.ExtensionDependencies" Value=""/>
      <Property Id="Microsoft.VisualStudio.Code.ExtensionPack" Value=""/>
      <Property Id="Microsoft.VisualStudio.Code.ExtensionKind" Value="workspace"/>
      <Property Id="Microsoft.VisualStudio.Code.LocalizedLanguages" Value=""/>
{repo_props}    </Properties>
    <License>extension/LICENSE</License>
  </Metadata>
  <Installation>
    <InstallationTarget Id="Microsoft.VisualStudio.Code"/>
  </Installation>
  <Dependencies/>
  <Assets>
    <Asset Type="Microsoft.VisualStudio.Code.Manifest" Path="extension/package.json" Addressable="true"/>
    <Asset Type="Microsoft.VisualStudio.Services.Content.Details" Path="extension/README.md" Addressable="true"/>
    <Asset Type="Microsoft.VisualStudio.Services.Content.License" Path="extension/LICENSE" Addressable="true"/>
  </Assets>
</PackageManifest>
""".encode("utf-8")

entries = [
    ("[Content_Types].xml", content_types_xml),
    ("extension.vsixmanifest", vsixmanifest_xml),
    ("extension/LICENSE", license_bytes),
    ("extension/README.md", readme_bytes),
]
for arcname, src in required_files:
    with open(src, "rb") as sf:
        entries.append((arcname, sf.read()))

entries.sort(key=lambda pair: pair[0])

FIXED_DT = (2024, 1, 1, 0, 0, 0)
with zipfile.ZipFile(out_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
    for arcname, data in entries:
        zi = zipfile.ZipInfo(filename=arcname, date_time=FIXED_DT)
        zi.compress_type = zipfile.ZIP_DEFLATED
        zi.external_attr = 0o644 << 16
        zf.writestr(zi, data)

# Self-verify generated archive
with zipfile.ZipFile(out_path, "r") as zf:
    bad = zf.testzip()
    if bad is not None:
        sys.stderr.write(f"package-vsix.sh: error: corrupt zip member {bad}\n")
        sys.exit(1)
    names = set(zf.namelist())
    for expected in (
        "[Content_Types].xml",
        "extension.vsixmanifest",
        "extension/package.json",
        "extension/extension.js",
        "extension/language-configuration.json",
        "extension/syntaxes/glorious.tmLanguage.json",
    ):
        if expected not in names:
            sys.stderr.write(f"package-vsix.sh: error: missing {expected} in {out_path}\n")
            sys.exit(1)

size = os.path.getsize(out_path)
print(f"PACKAGED VSIX: {out_path} ({size} bytes, {len(entries)} entries)")
PY

if [ "$WRITE_SHA256" -eq 1 ]; then
    out_dir=$(cd "$(dirname "$OUT_PATH")" && pwd)
    out_base=$(basename "$OUT_PATH")
    if command -v sha256sum >/dev/null 2>&1; then
        (cd "$out_dir" && sha256sum "$out_base" > "${out_base}.sha256")
    elif command -v shasum >/dev/null 2>&1; then
        (cd "$out_dir" && shasum -a 256 "$out_base" > "${out_base}.sha256")
    else
        echo "package-vsix.sh: error: sha256sum/shasum not found" >&2
        exit 1
    fi
fi
