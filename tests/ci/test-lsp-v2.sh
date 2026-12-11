#!/bin/sh
# Comprehensive v2 test suite for `glorious-lsp` + VS Code extension (`editors/vscode/`):
# 1. Instant in-process diagnostics (zero scratch files, error codes, help, relatedInformation).
# 2. `Glorious.toml` + `Glorious.lock` cross-package resolution (path deps + cached git dep with subdir).
# 3. Glorious-native hover cards (effects `/ {Console}`, `/ {}`, `/ E`; ownership `Use<[1, 1]>`, `Use<[0, 1]>`, `Use<[0, *]>`; doc comments).
# 4. New syntax support (`..`, `..=`, `.?(@lbl)`, `.await`, `+=`..`>>=`, `<<`/`>>`/`~`, `for`, `gen`, `Yield`, `embed_bytes`/`embed_str`, `comptime`, `defer`).
# 5. JSON & grammar validation of `editors/vscode/`.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
LSP_BIN=${LSP:-$root/build/bootstrap/glorious-lsp}
LIB_DIR=${GLORIOUS_LIBRARY:-$root/library}

if [ ! -x "$LSP_BIN" ]; then
    echo "test-lsp-v2: missing LSP binary at $LSP_BIN" >&2
    exit 1
fi

python3 - "$root" "$LSP_BIN" "$LIB_DIR" <<'PY'
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT, LSP_BIN, LIB_DIR = sys.argv[1], sys.argv[2], sys.argv[3]

def frame(msg):
    body = json.dumps(msg).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("utf-8") + body

def run_lsp(messages, extra_env=None):
    payload = b"".join(frame(m) for m in messages)
    env = os.environ.copy()
    env["GLORIOUS_LIBRARY"] = LIB_DIR
    env["SKIP_GPU"] = "1"
    if extra_env:
        env.update(extra_env)
    proc = subprocess.run(
        ["timeout", "30s", LSP_BIN],
        input=payload,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
    )
    assert proc.returncode == 0, f"glorious-lsp exited {proc.returncode}: {proc.stderr.decode()}"
    raw = proc.stdout
    out = []
    pos = 0
    while pos < len(raw):
        hdr_end = raw.find(b"\r\n\r\n", pos)
        assert hdr_end != -1, f"malformed LSP framing at {pos}"
        hdr = raw[pos:hdr_end].decode("ascii")
        m = re.search(r"Content-Length:\s*(\d+)", hdr)
        assert m, f"missing Content-Length in {hdr!r}"
        n = int(m.group(1))
        body_start = hdr_end + 4
        body_end = body_start + n
        out.append(json.loads(raw[body_start:body_end].decode("utf-8")))
        pos = body_end
    return out

def by_id(resps, req_id):
    for r in resps:
        if r.get("id") == req_id:
            return r
    raise AssertionError(f"no response with id={req_id}")

def diags_for(resps, uri):
    return [
        r["params"]
        for r in resps
        if r.get("method") == "textDocument/publishDiagnostics"
        and r["params"].get("uri") == uri
    ]

# ---------------------------------------------------------------------------
# 1. Fast in-process diagnostics: zero scratch files, codes, help, relatedInfo
# ---------------------------------------------------------------------------
print("[1/5] Testing fast in-process diagnostics (zero scratch files, codes, help, relatedInformation)...")
work1 = tempfile.mkdtemp(prefix="glorious-lsp-v2-diag-")
try:
    fpath = os.path.join(work1, "sample.glorious")
    uri = "file://" + fpath
    src_type_err = (
        "fn main() -> i64 {\n"
        "    let x: i64 = \"hello\";\n"
        "    x\n"
        "}\n"
    )
    src_use_err = (
        "struct Token { id: i64 }\n"
        "impl Use<[1, 1]> for Token {}\n"
        "fn consume(t: Token) -> i64 { t.id }\n"
        "fn main() -> i64 {\n"
        "    let t = Token { id: 7 };\n"
        "    let a = consume(t);\n"
        "    let b = consume(t);\n"
        "    a + b\n"
        "}\n"
    )
    src_clean = "fn main() -> i64 { 42 }\n"
    with open(fpath, "w") as f:
        f.write(src_type_err)

    resps = run_lsp([
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": None, "capabilities": {}}},
        {"jsonrpc": "2.0", "method": "initialized", "params": {}},
        {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "glorious", "version": 1, "text": src_type_err}}},
        {"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": src_use_err}]}},
        {"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 3}, "contentChanges": [{"text": src_clean}]}},
        {"jsonrpc": "2.0", "id": 99, "method": "shutdown"},
        {"jsonrpc": "2.0", "method": "exit"},
    ])

    # Zero scratch files in project dir
    entries = os.listdir(work1)
    assert entries == ["sample.glorious"], f"unexpected scratch files left in project dir: {entries}"

    pubs = diags_for(resps, uri)
    assert len(pubs) == 3, f"expected 3 single-pass diagnostic publishes (no STAGE1 duplicates), got {len(pubs)}"

    # v1: type mismatch E0201 + help + relatedInformation
    d1 = pubs[0]["diagnostics"]
    assert len(d1) >= 1 and d1[0].get("code") == "E0201", f"expected E0201, got {d1}"
    assert "help:" in d1[0]["message"], f"expected help in message, got {d1[0]['message']}"
    assert d1[0].get("relatedInformation"), f"expected relatedInformation, got {d1[0]}"

    # v2: linear use-twice E0301 (or E030x)
    d2 = pubs[1]["diagnostics"]
    assert len(d2) >= 1 and d2[0].get("code", "").startswith("E03"), f"expected E03xx linearity error, got {d2}"

    # v3: clean
    assert pubs[2]["diagnostics"] == [], f"expected clean diagnostics, got {pubs[2]}"
    print("  PASS: in-process diagnostics (zero scratch files, E0201/E03xx, help, relatedInformation)")
finally:
    shutil.rmtree(work1, ignore_errors=True)

# ---------------------------------------------------------------------------
# 2. Glorious.toml + Glorious.lock multi-package resolution (path + git subdir)
# ---------------------------------------------------------------------------
print("[2/5] Testing Glorious.toml + Glorious.lock cross-package resolution (path + git subdir)...")
work2 = tempfile.mkdtemp(prefix="glorious-lsp-v2-pkg-")
try:
    fake_home = os.path.join(work2, "glorious-home")
    dep_math = os.path.join(work2, "dep_math")
    app_dir = os.path.join(work2, "app")
    os.makedirs(os.path.join(dep_math, "src", "extra"))
    os.makedirs(os.path.join(app_dir, "src"))

    # Path dependency `dep_math`
    with open(os.path.join(dep_math, "Glorious.toml"), "w") as f:
        f.write('[package]\nname = "dep_math"\nversion = "0.1.0"\nentry = "src/lib.glorious"\n')
    with open(os.path.join(dep_math, "src", "lib.glorious"), "w") as f:
        f.write(
            "pub mod extra;\n"
            "// Two-dimensional integer vector.\n"
            "pub struct Vec2 { pub x: i64, pub y: i64 }\n"
            "// Compute the dot product of two vectors.\n"
            "pub fn dot(a: Vec2, b: Vec2) -> i64 { a.x * b.x + a.y * b.y }\n"
        )
    with open(os.path.join(dep_math, "src", "extra", "extra.glorious"), "w") as f:
        f.write(
            "// Multiply a number by three.\n"
            "pub fn triple(n: i64) -> i64 { n * 3 }\n"
        )

    # Cached git dependency `gitlib` with monorepo `subdir = "subpkg"`
    # Key matches `FingerprintWriter::new("glorious-build/git-url", 1u32)` + `text(git_url)`.
    git_url = "https://example.com/org/mono-repo.git"
    url_hash = "dee60f8dcbc9bdc1"

    commit = "abcdef1234567890abcdef1234567890abcdef12"
    git_co = os.path.join(fake_home, "git", "checkouts", f"mono-repo-{url_hash}", commit)
    git_sub = os.path.join(git_co, "subpkg")
    os.makedirs(os.path.join(git_sub, "src"))
    with open(os.path.join(git_co, ".glorious-checkout"), "w") as f:
        f.write(commit + "\n")
    with open(os.path.join(git_sub, "Glorious.toml"), "w") as f:
        f.write('[package]\nname = "gitlib"\nversion = "0.2.0"\nentry = "src/lib.glorious"\n')
    with open(os.path.join(git_sub, "src", "lib.glorious"), "w") as f:
        f.write("// Value provided by a cached git monorepo package.\npub fn from_git_pkg() -> i64 { 99 }\n")

    # Root app `Glorious.toml` + `Glorious.lock`
    with open(os.path.join(app_dir, "Glorious.toml"), "w") as f:
        f.write(
            '[package]\n'
            'name = "app"\n'
            'version = "0.1.0"\n'
            'entry = "src/main.glorious"\n\n'
            '[dependencies]\n'
            'dep_math = { path = "../dep_math" }\n'
            f'gitlib = {{ git = "{git_url}", tag = "v0.2.0", subdir = "subpkg" }}\n'
        )
    with open(os.path.join(app_dir, "Glorious.lock"), "w") as f:
        f.write(
            'version = 2\n\n'
            '[[package]]\n'
            'name = "gitlib"\n'
            'version = "0.2.0"\n'
            f'source = "git+{git_url}?tag=v0.2.0#{commit}"\n'
            'subdir = "subpkg"\n'
        )
    main_path = os.path.join(app_dir, "src", "main.glorious")
    main_src = (
        "use dep_math::{Vec2, dot};\n"
        "use dep_math::extra::{triple};\n"
        "use gitlib::{from_git_pkg};\n"
        "\n"
        "fn main() -> i64 {\n"
        "    let a = Vec2 { x: 2, y: 3 };\n"
        "    let b = Vec2 { x: 4, y: 5 };\n"
        "    dot(a, b) + triple(2) + from_git_pkg()\n"
        "}\n"
    )
    with open(main_path, "w") as f:
        f.write(main_src)
    main_uri = "file://" + main_path

    resps = run_lsp([
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": None, "capabilities": {}}},
        {"jsonrpc": "2.0", "method": "initialized", "params": {}},
        {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": main_uri, "languageId": "glorious", "version": 1, "text": main_src}}},
        # id=2: go-to-definition on `dot` (line 7, col 5)
        {"jsonrpc": "2.0", "id": 2, "method": "textDocument/definition", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 7, "character": 5}}},
        # id=3: go-to-definition on `triple` (line 7, col 18)
        {"jsonrpc": "2.0", "id": 3, "method": "textDocument/definition", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 7, "character": 18}}},
        # id=4: go-to-definition on `from_git_pkg` (line 7, col 31)
        {"jsonrpc": "2.0", "id": 4, "method": "textDocument/definition", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 7, "character": 31}}},
        # id=5: hover on `dot` (line 7, col 5)
        {"jsonrpc": "2.0", "id": 5, "method": "textDocument/hover", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 7, "character": 5}}},
        # id=6: references on `dot` (line 7, col 5)
        {"jsonrpc": "2.0", "id": 6, "method": "textDocument/references", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 7, "character": 5}, "context": {"includeDeclaration": True}}},
        # id=7: completion after `dep_math::` (line 1, col 14 = right after `dep_math::`)
        {"jsonrpc": "2.0", "id": 7, "method": "textDocument/completion", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 1, "character": 14}}},
        {"jsonrpc": "2.0", "id": 99, "method": "shutdown"},
        {"jsonrpc": "2.0", "method": "exit"},
    ], extra_env={"GLORIOUS_HOME": fake_home})

    pubs = diags_for(resps, main_uri)
    assert len(pubs) == 1 and pubs[0]["diagnostics"] == [], f"expected zero unresolved-import errors, got {pubs}"

    def_dot = by_id(resps, 2)["result"]
    assert def_dot and def_dot[0]["uri"].endswith("/dep_math/src/lib.glorious"), f"bad def for dot: {def_dot}"

    def_triple = by_id(resps, 3)["result"]
    assert def_triple and def_triple[0]["uri"].endswith("/dep_math/src/extra/extra.glorious"), f"bad def for triple: {def_triple}"

    def_git = by_id(resps, 4)["result"]
    assert def_git and def_git[0]["uri"].endswith("/subpkg/src/lib.glorious"), f"bad def for from_git_pkg: {def_git}"

    hov_dot = by_id(resps, 5)["result"]["contents"]["value"]
    assert "fn dot(" in hov_dot and "dot product" in hov_dot and "*Effects:*" in hov_dot, f"unexpected hover for dot: {hov_dot}"

    refs_dot = by_id(resps, 6)["result"]
    ref_uris = {r["uri"] for r in refs_dot}
    assert any(u.endswith("/app/src/main.glorious") for u in ref_uris) and any(u.endswith("/dep_math/src/lib.glorious") for u in ref_uris), f"expected cross-package refs: {refs_dot}"

    comp_dep = by_id(resps, 7)["result"]
    comp_labels = {item["label"] for item in comp_dep}
    assert "dot" in comp_labels and "Vec2" in comp_labels, f"expected dep_math:: completions, got {comp_labels}"
    print("  PASS: Glorious.toml + Glorious.lock cross-package diagnostics, def, hover, refs, completion")
finally:
    shutil.rmtree(work2, ignore_errors=True)

# ---------------------------------------------------------------------------
# 3. Glorious-native hover cards: effects, ownership/linearity, doc comments
# ---------------------------------------------------------------------------
print("[3/5] Testing Glorious-native hover cards (effects, linearity, doc comments)...")
work3 = tempfile.mkdtemp(prefix="glorious-lsp-v2-hover-")
try:
    hpath = os.path.join(work3, "hover.glorious")
    huri = "file://" + hpath
    hsrc = (
        "// A linear capability token that must be consumed exactly once.\n"
        "struct LinearToken { fd: i64 }\n"
        "impl Use<[1, 1]> for LinearToken {}\n"
        "\n"
        "// A copyable 2D point.\n"
        "struct Pt { x: i64, y: i64 }\n"
        "impl Use<[0, *]> for Pt {}\n"
        "\n"
        "// Prints a greeting to the console.\n"
        "fn greet(name: &str) / {Console} { println(name) }\n"
        "\n"
        "// Pure addition helper.\n"
        "fn add(a: i64, b: i64) -> i64 { a + b }\n"
        "\n"
        "// Runs an effect-polymorphic callback.\n"
        "fn run_poly<E: EffectRow>(f: fn() -> i64 / E) -> i64 / E { f() }\n"
        "\n"
        "fn main() -> i64 {\n"
        "    let tok = LinearToken { fd: 3 };\n"
        "    let s = String::from(\"affine\");\n"
        "    let p = Pt { x: 1, y: 2 };\n"
        "    greet(s.as_str());\n"
        "    let _ = tok.fd;\n"
        "    run_poly(fn() { add(p.x, p.y) })\n"
        "}\n"
    )
    with open(hpath, "w") as f:
        f.write(hsrc)

    resps = run_lsp([
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": None, "capabilities": {}}},
        {"jsonrpc": "2.0", "method": "initialized", "params": {}},
        {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": huri, "languageId": "glorious", "version": 1, "text": hsrc}}},
        # id=2: hover `greet` (line 9, col 4)
        {"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {"textDocument": {"uri": huri}, "position": {"line": 9, "character": 4}}},
        # id=3: hover `add` (line 12, col 4)
        {"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover", "params": {"textDocument": {"uri": huri}, "position": {"line": 12, "character": 4}}},
        # id=4: hover `run_poly` (line 15, col 5)
        {"jsonrpc": "2.0", "id": 4, "method": "textDocument/hover", "params": {"textDocument": {"uri": huri}, "position": {"line": 15, "character": 5}}},
        # id=5: hover `LinearToken` struct decl (line 1, col 10)
        {"jsonrpc": "2.0", "id": 5, "method": "textDocument/hover", "params": {"textDocument": {"uri": huri}, "position": {"line": 1, "character": 10}}},
        # id=6: hover `tok` binding (line 18, col 9)
        {"jsonrpc": "2.0", "id": 6, "method": "textDocument/hover", "params": {"textDocument": {"uri": huri}, "position": {"line": 18, "character": 9}}},
        # id=7: hover `s` (String, Drop -> affine) (line 19, col 8)
        {"jsonrpc": "2.0", "id": 7, "method": "textDocument/hover", "params": {"textDocument": {"uri": huri}, "position": {"line": 19, "character": 8}}},
        # id=8: hover `p` (Pt -> copy) (line 20, col 8)
        {"jsonrpc": "2.0", "id": 8, "method": "textDocument/hover", "params": {"textDocument": {"uri": huri}, "position": {"line": 20, "character": 8}}},
        {"jsonrpc": "2.0", "id": 99, "method": "shutdown"},
        {"jsonrpc": "2.0", "method": "exit"},
    ])

    h_greet = by_id(resps, 2)["result"]["contents"]["value"]
    assert "/ {Console}" in h_greet and "Prints a greeting" in h_greet, f"bad greet hover: {h_greet}"

    h_add = by_id(resps, 3)["result"]["contents"]["value"]
    assert "/ {}" in h_add and "pure" in h_add and "Pure addition" in h_add, f"bad add hover: {h_add}"

    h_poly = by_id(resps, 4)["result"]["contents"]["value"]
    assert "/ E" in h_poly and "effect-polymorphic" in h_poly, f"bad run_poly hover: {h_poly}"

    h_lin_ty = by_id(resps, 5)["result"]["contents"]["value"]
    assert "Use<[1, 1]>" in h_lin_ty and "linear" in h_lin_ty and "linear capability token" in h_lin_ty, f"bad LinearToken hover: {h_lin_ty}"

    h_tok = by_id(resps, 6)["result"]["contents"]["value"]
    assert "LinearToken" in h_tok and "Use<[1, 1]>" in h_tok, f"bad tok hover: {h_tok}"

    h_str = by_id(resps, 7)["result"]["contents"]["value"]
    assert "String" in h_str and "Use<[0, 1]>" in h_str and "Drop" in h_str, f"bad String hover: {h_str}"

    h_pt = by_id(resps, 8)["result"]["contents"]["value"]
    assert "Pt" in h_pt and "Use<[0, *]>" in h_pt and "copy" in h_pt, f"bad Pt hover: {h_pt}"
    print("  PASS: hover cards show effects (/ {Console}, / {}, / E), ownership (Use<[1, 1]>, Use<[0, 1]>, Use<[0, *]>), and doc comments")
finally:
    shutil.rmtree(work3, ignore_errors=True)

# ---------------------------------------------------------------------------
# 4. New syntax support: for(0..n), ..=, .?(@lbl), .await, +=..>>=, <<, >>, ~, comptime, defer, gen/Yield, embed_bytes
# ---------------------------------------------------------------------------
print("[4/5] Testing new syntax support (semantic tokens, hover, inlay hints, completion)...")
work4 = tempfile.mkdtemp(prefix="glorious-lsp-v2-syntax-")
try:
    spath = os.path.join(work4, "modern.glorious")
    suri = "file://" + spath
    ssrc = (
        "fn try_demo(r: Result<i64, i64>) -> Result<i64, i64> {\n"
        "    let v = r.?(@try_demo);\n"
        "    Ok(v + 1)\n"
        "}\n"
        "fn bitwise_and_ranges(n: i64) -> i64 {\n"
        "    let mut acc = comptime { (1 << 3) | (~0 & 7) };\n"
        "    defer { acc += 0 };\n"
        "    for(0..n) { i => acc += i };\n"
        "    for(0..=3) { j => acc ^= (j >> 1) };\n"
        "    acc\n"
        "}\n"
        "fn gen_demo() {\n"
        "    let _g = gen { yield(1i64); yield(2i64) };\n"
        "    ()\n"
        "}\n"
        "fn main() -> i64 {\n"
        "    let _ = try_demo(Ok(1));\n"
        "    let _ = gen_demo();\n"
        "    bitwise_and_ranges(5)\n"
        "}\n"
    )
    with open(spath, "w") as f:
        f.write(ssrc)

    resps = run_lsp([
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": None, "capabilities": {}}},
        {"jsonrpc": "2.0", "method": "initialized", "params": {}},
        {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": suri, "languageId": "glorious", "version": 1, "text": ssrc}}},
        {"jsonrpc": "2.0", "id": 2, "method": "textDocument/semanticTokens/full", "params": {"textDocument": {"uri": suri}}},
        # hover `i` in `for(0..n) { i => acc += i };` (line 7, col 16)
        {"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover", "params": {"textDocument": {"uri": suri}, "position": {"line": 7, "character": 16}}},
        # inlay hints on whole file
        {"jsonrpc": "2.0", "id": 4, "method": "textDocument/inlayHint", "params": {"textDocument": {"uri": suri}, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 20, "character": 0}}}},
        {"jsonrpc": "2.0", "id": 99, "method": "shutdown"},
        {"jsonrpc": "2.0", "method": "exit"},
    ])

    pubs = diags_for(resps, suri)
    assert len(pubs) == 1 and pubs[0]["diagnostics"] == [], f"expected zero errors on modern syntax, got {pubs}"

    tok_data = by_id(resps, 2)["result"]["data"]
    assert len(tok_data) > 0 and len(tok_data) % 5 == 0, "invalid semanticTokens data"
    # Decode semantic tokens by (line, col) -> tokenType
    lines = ssrc.splitlines()
    decoded = {}
    ln, col = 0, 0
    for k in range(0, len(tok_data), 5):
        dl, dc, length, ttype, _ = tok_data[k:k+5]
        ln += dl
        col = (col + dc) if dl == 0 else dc
        decoded[(ln, col)] = (lines[ln][col:col+length], ttype)

    # `comptime` (line 5, col 18) -> KEYWORD (0)
    assert decoded.get((5, 18)) == ("comptime", 0), f"expected comptime KEYWORD, got {decoded.get((5, 18))}"
    # `defer` (line 6, col 4) -> KEYWORD (0)
    assert decoded.get((6, 4)) == ("defer", 0), f"expected defer KEYWORD, got {decoded.get((6, 4))}"
    # `@try_demo` -> `try_demo` (line 1, col 17) -> TYPE_PARAMETER (9)
    assert decoded.get((1, 17)) == ("try_demo", 9), f"expected label TYPE_PARAMETER, got {decoded.get((1, 17))}"
    # `..` in `0..n` (line 7, col 9 & 10) -> OPERATOR (4)
    assert decoded.get((7, 9)) == (".", 4) and decoded.get((7, 10)) == (".", 4), f"expected .. OPERATOR, got {decoded.get((7, 9))}, {decoded.get((7, 10))}"
    # `..=` in `0..=3` (line 8, col 9, 10, 11) -> OPERATOR (4)
    assert decoded.get((8, 11)) == ("=", 4), f"expected ..= OPERATOR, got {decoded.get((8, 11))}"
    # `+=` (line 7, col 25) -> OPERATOR (4)
    assert decoded.get((7, 25)) == ("+=", 4), f"expected += OPERATOR, got {decoded.get((7, 25))}"

    hov_i = by_id(resps, 3)["result"]["contents"]["value"]
    assert "i: i64" in hov_i, f"expected i: i64 hover inside for(0..n), got {hov_i}"

    hints = by_id(resps, 4)["result"]
    hint_labels = [(h["position"]["line"], h["position"]["character"], h["label"]) for h in hints]
    assert any(l == 7 and ": i64" in lbl for (l, _, lbl) in hint_labels), f"expected inlay hint for `i` in for(0..n), got {hint_labels}"

    # Also verify `.await` semantic token (KEYWORD = 0) and `embed_bytes` hover
    apath = os.path.join(work4, "await_embed.glorious")
    auri = "file://" + apath
    asrc = (
        "fn poll_demo<F>(fut: F) -> i64 { fut.await }\n"
        "fn asset_ref() -> &'static [u8] { embed_bytes(\"modern.glorious\") }\n"
    )
    with open(apath, "w") as f:
        f.write(asrc)
    resps_a = run_lsp([
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": None, "capabilities": {}}},
        {"jsonrpc": "2.0", "method": "initialized", "params": {}},
        {"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": auri, "languageId": "glorious", "version": 1, "text": asrc}}},
        {"jsonrpc": "2.0", "id": 2, "method": "textDocument/semanticTokens/full", "params": {"textDocument": {"uri": auri}}},
        {"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover", "params": {"textDocument": {"uri": auri}, "position": {"line": 1, "character": 36}}},
        {"jsonrpc": "2.0", "id": 99, "method": "shutdown"},
        {"jsonrpc": "2.0", "method": "exit"},
    ])
    adata = by_id(resps_a, 2)["result"]["data"]
    alines = asrc.splitlines()
    adec = {}
    aln, acol = 0, 0
    for k in range(0, len(adata), 5):
        dl, dc, length, ttype, _ = adata[k:k+5]
        aln += dl
        acol = (acol + dc) if dl == 0 else dc
        adec[(aln, acol)] = (alines[aln][acol:acol+length], ttype)
    assert adec.get((0, 37)) == ("await", 0), f"expected .await KEYWORD, got {adec.get((0, 37))}"
    hov_eb = by_id(resps_a, 3)["result"]["contents"]["value"]
    assert "embed_bytes" in hov_eb and "&[u8]" in hov_eb or "u8" in hov_eb, f"expected embed_bytes hover, got {hov_eb}"
    print("  PASS: new syntax semantic tokens, hover, and inlay hints all verified")
finally:
    shutil.rmtree(work4, ignore_errors=True)

# ---------------------------------------------------------------------------
# 5. VS Code extension JSON & TextMate grammar validation
# ---------------------------------------------------------------------------
print("[5/5] Validating editors/vscode/ JSON files and TextMate grammar...")
vs_dir = os.path.join(ROOT, "editors", "vscode")
json_files = [
    os.path.join(vs_dir, "package.json"),
    os.path.join(vs_dir, "language-configuration.json"),
    os.path.join(vs_dir, "tsconfig.json"),
    os.path.join(vs_dir, "syntaxes", "glorious.tmLanguage.json"),
]
parsed = {}
for jf in json_files:
    assert os.path.isfile(jf), f"missing {jf}"
    with open(jf, "r", encoding="utf-8") as f:
        parsed[os.path.basename(jf)] = json.load(f)

pkg = parsed["package.json"]
assert "onLanguage:glorious" in pkg["activationEvents"]
cfg_props = pkg["contributes"]["configuration"]["properties"]
for key in ("glorious.lsp.path", "glorious.libraryPath", "glorious.inlayHints.enable"):
    assert key in cfg_props, f"missing setting {key}"
assert any(c["command"] == "glorious.restartServer" for c in pkg["contributes"]["commands"])

tm = parsed["glorious.tmLanguage.json"]
assert tm["scopeName"] == "source.glorious"
# Verify key Glorious syntax patterns exist in grammar
tm_text = json.dumps(tm)
for token in ("comptime", "defer", "handle", "perform", "await", "embed_bytes", "embed_str", "Use", "Yield", "gen"):
    assert token in tm_text, f"TextMate grammar missing `{token}`"

ext_ts = os.path.join(vs_dir, "src", "extension.ts")
assert os.path.isfile(ext_ts), "missing src/extension.ts"
with open(ext_ts, "r", encoding="utf-8") as f:
    ts_src = f.read()
for needle in ("glorious.lsp.path", "glorious.libraryPath", "inlayHints.enable", "glorious.restartServer", "GLORIOUS_LIBRARY", "glorious-lsp.exe"):
    assert needle in ts_src, f"extension.ts missing `{needle}`"

editors_readme = os.path.join(ROOT, "editors", "README.md")
assert os.path.isfile(editors_readme), "missing editors/README.md"
with open(editors_readme, "r", encoding="utf-8") as f:
    rm_src = f.read()
for needle in ("VS Code", "Neovim", "Zed", "vsix"):
    assert needle in rm_src, f"editors/README.md missing `{needle}`"

print("  PASS: all editors/vscode/ JSON files, grammar, extension.ts, and editors/README.md validated")
print("ALL test-lsp-v2 CHECKS PASSED!")
PY
