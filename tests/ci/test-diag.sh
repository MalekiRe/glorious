#!/bin/sh
# Production front-end diagnostic verification suite:
#   1. Multi-error parser recovery & cascading-error suppression
#   2. Fuzzy "did you mean ...?" suggestions (locals, fns, types, fields, variants, methods)
#   3. Actionable type, effect, linearity, and borrow hints
#   4. Ariadne-style Unicode box-drawing renderer (`front::render` + `std::diagnostic::render_ariadne`)
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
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
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/g2-diag-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0

assert_contains() {
    name=$1
    haystack=$2
    needle=$3
    if printf '%s\n' "$haystack" | grep -Fq -- "$needle"; then
        pass=$((pass + 1))
    else
        echo "FAIL [$name]: missing expected substring: $needle" >&2
        echo "--- output ---" >&2
        printf '%s\n' "$haystack" >&2
        echo "--------------" >&2
        fail=$((fail + 1))
    fi
}

assert_not_contains() {
    name=$1
    haystack=$2
    needle=$3
    if printf '%s\n' "$haystack" | grep -Fq -- "$needle"; then
        echo "FAIL [$name]: unexpected substring found: $needle" >&2
        echo "--- output ---" >&2
        printf '%s\n' "$haystack" >&2
        echo "--------------" >&2
        fail=$((fail + 1))
    else
        pass=$((pass + 1))
    fi
}

run_check_expect_fail() {
    file=$1
    out=$("$G" check "$file" 2>&1 || true)
    printf '%s\n' "$out"
}

echo "=== [1/4] Multi-error parser recovery ==="
cat > "$tmp/syntax_multi.glorious" <<'EOF'
struct Box {
    value: i64,
    bad_field: ,
    other: i64
}

impl Box {
    not_a_member;
    fn broken_method(b: &Box) -> i64 {
        let a = 1 2;
        let b2 = ;
        a + b2
    }
}

fn main() -> i64 {
    let x = 1 +;
    let y = 2;
    x + y
}
EOF
out=$(run_check_expect_fail "$tmp/syntax_multi.glorious")
assert_contains "recovery: struct field type (span)" "$out" ":3:16]"
assert_contains "recovery: struct field type (msg)" "$out" "expected a type"
assert_contains "recovery: impl bad member (span)" "$out" ":8:5]"
assert_contains "recovery: impl bad member (msg)" "$out" "expected \`fn\` or \`const\`"
assert_contains "recovery: stmt missing semi (span)" "$out" ":10:19]"
assert_contains "recovery: stmt missing semi (msg)" "$out" "expected \`;\`"
assert_contains "recovery: stmt missing expr (span)" "$out" ":11:18]"
assert_contains "recovery: stmt missing expr (msg)" "$out" "expected an expression"
assert_contains "recovery: main missing rhs (span)" "$out" ":17:16]"
assert_contains "recovery: main missing rhs (msg)" "$out" "expected an expression"
echo "ok   multi-error parser recovery (all 5 distinct errors recovered)"

echo "=== [2/4] Fuzzy 'did you mean' suggestions ==="
cat > "$tmp/typo_var.glorious" <<'EOF'
fn main() -> i64 {
    let counter = 42;
    coutner
}
EOF
out=$(run_check_expect_fail "$tmp/typo_var.glorious")
assert_contains "typo local var" "$out" "did you mean \`counter\`?"

cat > "$tmp/typo_fn.glorious" <<'EOF'
fn calculate_total(n: i64) -> i64 { n + 1 }
fn main() -> i64 {
    calculat_total(10)
}
EOF
out=$(run_check_expect_fail "$tmp/typo_fn.glorious")
assert_contains "typo fn" "$out" "did you mean \`calculate_total\`?"

cat > "$tmp/typo_type.glorious" <<'EOF'
struct Point { x: i64, y: i64 }
fn take(p: Poitn) -> i64 { p.x }
fn main() -> i64 { 0 }
EOF
out=$(run_check_expect_fail "$tmp/typo_type.glorious")
assert_contains "typo type" "$out" "did you mean \`Point\`?"

cat > "$tmp/typo_field_access.glorious" <<'EOF'
struct Config { width: i64, height: i64 }
fn main() -> i64 {
    let c = Config { width: 10, height: 20 };
    c.heigth
}
EOF
out=$(run_check_expect_fail "$tmp/typo_field_access.glorious")
assert_contains "typo field access" "$out" "did you mean \`height\`?"

cat > "$tmp/typo_field_lit.glorious" <<'EOF'
struct Config { width: i64, height: i64 }
fn main() -> i64 {
    let c = Config { widht: 10, height: 20 };
    c.height
}
EOF
out=$(run_check_expect_fail "$tmp/typo_field_lit.glorious")
assert_contains "typo field literal" "$out" "did you mean \`width\`?"

cat > "$tmp/typo_variant.glorious" <<'EOF'
enum Color { Red, Green, Blue }
fn main() -> i64 {
    let _c = Color::Greeen;
    0
}
EOF
out=$(run_check_expect_fail "$tmp/typo_variant.glorious")
assert_contains "typo enum variant" "$out" "did you mean \`Green\`?"

cat > "$tmp/typo_method.glorious" <<'EOF'
struct Counter { value: i64 }
impl Counter {
    fn increment(c: &Counter, by: i64) -> i64 { c.value + by }
}
fn main() -> i64 {
    let c = Counter { value: 1 };
    c.incremnt(2)
}
EOF
out=$(run_check_expect_fail "$tmp/typo_method.glorious")
assert_contains "typo method" "$out" "has no method \`incremnt\`"
assert_contains "typo method suggestion" "$out" "did you mean \`increment\`?"
echo "ok   fuzzy did-you-mean suggestions (var, fn, type, field access, field lit, variant, method)"

echo "=== [3/4] Actionable effect, linearity & move hints ==="
cat > "$tmp/effect_missing.glorious" <<'EOF'
effect Log { log(n: i64) -> () }
fn helper(x: i64) -> i64 {
    log(x);
    x + 1
}
fn main() -> i64 {
    handle helper(5) {
        v => v,
        log(_, k) => k(())
    }
}
EOF
out=$(run_check_expect_fail "$tmp/effect_missing.glorious")
assert_contains "effect missing" "$out" "effect \`Log\` is not handled here"
assert_contains "effect help" "$out" "add \`/ {Log}\` to the signature of \`helper\`"

cat > "$tmp/linear_twice.glorious" <<'EOF'
struct Token { id: i64 }
impl Use<[1, 1]> for Token {}
fn consume(t: Token) -> i64 { let Token { id } = t; id }
fn main() -> i64 {
    let tok = Token { id: 7 };
    let a = consume(tok);
    let b = consume(tok);
    a + b
}
EOF
out=$(run_check_expect_fail "$tmp/linear_twice.glorious")
assert_contains "linear double use" "$out" "is used more than once"
assert_contains "linear first move loc" "$out" "first moved/used at"

cat > "$tmp/linear_unused.glorious" <<'EOF'
struct Token { id: i64 }
impl Use<[1, 1]> for Token {}
fn main() -> i64 {
    let tok = Token { id: 7 };
    0
}
EOF
out=$(run_check_expect_fail "$tmp/linear_unused.glorious")
assert_contains "linear unused" "$out" "not used on every path"
assert_contains "linear must use" "$out" "has to be used"
echo "ok   actionable effect & linearity hints"

echo "=== [4/4] Ariadne-style diagnostic renderer (front::render + std::diagnostic) ==="
cat > "$tmp/type_mismatch.glorious" <<'EOF'
fn main() -> i64 {
    let a: i64 = 10;
    let x: i64 = "hello";
    a + x
}
EOF

# Build a small harness that links `compiler/front` directly and renders real
# Ariadne diagnostics across every category, plus tests `std::diagnostic::render_ariadne`.
cat > "$tmp/ariadne_driver.glorious" <<'EOF'
mod front {
    pub mod lex;
    pub mod syntax;
    pub mod names;
    pub mod hir;
    pub mod types;
    pub mod uses;
    pub mod render;
}

use std::vec::{Vec};
use std::host::{FileRead, Console, ProcessArgs, println, args, run_host};
use std::source::{SourceMap, SourceSpan};
use std::diagnostic::{Diagnostic, DiagnosticCode, Severity as StdSev, render_ariadne as std_render_ariadne};
use front::types::{load, check};
use front::uses::{check_uses_with};
use front::render::{
    RichDiag, Severity, rich_diag, add_label, add_note, add_help,
    render_ariadne, render_all_front_errors
};

fn render_case(label: &str, path: &str, lib: &str, color: Bool) / {FileRead, Console} {
    let p = load(path, lib);
    let mut cx = check(&p);
    let ux = check_uses_with(&p, &mut cx);
    let out = render_all_front_errors(label, &p, &cx, &ux, color);
    println(out.as_str())
}

fn main() -> i64 {
    run_host({
        let argv = match(args()) { Ok(v) => v, Err(_) => Vec::new() };
        let lib = argv[1].as_str();
        let dir = argv[2].as_str();
        println("=== CASE: TYPE_MISMATCH ===");
        render_case("example.glorious", str_cat((dir, "/type_mismatch.glorious")).as_str(), lib, false);

        println("=== CASE: EFFECT_MISSING ===");
        render_case("effect_missing.glorious", str_cat((dir, "/effect_missing.glorious")).as_str(), lib, false);

        println("=== CASE: LINEAR_TWICE ===");
        render_case("linear_twice.glorious", str_cat((dir, "/linear_twice.glorious")).as_str(), lib, false);

        println("=== CASE: TYPO_VAR ===");
        render_case("typo_var.glorious", str_cat((dir, "/typo_var.glorious")).as_str(), lib, false);

        println("=== CASE: SYNTAX_MULTI ===");
        render_case("syntax_multi.glorious", str_cat((dir, "/syntax_multi.glorious")).as_str(), lib, false);

        println("=== CASE: COLOR_CHECK ===");
        render_case("example.glorious", str_cat((dir, "/type_mismatch.glorious")).as_str(), lib, true);

        println("=== CASE: MULTILINE_AND_MULTIFILE ===");
        let src_a = String::from("fn alpha() -> i64 {\n    let a = 1;\n    let b = 2;\n    let c = 3;\n    let d = 4;\n    let e = 5;\n    let f = 6;\n    let g = 7;\n    a + g\n}\n");
        let src_b = String::from("pub fn helper(x: i64) -> i64 {\n    x * 2\n}\n");
        let srcs = Vec::from_array([(String::from("a.glorious"), src_a), (String::from("b.glorious"), src_b)]);
        let mut rd = rich_diag(Severity::Error, "E0999", String::from("mismatched multi-span demo"));
        add_label(&mut rd, 0, 24, 52, String::from("multi-line block starts and ends here"), true);
        add_label(&mut rd, 0, 129, 134, String::from("used again far below"), false);
        add_label(&mut rd, 1, 7, 13, String::from("defined in another file here"), false);
        add_note(&mut rd, String::from("spans across distant lines insert a gap marker"));
        add_help(&mut rd, String::from("align the definitions across modules"));
        let multi_out = render_ariadne(&srcs, &Vec::from_array([rd]), false);
        println(multi_out.as_str());

        println("=== CASE: STD_DIAGNOSTIC ===");
        let mut sm = SourceMap::new();
        match(SourceMap::insert(&mut sm, "demo.glorious", "fn main() -> i64 {\n    let x: i64 = \"oops\";\n    x\n}\n")) {
            Ok(sid) =>
                let mut sd = Diagnostic::new(StdSev::Error, DiagnosticCode::from_u32(308u32), "expected `i64`, found `&str`");
                Diagnostic::secondary(&mut sd, SourceSpan { source: sid, start: 30, end: 33 }, "expected due to this type annotation");
                Diagnostic::primary(&mut sd, SourceSpan { source: sid, start: 36, end: 42 }, "expected `i64`, found `&str`");
                Diagnostic::help(&mut sd, "change the type annotation to `&str`");
                let std_out = std_render_ariadne(&sd, &sm, false);
                println(std_out.as_str()),
            Err(_) => ()
        }
    });
    0
}
EOF

# Symlink `compiler/front` beside the driver so `mod front { ... }` resolves cleanly.
ln -s "$root/compiler/front" "$tmp/front"
"$G" native "$tmp/ariadne_driver.glorious" -o "$tmp/ariadne_driver"
ari_out=$("$tmp/ariadne_driver" "$GLORIOUS_LIBRARY" "$tmp")

# Verify structural Ariadne invariants
assert_contains "ariadne: type mismatch code" "$ari_out" "Error[E0201]:"
assert_contains "ariadne: file header" "$ari_out" "╭─[example.glorious:3:"
assert_contains "ariadne: dual label tee" "$ari_out" "┬"
assert_contains "ariadne: primary label" "$ari_out" "╰── expected \`i64\`, found \`&str\`"
assert_contains "ariadne: secondary label" "$ari_out" "╰── expected due to this type annotation"
assert_contains "ariadne: footer help" "$ari_out" "├─ help:"
assert_contains "ariadne: closing corner" "$ari_out" "╰─"
assert_contains "ariadne: effect code" "$ari_out" "Error[E0202]:"
assert_contains "ariadne: linear double code" "$ari_out" "Error[E0301]:"
assert_contains "ariadne: linear first move label" "$ari_out" "was first moved/used here"
assert_contains "ariadne: typo code" "$ari_out" "Error[E0101]:"
assert_contains "ariadne: typo help" "$ari_out" "help: did you mean \`counter\`?"
assert_contains "ariadne: syntax code" "$ari_out" "Error[E0001]:"
assert_contains "ariadne: multiline start" "$ari_out" "╭─▶"
assert_contains "ariadne: multiline end" "$ari_out" "╰─▶"
assert_contains "ariadne: gap marker" "$ari_out" "⋮"
assert_contains "ariadne: multi-file header" "$ari_out" "├─[b.glorious:1:8]"
assert_contains "ariadne: std::diagnostic code" "$ari_out" "Error[E0308]:"
assert_contains "ariadne: std::diagnostic header" "$ari_out" "╭─[demo.glorious:2:18]"

# Verify color toggle: ANSI escape sequence present in COLOR_CHECK, absent in TYPE_MISMATCH
plain_block=$(printf '%s\n' "$ari_out" | sed -n '/=== CASE: TYPE_MISMATCH ===/,/=== CASE: EFFECT_MISSING ===/p')
color_block=$(printf '%s\n' "$ari_out" | sed -n '/=== CASE: COLOR_CHECK ===/,/=== CASE: MULTILINE_AND_MULTIFILE ===/p')
esc=$(printf '\033')
assert_not_contains "ariadne: no ANSI when use_color=false" "$plain_block" "$esc"
assert_contains "ariadne: ANSI present when use_color=true" "$color_block" "$esc"

if [ "${SHOW_ARIADNE:-0}" = "1" ]; then
    printf '%s\n' "$ari_out"
fi

echo "ok   Ariadne-style diagnostic renderer (all structural & color checks)"
echo "=== test-diag.sh summary: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
