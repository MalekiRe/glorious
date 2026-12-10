#!/usr/bin/env bash
# Diff-aware PR lint & format CI gate for Glorious sources.
#
# Usage:
#   tests/ci/pr-lint-fmt.sh --base <git-ref>   # PR / diff mode: lint + fmt changed .glorious files
#   tests/ci/pr-lint-fmt.sh --files <f...>     # Explicit file mode: lint + fmt listed files
#   tests/ci/pr-lint-fmt.sh                    # Push/Master mode: lint clean first-party packages + doccheck
#
# Environment overrides:
#   GLORIOUS        Path to glorious2 compiler binary
#   GLORIOUS_LIBRARY Path to standard library directory (default: <repo>/library)
#   GLORIOUS_RT     Path to libglorious_rt.a (default: <repo>/compiler/runtime/libglorious_rt.a)
#   GLORIOUS_LINT   Prebuilt glorious-lint binary (built via tool.sh if unset)
#   GLORIOUS_FMT    Prebuilt glorious-fmt binary (built via tool.sh if unset)
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)

usage() {
    cat <<'EOF'
usage: tests/ci/pr-lint-fmt.sh [--base <git-ref>] [--files <file>...] [--max-line N] [--allow CODE]
EOF
}

find_glorious() {
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        printf '%s\n' "$GLORIOUS_BIN"
    elif [ -n "${GLORIOUS:-}" ] && [ -x "$GLORIOUS" ]; then
        printf '%s\n' "$GLORIOUS"
    elif [ -x "$root/build/bootstrap/glorious2" ]; then
        printf '%s\n' "$root/build/bootstrap/glorious2"
    elif [ -x "$root/build/glorious2" ]; then
        printf '%s\n' "$root/build/glorious2"
    elif command -v glorious2 >/dev/null 2>&1; then
        command -v glorious2
    elif command -v glorious2-base >/dev/null 2>&1; then
        command -v glorious2-base
    else
        printf '%s\n' "$root/build/bootstrap/glorious2"
    fi
}

mode="push"
base_ref=""
max_line_pr="140"
declare -a extra_allows=()
declare -a explicit_files=()

while [ $# -gt 0 ]; do
    case "$1" in
        --base)
            if [ $# -lt 2 ]; then
                echo "pr-lint-fmt: --base requires a git ref" >&2
                exit 2
            fi
            mode="pr"
            base_ref=$2
            shift 2
            ;;
        --base=*)
            mode="pr"
            base_ref=${1#--base=}
            shift
            ;;
        --files)
            mode="files"
            shift
            while [ $# -gt 0 ]; do
                case "$1" in
                    --*) break ;;
                    *)
                        explicit_files+=("$1")
                        shift
                        ;;
                esac
            done
            ;;
        --max-line)
            if [ $# -lt 2 ]; then
                echo "pr-lint-fmt: --max-line requires a positive integer" >&2
                exit 2
            fi
            max_line_pr=$2
            shift 2
            ;;
        --max-line=*)
            max_line_pr=${1#--max-line=}
            shift
            ;;
        --allow)
            if [ $# -lt 2 ]; then
                echo "pr-lint-fmt: --allow requires a lint code" >&2
                exit 2
            fi
            extra_allows+=("--allow" "$2")
            shift 2
            ;;
        --allow=*)
            extra_allows+=("--allow" "${1#--allow=}")
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "pr-lint-fmt: unknown argument: $1" >&2
            usage >&2
            exit 2
            ;;
    esac
done

if [ "$mode" = "files" ] && [ ${#explicit_files[@]} -eq 0 ]; then
    echo "pr-lint-fmt: --files requires at least one file" >&2
    exit 2
fi

GLORIOUS=$(find_glorious)
export GLORIOUS
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-pr-gate.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

ensure_lint_bin() {
    if [ -n "${GLORIOUS_LINT:-}" ] && [ -x "$GLORIOUS_LINT" ]; then
        printf '%s\n' "$GLORIOUS_LINT"
        return 0
    fi
    local bin="$tmp/glorious-lint"
    sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/lint" lint "$bin" >&2
    printf '%s\n' "$bin"
}

ensure_fmt_bin() {
    if [ -n "${GLORIOUS_FMT:-}" ] && [ -x "$GLORIOUS_FMT" ]; then
        printf '%s\n' "$GLORIOUS_FMT"
        return 0
    fi
    local bin="$tmp/glorious-fmt"
    sh "$root/packages/tools/build/tool.sh" "$root/packages/tools/fmt" fmt "$bin" >&2
    printf '%s\n' "$bin"
}

is_excluded_fixture() {
    local rel=$1
    case "$rel" in
        tests/ci/errcases/*|*/tests/ci/errcases/*|*_broken.glorious)
            return 0
            ;;
        *)
            return 1
            ;;
    esac
}

check_file_set() {
    local lint_bin=$1
    local fmt_bin=$2
    shift 2
    local -a files=("$@")
    local failed=0

    echo "=== [1/2] glorious-lint --deny-warnings --max-line $max_line_pr (${#files[@]} file(s)) ==="
    local -a lint_cmd=(timeout 30s "$lint_bin" --deny-warnings --max-line "$max_line_pr")
    if [ ${#extra_allows[@]} -gt 0 ]; then
        lint_cmd+=("${extra_allows[@]}")
    fi
    lint_cmd+=("${files[@]}")
    if "${lint_cmd[@]}"; then
        echo "ok   glorious-lint passed (${#files[@]} file(s))"
    else
        echo "FAIL glorious-lint reported warnings" >&2
        failed=1
    fi

    echo "=== [2/2] glorious-fmt --check (${#files[@]} file(s)) ==="
    local fmt_out=""
    local fmt_rc=0
    set +e
    fmt_out=$(timeout 30s "$fmt_bin" --check "${files[@]}" 2>&1)
    fmt_rc=$?
    set -e
    if [ "$fmt_rc" -eq 0 ]; then
        echo "ok   glorious-fmt --check passed (${#files[@]} file(s))"
    else
        echo "FAIL glorious-fmt --check found unformatted file(s):" >&2
        printf '%s\n' "$fmt_out" >&2
        echo "Hint: run glorious-fmt on the files listed above." >&2
        failed=1
    fi

    return "$failed"
}

if [ "$mode" = "pr" ]; then
    echo "=== PR diff gate against base: $base_ref ==="
    declare -a changed_files=()
    while IFS= read -r rel; do
        [ -n "$rel" ] || continue
        if is_excluded_fixture "$rel"; then
            continue
        fi
        if [ -f "$root/$rel" ]; then
            changed_files+=("$root/$rel")
        fi
    done < <(git -C "$root" diff --name-only --diff-filter=ACMR "$base_ref"...HEAD -- '*.glorious')

    if [ ${#changed_files[@]} -eq 0 ]; then
        echo "ok   no changed .glorious files to check against $base_ref"
        exit 0
    fi

    lint_bin=$(ensure_lint_bin)
    fmt_bin=$(ensure_fmt_bin)
    if check_file_set "$lint_bin" "$fmt_bin" "${changed_files[@]}"; then
        exit 0
    else
        exit 1
    fi
fi

if [ "$mode" = "files" ]; then
    declare -a target_files=()
    for f in "${explicit_files[@]}"; do
        if [ ! -f "$f" ]; then
            echo "pr-lint-fmt: file not found: $f" >&2
            exit 2
        fi
        target_files+=("$f")
    done

    lint_bin=$(ensure_lint_bin)
    fmt_bin=$(ensure_fmt_bin)
    if check_file_set "$lint_bin" "$fmt_bin" "${target_files[@]}"; then
        exit 0
    else
        exit 1
    fi
fi

# Push / Master mode: gate clean first-party packages + layout doccheck.
echo "=== Push/Master lint & format gate ==="
lint_bin=$(ensure_lint_bin)
fmt_bin=$(ensure_fmt_bin)

echo "=== [1/4] Strict lint & fmt check on packages/tools/lint ==="
timeout 30s "$lint_bin" --deny-warnings --max-line 120 "$root/packages/tools/lint"
timeout 30s "$fmt_bin" --check "$root/packages/tools/lint/lint.glorious"
echo "ok   packages/tools/lint passed all 14 rules + glorious-fmt --check"

echo "=== [2/4] Clean packages & micro-examples gate ==="
timeout 30s "$lint_bin" --deny-warnings --max-line 200 --allow GLINT014 "$root/packages/tools/android"
timeout 30s "$lint_bin" --deny-warnings --max-line 240 --allow GLINT014 "$root/docs/site/micro"
echo "ok   packages/tools/android & docs/site/micro passed"

echo "=== [3/4] First-party packages regression gate (serde, cli, regex, apps) ==="
# Enforce zero warnings on GLINT001, GLINT004, GLINT005, GLINT007 (<=220), GLINT008, GLINT009,
# GLINT012, and GLINT013 across packages/serde, packages/cli, packages/regex, and packages/apps.
# Legacy backlog rules (GLINT002/003/006/010/011/014) are allowed here until those packages are
# cleaned up; PR mode enforces ALL 14 rules on every newly touched file.
timeout 30s "$lint_bin" --deny-warnings --max-line 220 \
    --allow GLINT002,GLINT003,GLINT006,GLINT010,GLINT011,GLINT014 \
    "$root/packages/serde" \
    "$root/packages/cli" \
    "$root/packages/regex" \
    "$root/packages/apps"
echo "ok   first-party packages regression gate passed"

echo "=== [4/4] Formatter layout check (tests/ci/doccheck.sh) ==="
sh "$root/tests/ci/doccheck.sh"
echo "ok   doccheck.sh passed"

echo "=== Push/Master lint & format gate: PASS ==="
