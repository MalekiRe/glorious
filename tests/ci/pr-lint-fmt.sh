#!/usr/bin/env bash
# Repo-wide & diff-aware lint & format CI gate for Glorious sources.
#
# Usage:
#   tests/ci/pr-lint-fmt.sh --all              # Repo-wide mode: lint + fmt ALL tracked .glorious files
#   tests/ci/pr-lint-fmt.sh --base <git-ref>   # PR / diff mode: lint + fmt changed .glorious files
#   tests/ci/pr-lint-fmt.sh --files <f...>     # Explicit file mode: lint + fmt listed files
#   tests/ci/pr-lint-fmt.sh                    # Push/Master mode: repo-wide lint + fmt + doccheck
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
usage: tests/ci/pr-lint-fmt.sh [--all] [--base <git-ref>] [--files <file>...] [--max-line N] [--allow CODE]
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
        --all)
            mode="all"
            shift
            ;;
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
        tests/ci/errcases/*|*/tests/ci/errcases/*|packages/tools/*/test/*|compiler/rvsdg/tests_redteam/*|*_broken.glorious)
            return 0
            ;;
        *)
            return 1
            ;;
    esac
}

collect_all_files() {
    local rel
    while IFS= read -r rel; do
        [ -n "$rel" ] || continue
        if is_excluded_fixture "$rel"; then
            continue
        fi
        if [ -f "$root/$rel" ]; then
            printf '%s\n' "$root/$rel"
        fi
    done < <(git -C "$root" ls-files '*.glorious')
}

check_file_set() {
    local lint_bin=$1
    local fmt_bin=$2
    shift 2
    local -a files=("$@")
    local failed=0

    echo "=== [1/2] glorious-lint --deny-warnings --max-line $max_line_pr (${#files[@]} file(s)) ==="
    local -a lint_cmd=(timeout 120s "$lint_bin" --deny-warnings --max-line "$max_line_pr")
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
    fmt_out=$(timeout 120s "$fmt_bin" --check "${files[@]}" 2>&1)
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

if [ "$mode" = "all" ]; then
    echo "=== Repo-wide lint & format gate (all tracked .glorious files) ==="
    declare -a all_files=()
    while IFS= read -r abs; do
        [ -n "$abs" ] || continue
        all_files+=("$abs")
    done < <(collect_all_files)

    if [ ${#all_files[@]} -eq 0 ]; then
        echo "pr-lint-fmt: no tracked .glorious files found" >&2
        exit 1
    fi

    lint_bin=$(ensure_lint_bin)
    fmt_bin=$(ensure_fmt_bin)
    if check_file_set "$lint_bin" "$fmt_bin" "${all_files[@]}"; then
        echo "=== Repo-wide lint & format gate: PASS (${#all_files[@]} file(s)) ==="
        exit 0
    else
        exit 1
    fi
fi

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

# Push / Master mode: full repo-wide lint & format + layout doccheck.
echo "=== Push/Master repo-wide lint & format gate ==="
lint_bin=$(ensure_lint_bin)
fmt_bin=$(ensure_fmt_bin)

declare -a repo_files=()
while IFS= read -r abs; do
    [ -n "$abs" ] || continue
    repo_files+=("$abs")
done < <(collect_all_files)

if ! check_file_set "$lint_bin" "$fmt_bin" "${repo_files[@]}"; then
    exit 1
fi

echo "=== [3/3] Formatter layout check (tests/ci/doccheck.sh) ==="
sh "$root/tests/ci/doccheck.sh"
echo "ok   doccheck.sh passed"

echo "=== Push/Master repo-wide lint & format gate: PASS (${#repo_files[@]} file(s)) ==="
