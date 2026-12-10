#!/usr/bin/env bash
# The conformance suite: every case of every chapter, run by a compiler
# command, and what passed, failed, and failed as a known failure, by chapter.
# The case format and the known failures are in README.md beside this script.
#
#   conformance/run.sh [-c COMMAND] [-P JOBS] [-t SECONDS] [-v] [FILE.cases | CASE-NAME]...
#
#   -c COMMAND  what runs a program: `COMMAND main.glorious`, in the case's own
#               directory (default: stage 1's native build of it, run,
#               `ci/run-native.sh`; `-c "glorious run"`: on the VM)
#   -P JOBS     cases run at once (default 4)
#   -t SECONDS  time allowed to one case (default 120)
#   -v          every failure's expected and actual output
#   FILE.cases  only those chapters; CASE-NAME only those cases
#
# Exit status: 0 when every case passed or failed as a listed known failure.
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
native="sh $root/ci/run-native.sh"
command=$native
jobs=4
limit=120
verbose=
while getopts c:P:t:v opt; do
    case $opt in
        c) command=$OPTARG ;;
        P) jobs=$OPTARG ;;
        t) limit=$OPTARG ;;
        v) verbose=1 ;;
        *) sed -n '2,16s/^# \{0,1\}//p' "$0"; exit 2 ;;
    esac
done
shift $((OPTIND - 1))

files=()
names=()
for arg in "$@"; do
    case $arg in
        # (A chapter's file as given, or by its name beside this script.)
        *.cases) [ -f "$arg" ] || arg=$here/$arg
                 files+=("$(cd "$(dirname "$arg")" && pwd)/$(basename "$arg")") ;;
        *) names+=("$arg") ;;
    esac
done
[ ${#files[@]} -gt 0 ] || files=("$here"/*.cases)

work=$(mktemp -d "${TMPDIR:-/tmp}/conformance.XXXXXX")
trap 'rm -rf "$work"' EXIT
repo_root=$(cd "$root/.." && pwd)
if [ -z "${GLORIOUS:-}" ]; then
    if [ -n "${GLORIOUS_BIN:-}" ] && [ -x "$GLORIOUS_BIN" ]; then
        GLORIOUS="$GLORIOUS_BIN"
    elif [ -x "$repo_root/build/bootstrap/glorious2" ]; then
        GLORIOUS="$repo_root/build/bootstrap/glorious2"
    elif [ -x "$repo_root/build/glorious2" ]; then
        GLORIOUS="$repo_root/build/glorious2"
    elif command -v glorious2 >/dev/null 2>&1; then
        GLORIOUS=$(command -v glorious2)
    elif command -v glorious2-base >/dev/null 2>&1; then
        GLORIOUS=$(command -v glorious2-base)
    else
        GLORIOUS="$repo_root/build/bootstrap/glorious2"
    fi
    export GLORIOUS
fi
export GLORIOUS_LIBRARY="${GLORIOUS_LIBRARY:-$repo_root/library}"
export GLORIOUS_RT="${GLORIOUS_RT:-$repo_root/compiler/runtime/libglorious_rt.a}"

# Each case to a directory of its own, `CHAPTER/NAME/`: `main.glorious` (and
# any `#### file` beside it), `expect`, and `meta` (outcome, position,
# section).
for f in "${files[@]}"; do
    chapter=$(basename "$f" .cases)
    awk -v dir="$work/$chapter" -v src="$f" '
        function finish() {
            if (name == "") return
            if (outcome == "") { printf "%s: case `%s` has no `#### expect`, `#### refuse` or `#### fault`\n", src, name > "/dev/stderr"; bad = 1 }
            printf "%s|%s|%s|%s\n", outcome, position, section, seconds > (dir "/" name "/meta")
            close(dir "/" name "/meta"); close(out); close(dir "/" name "/expect")
        }
        /^#### case / {
            finish()
            name = $3; section = $4; seconds = $5; outcome = ""; position = ""
            if (name !~ /^[a-z0-9][a-z0-9.-]*$/ || section !~ /^§[0-9]/ || seconds !~ /^[0-9]*$/ || NF > 5) {
                printf "%s:%d: a case is `#### case NAME §SECTION [SECONDS]`\n", src, NR > "/dev/stderr"; bad = 1
            }
            if (name in seen) { printf "%s:%d: case `%s` twice\n", src, NR, name > "/dev/stderr"; bad = 1 }
            seen[name] = 1
            system("mkdir -p \"" dir "/" name "\"")
            out = dir "/" name "/main.glorious"; printf "" > out; printf "" > (dir "/" name "/expect")
            next
        }
        name == "" { next }
        /^#### file / {
            close(out); out = dir "/" name "/" $3
            system("mkdir -p \"$(dirname \"" out "\")\""); printf "" > out; next
        }
        /^#### (expect|fault)$/ { close(out); outcome = $2; out = dir "/" name "/expect"; next }
        /^#### refuse( [0-9]+)?$/ { close(out); outcome = "refuse"; position = $3; out = "/dev/null"; next }
        /^####( |$)/ { next }
        { print > out }
        END { finish(); exit bad }
    ' "$f" || exit 2
done
# Same name in two chapters.
dups=$(cd "$work" && ls -d */*/ | cut -d/ -f2 | sort | uniq -d)
[ -z "$dups" ] || { echo "cases named twice: $dups" >&2; exit 2; }

# Known failures: the table under `## Known failures` in README.md, a row a
# case: `| `name` | §section | Δn ... |`.
awk '/^## /{ known = ($0 ~ /^## Known failures/) } known && /^\| `[a-z0-9.-]+`/ { gsub(/`/, "", $2); print $2 }' FS=' *\\| *' "$here/README.md" | sort -u > "$work/known"

one() {
    dir=$1
    IFS='|' read -r outcome position section seconds < "$dir/meta"
    # Each case has a cache and temporary directory of its own, emptied after
    # it: nothing one case leaves behind can change another's outcome.
    mkdir -p "$dir/.cache" "$dir/.tmp"
    # shellcheck disable=SC2086
    (cd "$dir" && XDG_CACHE_HOME="$dir/.cache" TMPDIR="$dir/.tmp" timeout "${seconds:-$limit}" $command main.glorious < /dev/null > stdout 2> stderr)
    status=$?
    rm -rf "$dir/.cache" "$dir/.tmp"
    verdict=pass
    why=
    case $outcome in
        expect)
            if [ $status -ne 0 ]; then verdict=fail; why="exit status $status"
            elif ! cmp -s "$dir/stdout" "$dir/expect"; then verdict=fail; why="output differs"; fi ;;
        fault)
            if [ $status -eq 0 ]; then verdict=fail; why="ran to the end (exit status 0)"
            elif [ $status -eq 124 ]; then verdict=fail; why="timed out"
            elif [ "$(head -c "$(wc -c < "$dir/expect")" "$dir/stdout")" != "$(cat "$dir/expect")" ]; then verdict=fail; why="output before the fault differs"
            elif [ ! -s "$dir/expect" ] && [ ! -s "$dir/stdout" ] && ! grep -qv '^$' "$dir/stderr"; then verdict=fail; why="nothing said"; fi ;;
        refuse)
            first=$(cat "$dir/stderr" "$dir/stdout" | grep -oE '[0-9]+:([0-9]+| |$)' | head -1)
            if [ $status -eq 0 ]; then verdict=fail; why="accepted (exit status 0)"
            elif [ $status -eq 124 ]; then verdict=fail; why="timed out"
            elif [ -s "$dir/stdout" ]; then verdict=fail; why="refused only after running (output on stdout)"
            elif [ -n "$position" ] && [ "${first%%:*}" != "$position" ]; then verdict=fail; why="refused at ${first:-no position}, expected line $position"; fi ;;
    esac
    name=$(basename "$dir")
    printf '%s\t%s\t%s\t%s\t%s\n' "$verdict" "$(basename "$(dirname "$dir")")" "$name" "$section" "$why" > "$dir/result"
}
export -f one
export command limit

if [ ${#names[@]} -gt 0 ]; then
    for n in "${names[@]}"; do ls -d "$work"/*/"$n" 2>/dev/null || echo "no case named $n" >&2; done
else
    ls -d "$work"/*/*/
fi | sed 's:/$::' | xargs -P "$jobs" -I{} bash -c 'one "$1" 2> /dev/null' _ {}

# The report.
cat "$work"/*/*/result 2>/dev/null | sort -k2,2 -k3,3 > "$work/results"
awk -F'\t' -v known="$work/known" '
    BEGIN { while ((getline k < known) > 0) listed[k] = 1 }
    {
        ch = $2; cases[ch]++; order[ch] = 1
        if ($1 == "pass" && ($3 in listed)) { passed[ch]++; fixed = fixed sprintf("  %-14s %-34s %s (listed as a known failure)\n", $2, $3, $4) }
        else if ($1 == "pass") passed[ch]++
        else if ($3 in listed) { knownf[ch]++; kl = kl sprintf("  %-14s %-34s %-7s %s\n", $2, $3, $4, $5) }
        else { failed[ch]++; fl = fl sprintf("  %-14s %-34s %-7s %s\n", $2, $3, $4, $5) }
    }
    END {
        printf "%-22s %6s %7s %7s %7s\n", "chapter", "cases", "passed", "failed", "known"
        n = asorti(order, sorted)
        for (i = 1; i <= n; i++) {
            ch = sorted[i]
            printf "%-22s %6d %7d %7d %7d\n", ch, cases[ch], passed[ch], failed[ch], knownf[ch]
            tc += cases[ch]; tp += passed[ch]; tf += failed[ch]; tk += knownf[ch]
        }
        printf "%-22s %6d %7d %7d %7d\n", "total", tc, tp, tf, tk
        if (kl != "") printf "\nknown failures:\n%s", kl
        if (fixed != "") printf "\nknown failures that passed:\n%s", fixed
        if (fl != "") printf "\nfailed:\n%s", fl
        exit (tf > 0)
    }
' "$work/results"
status=$?

if [ -n "$verbose" ]; then
    awk -F'\t' '$1 == "fail" { print $2 "/" $3 }' "$work/results" | while read -r c; do
        echo
        echo "=== $c"
        echo "--- expected ($(cut -d'|' -f1,2 "$work/$c/meta" | tr '|' ' '))"
        cat "$work/$c/expect"
        echo "--- stdout"
        cat "$work/$c/stdout"
        echo "--- stderr"
        head -20 "$work/$c/stderr"
    done
fi
exit $status
