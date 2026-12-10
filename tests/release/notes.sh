#!/bin/sh
# Release notes for TAG (default HEAD), in Markdown, on standard output: the
# subjects of the commits since the tag before it (every commit, where there
# is none), grouped by what each names before its colon (`tools: ...`),
# newest first in each group. Cut to fit what a GitHub release can hold.
#
#   sh tests/release/notes.sh [TAG]
set -eu
tag=${1:-HEAD}
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
if prev=$(git describe --tags --abbrev=0 "$tag^" 2> /dev/null); then
    range=$prev..$tag
    since="since $prev"
else
    range=$tag
    since="(the first release)"
fi
count=$(git rev-list --count "$range")
echo "## Changes $since"
echo
echo "$count commits."
git log --no-merges --format='%s' "$range" | awk '
    {
        area = "Other"
        if (match($0, /^[A-Za-z0-9_.\/+ -]+: /)) {
            area = substr($0, 1, RLENGTH - 2)
            line = substr($0, RLENGTH + 1)
        } else line = $0
        if (!(area in seen)) { seen[area] = 1; order[++n] = area }
        items[area] = items[area] "- " line "\n"
        size[area]++
    }
    END {
        # (The areas with the most commits first; `Other` last.)
        for (i = 1; i <= n; i++)
            for (j = i + 1; j <= n; j++)
                if (order[i] == "Other" || (order[j] != "Other" && size[order[j]] > size[order[i]])) {
                    t = order[i]; order[i] = order[j]; order[j] = t
                }
        for (i = 1; i <= n; i++) printf "\n### %s\n\n%s", order[i], items[order[i]]
    }' | awk -v limit=120000 -v range="$range" '
    { total += length($0) + 1 }
    total <= limit { print; next }
    !cut { cut = 1; print ""; print "(And more: `git log " range "`.)" }'
