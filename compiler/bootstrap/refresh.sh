#!/bin/sh
# Regenerate deterministic C99 bootstrap seeds (`gloriousc.c.gz` and
# `glorious_rt.c.gz`), commit them to the orphan `bootstrap` branch, and
# update `bootstrap/seed.env` with the new commit and SHA-256 checksums.
#
# Only needed when a language change makes the frozen seed unable to compile HEAD.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
compiler=${GLORIOUSC:-${GLORIOUS2:-$root/build/bootstrap/gloriousc}}
lib_dir=${GLORIOUS_LIBRARY:-$root/library}
branch=${SEED_BRANCH:-bootstrap}

tmp=$(mktemp -d "${TMPDIR:-/tmp}/glorious-refresh-XXXXXX")
trap 'rm -rf "$tmp"' EXIT

"$compiler" c "$root/compiler/gloriousc.glorious" -o "$tmp/gloriousc.c" --library "$lib_dir" --stats
"$compiler" c "$root/compiler/runtime/rt.glorious" --raw-rt -o "$tmp/glorious_rt.c" --library "$lib_dir" --stats

gzip -9 -n -c "$tmp/gloriousc.c" > "$tmp/gloriousc.c.gz"
gzip -9 -n -c "$tmp/glorious_rt.c" > "$tmp/glorious_rt.c.gz"

gc_sha=$(sha256sum "$tmp/gloriousc.c.gz" | awk '{ print $1 }')
rt_sha=$(sha256sum "$tmp/glorious_rt.c.gz" | awk '{ print $1 }')

wt="$tmp/wt"
if git -C "$root" show-ref --verify --quiet "refs/heads/$branch"; then
    git -C "$root" worktree add "$wt" "$branch"
else
    git -C "$root" worktree add --orphan -b "$branch" "$wt"
fi
trap 'git -C "$root" worktree remove -f "$wt" 2>/dev/null || true; rm -rf "$tmp"' EXIT

cp "$tmp/gloriousc.c.gz" "$wt/gloriousc.c.gz"
cp "$tmp/glorious_rt.c.gz" "$wt/glorious_rt.c.gz"
(
    cd "$wt"
    git add gloriousc.c.gz glorious_rt.c.gz
    git -c core.hooksPath=/dev/null commit -m "Bootstrap C99 seed (gloriousc.c.gz + glorious_rt.c.gz)"
)
new_commit=$(git -C "$wt" rev-parse HEAD)

cat > "$root/compiler/bootstrap/seed.env" <<EOF
# Pinned C99 bootstrap seed on the orphan \`$branch\` branch.
# Only refreshed when a language change makes the frozen seed unable to compile HEAD.
SEED_BRANCH=$branch
SEED_COMMIT=$new_commit
GLORIOUSC_SHA256=$gc_sha
GLORIOUS_RT_SHA256=$rt_sha
EOF

ls -lh "$tmp/gloriousc.c.gz" "$tmp/glorious_rt.c.gz"
echo "Updated $branch -> $new_commit and wrote compiler/bootstrap/seed.env"
echo "Push with: git push origin $branch"
