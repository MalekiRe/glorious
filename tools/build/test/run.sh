#!/bin/sh
# glorious-build compiled natively and tried on the example packages here,
# each in a copy of its own (nothing is written in this directory):
#   alone    a program with no dependencies: built, run, checked, cleaned;
#            its lock file the same across two builds, and when a source
#            changes (it is built again)
#   diamond  a program needing two packages that share a third; version
#            requirements as Cargo reads them
#   cycle    two packages needing each other: refused, the cycle named
#   broken   a dependency that does not compile: the message names its file
#   tree     packages by path as tools/ has them: a library whose entry is
#            at its top, shared by a program with a second program
#            (`[[bin]]`) and by another program; a library with a program
#   registry packages published to a registry directory and chosen from
#            it, as the lock file says, until `update`; what was fetched
#            held to its hash
#   git      a package from a git repository, at a tag and on a branch,
#            locked to its commit until `update`; built with the repository
#            gone once it is checked out
# and `new`, a manifest with a mistake, and compile errors in a program's
# own files. The compiler is `$GLORIOUS`, else the one this repository
# builds; `GLORIOUS_BUILD`: a glorious-build already built, to use instead
# of building one. `GLORIOUS_HOME` and `GLORIOUS_REGISTRY` are the test's own.
set -u
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
GLORIOUS=${GLORIOUS:-$repo/build/bootstrap/glorious2}
GLORIOUS_LIBRARY=${GLORIOUS_LIBRARY:-$repo/library}
GLORIOUS_RT=${GLORIOUS_RT:-$repo/runtime/libglorious_rt.a}
export GLORIOUS GLORIOUS_LIBRARY GLORIOUS_RT
work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-build-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
B=${GLORIOUS_BUILD:-$work/glorious-build}
if [ -z "${GLORIOUS_BUILD:-}" ] && ! "$GLORIOUS" native "$here/../build.glorious" "$B" >"$work/native.log" 2>&1; then
    echo "FAIL: glorious-build does not compile"; cat "$work/native.log"; exit 1
fi
cp -r "$here/alone" "$here/diamond" "$here/cycle" "$here/broken" "$here/tree" "$here/registry" "$here/git" "$work/"
GLORIOUS_HOME="$work/home"; GLORIOUS_REGISTRY="$work/home/registry"
export GLORIOUS_HOME GLORIOUS_REGISTRY

passed=0
failed=0
ok() { passed=$((passed + 1)); }
bad() { failed=$((failed + 1)); echo "FAIL: $1"; }
# `same NAME EXPECTED ACTUAL`
same() { if [ "$2" = "$3" ]; then ok; else bad "$1"; printf '  expected: %s\n  got:      %s\n' "$2" "$3"; fi; }
# `has NAME FILE TEXT`: the file has the text in it.
has() { if grep -qF -- "$3" "$2"; then ok; else bad "$1: no \`$3\` in"; sed 's/^/  | /' "$2"; fi; }
# `lacks NAME FILE TEXT`
lacks() { if grep -qF -- "$3" "$2"; then bad "$1: \`$3\` in"; sed 's/^/  | /' "$2"; else ok; fi; }
# `gb DIR ARGS...`: glorious-build run in DIR; its output in $out/$err, its code in $rc.
out="$work/out"; err="$work/err"
gb() { d=$1; shift; (cd "$d" && "$B" "$@") >"$out" 2>"$err"; rc=$?; }
stamp() { stat -c %y "$1" 2>/dev/null; }

# ---- alone ----
A="$work/alone"
gb "$A" build
same "alone: build" 0 "$rc"
[ -x "$A/target/bin/alone" ] && ok || bad "alone: no target/bin/alone"
[ -e "$A/target/bin/alone.ll" ] && bad "alone: the LLVM IR left beside it" || ok
has "alone: build says it compiles" "$err" "Compiling alone v0.1.0 (.)"
[ -f "$A/Glorious.lock" ] && ok || bad "alone: no Glorious.lock"
has "alone: lock names the package" "$A/Glorious.lock" 'name = "alone"'
cp "$A/Glorious.lock" "$work/lock1"
t1=$(stamp "$A/Glorious.lock")
gb "$A" build
same "alone: second build" 0 "$rc"
has "alone: second build is fresh" "$err" "Fresh alone v0.1.0"
lacks "alone: second build compiles nothing" "$err" "Compiling"
cmp -s "$work/lock1" "$A/Glorious.lock" && ok || bad "alone: lock changed with nothing changed"
same "alone: lock not written again" "$t1" "$(stamp "$A/Glorious.lock")"
gb "$A" run Ann Bob
same "alone: run with arguments" "$(printf 'Hello, Ann!\nHello, Bob!')" "$(cat "$out")"
same "alone: run code" 0 "$rc"
has "alone: run says what it runs" "$err" "Running target/bin/alone Ann Bob"
gb "$A" run
same "alone: run without arguments" "Hello, world!" "$(cat "$out")"
gb "$A" run -- fail --lib
same "alone: run gives the program's exit code" 3 "$rc"
same "alone: arguments after --" "Hello, --lib!" "$(cat "$out")"
gb "$A/src/greet" run Sub
same "alone: run from a directory inside the package" "Hello, Sub!" "$(cat "$out")"
gb "$A" check
same "alone: check" 0 "$rc"
has "alone: check says it checks" "$err" "Checking alone v0.1.0 (.)"
# (A source changed: built again; the lock, which holds no hash of what is
# here by path, the same.)
printf '// One more line.\n' >>"$A/src/greet/greet.glorious"
gb "$A" build
same "alone: build after a change" 0 "$rc"
has "alone: compiled again" "$err" "Compiling alone v0.1.0"
cmp -s "$work/lock1" "$A/Glorious.lock" && ok || bad "alone: lock changed when a source changed"
lacks "alone: a package by path has no checksum" "$A/Glorious.lock" "checksum"
gb "$A" clean
same "alone: clean" 0 "$rc"
[ -e "$A/target" ] && bad "alone: target still there after clean" || ok
gb "$A" frobnicate
same "alone: an unknown command" 1 "$rc"
has "alone: an unknown command is named" "$err" "no command \`frobnicate\`"

# ---- diamond: app needs left and right, which both need base ----
D="$work/diamond"
gb "$D/app" run
same "diamond: run" "$(printf 'left: base seen from the left\nright: 10\nbase: 42')" "$(cat "$out")"
same "diamond: run code" 0 "$rc"
for p in base left right app; do has "diamond: compiles $p" "$err" "Compiling $p"; done
same "diamond: four packages locked" 4 "$(grep -c '^\[\[package\]\]' "$D/app/Glorious.lock")"
same "diamond: base compiled once" 1 "$(grep -c 'Compiling base' "$err")"
has "diamond: base's source" "$D/app/Glorious.lock" 'source = "path+../base"'
has "diamond: app's dependencies" "$D/app/Glorious.lock" 'dependencies = ["base", "left", "right"]'
same "diamond: one copy of base laid out" 1 "$(find "$D/app/target/src" -name base.glorious | wc -l)"
cp "$D/app/Glorious.lock" "$work/dlock1"
gb "$D/app" run
cmp -s "$work/dlock1" "$D/app/Glorious.lock" && ok || bad "diamond: lock changed with nothing changed"
printf '// Changed.\n' >>"$D/base/src/count/count.glorious"
gb "$D/app" build
has "diamond: a change in base is seen" "$err" "Compiling base v0.1.0"
lacks "diamond: and not said to be fresh" "$err" "Fresh"
cmp -s "$work/dlock1" "$D/app/Glorious.lock" && ok || bad "diamond: lock changed when base's source changed"
gb "$D/right" check
same "diamond: a library checked alone" 0 "$rc"
gb "$D/right" build
same "diamond: a library has no program to build" 1 "$rc"
has "diamond: a library is said to be one" "$err" "is a library"
sed -i 's/version = "0.2"/version = "0.3"/' "$D/app/Glorious.toml"
gb "$D/app" build
same "diamond: a version not allowed" 1 "$rc"
has "diamond: the version is named" "$err" "needs \`right\` version \`0.3\`, but ../right is version 0.2.3"
# (Requirements as Cargo reads them, right being 0.2.3; `update` finds the
# packages and writes the lock, compiling nothing.)
for req in "^0.2" "0.2.1" "~0.2.3" "=0.2.3" "=0.2" ">=0.2, <0.3" ">0.2.2" "<=0.2.3" "*" "0"; do
    sed -i "s/^right = .*/right = { path = \"..\/right\", version = \"$req\" }/" "$D/app/Glorious.toml"
    gb "$D/app" update
    same "diamond: \`$req\` allows 0.2.3" 0 "$rc"
done
for req in "0.2.4" "~0.2.4" "=0.2.2" "<0.2.3" ">0.2.3" "0.1" "1" ">=0.2, <0.2.3" "=0.2.3-beta"; do
    sed -i "s/^right = .*/right = { path = \"..\/right\", version = \"$req\" }/" "$D/app/Glorious.toml"
    gb "$D/app" update
    same "diamond: \`$req\` does not allow 0.2.3" 1 "$rc"
done
sed -i 's/^right = .*/right = { path = "..\/right", version = "0.2.x" }/' "$D/app/Glorious.toml"
gb "$D/app" update
has "diamond: a requirement that is not one" "$err" "the version requirement \`0.2.x\` is not one"

# ---- cycle ----
gb "$work/cycle/a" build
same "cycle: refused" 1 "$rc"
has "cycle: named" "$err" "error: the dependencies have a cycle: a -> b -> a"
[ -e "$work/cycle/a/Glorious.lock" ] && bad "cycle: a lock file was written" || ok
gb "$work/cycle/b" check
has "cycle: named from the other side" "$err" "b -> a -> b"

# ---- broken: the dependency util does not compile ----
gb "$work/broken/app" build
same "broken: build fails" 1 "$rc"
has "broken: error in util's file" "$err" "../util/src/text/text.glorious:3:5: in \`util::text::shout\`: unknown name \`loudness\`"
has "broken: says what could not compile" "$err" "error: could not compile \`app\`"
lacks "broken: no laid out path" "$err" "target/src"
[ -e "$work/broken/app/target/bin/app" ] && bad "broken: a program was made" || ok
gb "$work/broken/util" check
has "broken: util checked alone" "$err" "src/text/text.glorious:3:5: in \`util::text::shout\`"
gb "$work/broken/app" run
same "broken: run fails" 1 "$rc"
same "broken: run runs nothing" "" "$(cat "$out")"

# (Errors in a program's own files: its entry, and a module that does not parse.)
cp -r "$here/alone" "$work/own"
sed -i 's/greet::hello("world")/greet::hello(42)/' "$work/own/src/main.glorious"
gb "$work/own" check
same "own: check fails" 1 "$rc"
has "own: error in the entry" "$err" "src/main.glorious:11:"
cp "$here/alone/src/main.glorious" "$work/own/src/main.glorious"
printf 'fn oops( -> {\n' >>"$work/own/src/greet/greet.glorious"
gb "$work/own" check
has "own: a module that does not parse" "$err" "src/greet/greet.glorious:2:"
rm -r "$work/own/src/greet"
gb "$work/own" build
same "own: a module with no file" 1 "$rc"
has "own: the module with no file is named" "$err" "src/main.glorious:5: the module \`greet\` has no file src/greet/greet.glorious"

# ---- tree: packages by path as tools/ has them ----
T="$work/tree"
gb "$T/fmt" build
same "tree: build" 0 "$rc"
[ -x "$T/fmt/target/bin/fmt" ] && [ -x "$T/fmt/target/bin/fmtcheck" ] && ok || bad "tree: not both programs built"
same "tree: the packages compiled once" 1 "$(grep -c 'Compiling front' "$err")"
has "tree: both programs said" "$err" "Finished target/bin/fmt, target/bin/fmtcheck"
has "tree: front's source" "$T/fmt/Glorious.lock" 'source = "path+../front"'
has "tree: format's source" "$T/fmt/Glorious.lock" 'source = "path+format"'
gb "$T/fmt" run
same "tree: run, the entry's program" "[a b c] 6" "$(cat "$out")"
gb "$T/fmt" run --bin fmtcheck
same "tree: run --bin" "check 2" "$(cat "$out")"
has "tree: run --bin is fresh" "$err" "Fresh fmt v0.1.0"
gb "$T/fmt" run --bin nope
same "tree: run --bin, no such program" 1 "$rc"
has "tree: the programs named" "$err" "\`fmt\` has no program \`nope\`: it has fmt, fmtcheck"
printf '// More.\n' >>"$T/front/lex/lex.glorious"
cp "$T/fmt/Glorious.lock" "$work/tlock"
gb "$T/fmt" build --bin fmtcheck
has "tree: a change in front is seen" "$err" "Compiling front v0.1.0 (../front)"
has "tree: --bin builds that one" "$err" "Finished target/bin/fmtcheck"
lacks "tree: --bin builds no other" "$err" "target/bin/fmt,"
cmp -s "$work/tlock" "$T/fmt/Glorious.lock" && ok || bad "tree: lock changed when front's source changed"
gb "$T/lsp" run
same "tree: another program needing format" "lsp [x] 2" "$(cat "$out")"
has "tree: format from fmt's directory" "$T/lsp/Glorious.lock" 'source = "path+../fmt/format"'
gb "$work" --manifest-path tree/lsp --target-dir elsewhere build
same "tree: --target-dir" 0 "$rc"
[ -x "$work/elsewhere/bin/lsp" ] && ok || bad "tree: nothing in --target-dir"
gb "$T/fmt/format" check
same "tree: a library checked alone" 0 "$rc"
has "tree: checking its dependency" "$err" "Checking front v0.1.0 (../../front)"
gb "$T/front" check
same "tree: a library with a program checked" 0 "$rc"
gb "$T/front" run "a b" "c"
same "tree: a library's program, the only one, run" "$(printf '2\n1')" "$(cat "$out")"
sed -i 's/version = "0.1" }/version = "0.2" }/' "$T/fmt/format/Glorious.toml"
gb "$T/lsp" build
has "tree: a version of a package by path not allowed" "$err" "\`format\` needs \`front\` version \`0.2\`, but ../front is version 0.1.0"

# ---- registry ----
R="$work/registry"
gb "$R/greeting" publish
same "registry: publish" 0 "$rc"
has "registry: publish says where" "$err" "Published greeting v0.1.0 to $GLORIOUS_REGISTRY/greeting/0.1.0"
[ -f "$GLORIOUS_REGISTRY/greeting/0.1.0/src/lib.glorious" ] && ok || bad "registry: its source not published"
gb "$R/greeting" publish
same "registry: a version published again" 1 "$rc"
has "registry: already there" "$err" "version 0.1.0 of \`greeting\` is already in the registry"
for v in 0.1.1 0.2.0; do
    sed -i "s/^version = .*/version = \"$v\"/" "$R/greeting/Glorious.toml"
    printf 'pub fn greeting() -> String { String::from("hello from %s") }\n' "$v" >"$R/greeting/src/lib.glorious"
    gb "$R/greeting" publish
done
gb "$R/hello" run
same "registry: the newest version allowed" "hello from 0.1.1" "$(cat "$out")"
has "registry: the version locked" "$R/hello/Glorious.lock" 'version = "0.1.1"'
has "registry: locked from the registry" "$R/hello/Glorious.lock" 'source = "registry"' 
has "registry: with its hash" "$R/hello/Glorious.lock" "checksum = "
sed -i 's/^version = .*/version = "0.1.2"/' "$R/greeting/Glorious.toml"
printf 'pub fn greeting() -> String { String::from("hello from 0.1.2") }\n' >"$R/greeting/src/lib.glorious"
gb "$R/greeting" publish
cp "$R/hello/Glorious.lock" "$work/rlock"
gb "$R/hello" run
same "registry: the version locked, not a newer one" "hello from 0.1.1" "$(cat "$out")"
cmp -s "$work/rlock" "$R/hello/Glorious.lock" && ok || bad "registry: lock changed with nothing asked"
gb "$R/hello" update greeting
same "registry: update" 0 "$rc"
has "registry: update says what changed" "$err" "Updating greeting v0.1.1 -> v0.1.2"
gb "$R/hello" run
same "registry: the version updated to" "hello from 0.1.2" "$(cat "$out")"
gb "$R/hello" update nothing
has "registry: update of no such package" "$err" "no package \`nothing\` in the build"
printf '// Changed where it was published.\n' >>"$GLORIOUS_REGISTRY/greeting/0.1.2/src/lib.glorious"
gb "$R/hello" build
same "registry: sources not those locked" 1 "$rc"
has "registry: why" "$err" "the sources of \`greeting\` v0.1.2 in"
has "registry: why, more" "$err" "are not those Glorious.lock has (from registry)"
sed -i 's/^greeting = .*/greeting = "0.3"/' "$R/hello/Glorious.toml"
gb "$R/hello" build
has "registry: no version allowed" "$err" "no version of \`greeting\` in the registry is allowed by \`0.3\`: it has 0.1.0, 0.1.1, 0.1.2, 0.2.0"
sed -i 's/^greeting = .*/greeting = { version = "=0.1.0" }/' "$R/hello/Glorious.toml"
gb "$R/hello" run
same "registry: an exact version" "hello from 0.1.0" "$(cat "$out")"
has "registry: the change of version said" "$err" "Updating greeting v0.1.2 -> v0.1.0"
gb "$D/left" publish
same "registry: a package needing one by path" 1 "$rc"
has "registry: is not published" "$err" "\`left\` needs \`base\` from ../base: a package in the registry needs only packages in the registry"

# ---- git ----
G="$work/git"
REPO="$work/repo"
mkdir -p "$REPO"
cp -r "$G/shapes/." "$REPO/"
g() { git -C "$REPO" -c user.name=test -c user.email=test@example.com "$@" >/dev/null 2>&1; }
sides() { sed -i "s/{ [0-9]* }/{ $1 }/" "$REPO/src/lib.glorious"; g commit -qam "$1 sides"; }
g init -q -b main && g add -A && g commit -qm "3 sides" && g tag v1
sides 4
sed -i "s|URL|file://$REPO|" "$G/geo/Glorious.toml"
gb "$G/geo" run
same "git: a tag" "sides: 3" "$(cat "$out")"
has "git: fetched" "$err" "Fetching file://$REPO"
v1=$(git -C "$REPO" rev-parse v1)
has "git: locked to the tag's commit" "$G/geo/Glorious.lock" "source = \"git+file://$REPO?tag=v1#$v1\""
has "git: with its hash" "$G/geo/Glorious.lock" "checksum = "
sed -i 's/tag = "v1"/branch = "main"/' "$G/geo/Glorious.toml"
gb "$G/geo" run
same "git: a branch" "sides: 4" "$(cat "$out")"
has "git: the change of commit said" "$err" "Updating shapes v1.0.0 (git+file://$REPO?tag=v1#$v1 -> git+file://$REPO?branch=main#"
sides 5
gb "$G/geo" run
same "git: the commit locked, not the branch's newer one" "sides: 4" "$(cat "$out")"
lacks "git: nothing fetched for what is locked" "$err" "Fetching"
gb "$G/geo" update
has "git: update fetches" "$err" "Fetching file://$REPO"
gb "$G/geo" run
same "git: the branch's commit after update" "sides: 5" "$(cat "$out")"
mv "$REPO" "$work/repo-gone"
rm -rf "$G/geo/target"
gb "$G/geo" run
same "git: built with the repository gone, from its checkout" "sides: 5" "$(cat "$out")"
mv "$work/repo-gone" "$REPO"
sed -i 's/branch = "main"/tag = "v9"/' "$G/geo/Glorious.toml"
gb "$G/geo" build
same "git: a tag that is not there" 1 "$rc"
has "git: says which" "$err" "the repository of \`shapes\` (file://$REPO) has no tag \`v9\`"

# ---- new ----
gb "$work" new hello
same "new: made" 0 "$rc"
[ -f "$work/hello/Glorious.toml" ] && [ -f "$work/hello/src/main.glorious" ] && ok || bad "new: files missing"
gb "$work/hello" run
same "new: its program runs" "Hello, world!" "$(head -n 1 "$out")"
gb "$work" new hello
same "new: not over what is there" 1 "$rc"
gb "$work" new --lib shapes
gb "$work/shapes" check
same "new --lib: checks" 0 "$rc"
gb "$work" new Bad-Name
same "new: a name that is not one" 1 "$rc"

# ---- a manifest with a mistake ----
mkdir -p "$work/wrong/src"
printf '[package]\nname = "wrong"\nversion = 1\n' >"$work/wrong/Glorious.toml"
printf 'fn main() { () }\n' >"$work/wrong/src/main.glorious"
gb "$work/wrong" build
same "manifest: refused" 1 "$rc"
has "manifest: why" "$err" "error: Glorious.toml: \`version\` in [package] is an integer, not a string"
printf '[package]\nname = "wrong"\nversion = "1.0.0"\n[dependencies]\nhttp = { git = "%s/nowhere", tag = "v1" }\n' "$work" >"$work/wrong/Glorious.toml"
gb "$work/wrong" build
has "manifest: a git repository that is not there" "$err" "could not fetch \`http\` from $work/nowhere"
printf '[package]\nname = "wrong"\nversion = "1.0.0"\n[[bin]]\nname = "wrong"\nentry = "src/main.glorious"\n' >"$work/wrong/Glorious.toml"
gb "$work/wrong" build
has "manifest: a program named as the package" "$err" "two programs are named \`wrong\`"
printf '[package]\nname = "wrong"\nversion = "1.0.0"\n[dependencies]\nmissing = { path = "../missing" }\n' >"$work/wrong/Glorious.toml"
gb "$work/wrong" build
has "manifest: a path with nothing there" "$err" "\`wrong\` needs \`missing\` from ../missing, where there is no Glorious.toml"

echo "glorious-build: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
