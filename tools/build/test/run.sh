#!/bin/sh
# glorious-build compiled natively and tried on the example packages here,
# each in a copy of its own (nothing is written in this directory):
#   alone    a program with no dependencies: built, run, checked, cleaned;
#            its lock file the same across two builds, changed when a
#            source changes
#   diamond  a program needing two packages that share a third
#   cycle    two packages needing each other: refused, the cycle named
#   broken   a dependency that does not compile: the message names its file
# and `new`, a manifest with a mistake, and compile errors in a program's
# own files. The compiler is `$GLORIOUS`, else the one this repository builds.
set -u
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
GLORIOUS=${GLORIOUS:-$repo/.lake/build/bin/glorious}
export GLORIOUS
work=$(mktemp -d "${TMPDIR:-/tmp}/glorious-build-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
B="$work/glorious-build"
if ! "$GLORIOUS" native "$here/../build.glorious" "$B" >"$work/native.log" 2>&1; then
    echo "FAIL: glorious-build does not compile"; cat "$work/native.log"; exit 1
fi
cp -r "$here/alone" "$here/diamond" "$here/cycle" "$here/broken" "$work/"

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
# (A source changed: the lock is written again, its hash only.)
printf '// One more line.\n' >>"$A/src/greet/greet.glorious"
gb "$A" build
same "alone: build after a change" 0 "$rc"
has "alone: the change is seen" "$err" "Updating alone v0.1.0 (its sources changed)"
has "alone: compiled again" "$err" "Compiling alone v0.1.0"
if cmp -s "$work/lock1" "$A/Glorious.lock"; then bad "alone: lock the same after a source changed"; else ok; fi
same "alone: only the hash changed" 1 "$(diff "$work/lock1" "$A/Glorious.lock" | grep -c '^>')"
cp "$A/Glorious.lock" "$work/lock2"
gb "$A" build
cmp -s "$work/lock2" "$A/Glorious.lock" && ok || bad "alone: lock changed again with nothing changed"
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
has "diamond: a change in base is seen" "$err" "Updating base v0.1.0 (its sources changed)"
same "diamond: only base's hash changed" 1 "$(diff "$work/dlock1" "$D/app/Glorious.lock" | grep -c '^>')"
gb "$D/right" check
same "diamond: a library checked alone" 0 "$rc"
gb "$D/right" build
same "diamond: a library has no program to build" 1 "$rc"
has "diamond: a library is said to be one" "$err" "is a library"
sed -i 's/version = "0.2"/version = "0.3"/' "$D/app/Glorious.toml"
gb "$D/app" build
same "diamond: a version not allowed" 1 "$rc"
has "diamond: the version is named" "$err" "needs \`right\` version \`0.3\`, but ../right is version 0.2.3"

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
printf '[package]\nname = "wrong"\nversion = "1.0.0"\n[dependencies]\nhttp = { git = "https://example.com/http", tag = "v1" }\n' >"$work/wrong/Glorious.toml"
gb "$work/wrong" build
has "manifest: git not yet" "$err" "comes from git (https://example.com/http), which glorious-build does not fetch yet"
printf '[package]\nname = "wrong"\nversion = "1.0.0"\n[dependencies]\nmissing = { path = "../missing" }\n' >"$work/wrong/Glorious.toml"
gb "$work/wrong" build
has "manifest: a path with nothing there" "$err" "\`wrong\` needs \`missing\` from ../missing, where there is no Glorious.toml"

echo "glorious-build: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
