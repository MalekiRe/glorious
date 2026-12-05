#!/bin/sh
# A program built natively (`glorious native`) and run, as `glorious run`
# runs it on the VM:
#
#   sh ci/run-native.sh FILE [INPUT...]
#
# What the compile refuses is said as `glorious native` says it, with its
# exit status; otherwise what the program writes, and its exit status. For
# what holds programs to what they should give (`conformance/run.sh -c`,
# `ci/examples.sh`) to hold their native builds to it. `GLORIOUS`: the
# compiler (default the repository's).
set -u
G=${GLORIOUS:-$(cd "$(dirname "$0")/.." && pwd)/.lake/build/bin/glorious}
file=$1
shift
work=$(mktemp -d "${TMPDIR:-/tmp}/native.XXXXXX")
trap 'rm -rf "$work"' EXIT
"$G" native "$file" "$work/program" > /dev/null || exit
"$work/program" "$@"
