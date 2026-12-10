#!/bin/sh
# Whether `ci/known.txt` lists a program for a check: its reason on standard
# output, exit 0; exit 1 if it does not.
#
#   sh tests/ci/known.sh CHECK KEY
#
# KEY is a path from the repository's root (`tests/ci/errcases/e12.glorious`), or
# `case:HASH` for a test program of `glorious cases` (the first 16 digits of
# the sha256 of its text).
awk -v check="$1" -v key="$2" '
    /^#/ || NF < 3 { next }
    $1 == key && $2 == check { $1 = ""; $2 = ""; sub(/^ +/, ""); print; found = 1; exit }
    END { exit !found }' "$(dirname "$0")/known.txt"
