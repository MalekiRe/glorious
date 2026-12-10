#!/bin/sh
# The compiler of stage 2 (`compiler/glorious2.glorious`), built by stage 1
# (`glorious native`) where it is not built yet or its texts changed since,
# to `GLORIOUS2` (else `glorious2` in `$TMPDIR`, else `/tmp`), and run:
#
#   glorious2.sh core|build|native FILE [OPTIONS]   as `glorious2` itself
#   glorious2.sh run FILE [OPTIONS] [-- INPUT...]   its bytecode run on the
#       VM as `glorious run` runs a program: what `main` gives shown, unless
#       it is `()`, and its exit code
#
# OPTIONS are `glorious2`'s: `--library DIR` (else this repository's),
# `--flat DIR`, `--env-from-oracle`, `--oracle DIR`, `--stats`. The files
# the oracle writes for those (`NAME.flat`, `NAME.elab`, `NAME.elab.keys`,
# `NAME.exports`) are those of `compiler/checks/oracle/core.sh` (`OUT=DIR`, in
# `DIR/core/` a directory named after the programs' own).
set -e
root=$(cd "$(dirname "$0")/.." && pwd)
bin=${GLORIOUS2:-${TMPDIR:-/tmp}/glorious2}
if [ ! -x "$bin" ] || [ -n "$(find "$root/compiler/glorious2.glorious" "$root/compiler/stage2" "$root/compiler/front" "$root/compiler/native" -name '*.glorious' -newer "$bin" | head -n 1)" ]; then
  echo "building $bin" >&2
  "$root/compiler/proofs/.lake/build/bin/glorious" native "$root/compiler/glorious2.glorious" "$bin" > /dev/null
  rm -f "$bin.ll"
fi
command=$1
[ $# -gt 0 ] && shift
case $command in
  run)
    opts=""
    while [ $# -gt 0 ] && [ "$1" != "--" ]; do opts="$opts $1"; shift; done
    [ "${1:-}" = "--" ] && shift
    gbc=$(mktemp "${TMPDIR:-/tmp}/glorious2-run-XXXXXX.gbc")
    trap 'rm -f "$gbc"' EXIT
    # shellcheck disable=SC2086
    "$bin" build $opts --library "${GLORIOUS_LIBRARY:-$root/library}" -o "$gbc"
    vm=${GLORIOUS_VM_DIR:-$root/compiler/vm/target/release}/glorious-vm
    set +e
    GLORIOUS_RUN=1 "$vm" "$gbc" "$@"
    code=$?
    rm -f "$gbc"
    exit $code
    ;;
  core|build|native)
    exec "$bin" "$command" "$@" --library "${GLORIOUS_LIBRARY:-$root/library}"
    ;;
  *)
    echo "usage: glorious2.sh core|build|native|run FILE [OPTIONS] [-- INPUT...]" >&2
    exit 64
    ;;
esac
