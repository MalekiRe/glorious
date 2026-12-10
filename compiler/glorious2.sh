#!/bin/sh
# Wrapper around the self-hosted Stage 2 Glorious compiler (`glorious2`).
# Uses `GLORIOUS2` if set, otherwise `build/bootstrap/glorious2`.
#
# Usage:
#   glorious2.sh check|core|ssa|ir|c|ptx|spirv|wgsl|wasm|x86|native FILE [OPTIONS]
#   glorious2.sh run FILE [OPTIONS] [-- INPUT...]   compile natively and run
#
# OPTIONS are forwarded directly to `glorious2` (`--library DIR`, `--lib`,
# `--raw-rt`, `--target TRIPLE`, `--shared`, `--sm ARCH`, `--stats`, `-g`).
set -e
root=$(cd "$(dirname "$0")/.." && pwd)
bin=${GLORIOUS2:-$root/build/bootstrap/glorious2}
if [ ! -x "$bin" ]; then
  echo "glorious2 not found at $bin; run 'sh compiler/bootstrap/bootstrap.sh' or set GLORIOUS2" >&2
  exit 1
fi
command=$1
[ $# -gt 0 ] && shift
case $command in
  run)
    opts=""
    while [ $# -gt 0 ] && [ "$1" != "--" ]; do opts="$opts $1"; shift; done
    [ "${1:-}" = "--" ] && shift
    exe=$(mktemp "${TMPDIR:-/tmp}/glorious2-run-XXXXXX")
    trap 'rm -f "$exe"' EXIT
    # shellcheck disable=SC2086
    "$bin" native $opts --library "${GLORIOUS_LIBRARY:-$root/library}" -o "$exe"
    set +e
    "$exe" "$@"
    code=$?
    rm -f "$exe"
    exit $code
    ;;
  check|build|core|ssa|ir|c|ptx|spirv|wgsl|wasm|x86|native)
    exec "$bin" "$command" "$@" --library "${GLORIOUS_LIBRARY:-$root/library}"
    ;;
  *)
    echo "usage: glorious2.sh check|core|ssa|ir|c|ptx|spirv|wgsl|wasm|x86|native|run FILE [OPTIONS] [-- INPUT...]" >&2
    exit 64
    ;;
esac
