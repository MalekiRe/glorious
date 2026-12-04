#!/bin/sh
# Frames messages for the language server: each line of the input (a JSON
# message) written with its `Content-Length` header (its length in bytes),
# as a client sends it. Lines starting with `#`, and empty ones, are left
# out; a line starting with `!` is written as it is, after the `!`, with
# CR LF for each `\r\n` written in it (for a malformed message). Makes the
# sessions `*.in` from `*.jsonl`:
#   sh frame.sh < session.jsonl > session.in
while IFS= read -r line; do
    case "$line" in
        '#'*|'') ;;
        '!'*) printf '%s' "${line#!}" | sed 's/\\r\\n/\r\n/g' ;;
        *) printf 'Content-Length: %d\r\n\r\n%s' "$(printf '%s' "$line" | wc -c)" "$line" ;;
    esac
done
