# `glorious_kv`

Crash-safe linear-transaction KV engine and interactive CLI/wire-protocol server written in 100% safe, idiomatic Glorious (zero `unsafe`).

## Highlights

- **True Linear Transaction Tokens (`Use<[1, 1]>`)**: `LinearTx` cannot be silently dropped, leaked, or double-committed. Every transaction MUST be explicitly consumed via `kv_commit` or `kv_rollback` — enforced at compile time.
- **Effect-Polymorphic Storage & Clock (`effect DiskLog`, `effect Clock`)**:
  - **Real append-only WAL backend**: linear `std::fs::File` handles with `sync_all` + atomic log compaction.
  - **Deterministic fault-injecting crash simulator**: tests mid-write power loss at 100% of WAL byte boundaries and single-byte bit-flip corruption across every byte, verifying ACID atomicity, monotonicity, durability, and CRC32 integrity.
- **Interactive CLI & Wire Protocol**: `SET`, `GET`, `DEL`, `BEGIN`, `COMMIT`, `ROLLBACK`, `COMPACT`, `STATS`, `KEYS`, `PING`, `QUIT`.

## Usage

```sh
# Run the full ACID crash-injection & real-disk persistence suite
glorious_kv --selftest

# Interactive protocol server over stdin/stdout
glorious_kv --db /tmp/my.wal

# Non-interactive batch mode
glorious_kv --db /tmp/my.wal --exec "BEGIN; SET k1 v1; SET k2 v2; COMMIT; GET k1; STATS"
```
