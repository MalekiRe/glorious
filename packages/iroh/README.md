# Glorious Iroh & QUIC v1

A compact, zero-dependency, wire-compatible **RFC 9000 QUIC v1 + RFC 9001 TLS 1.3 + RFC 9002 Loss/Congestion Control + Iroh P2P (NodeId, Relay, STUN, DISCO)** library written in **3,941 lines** of pure idiomatic Glorious.

No OpenSSL. No `ring`. No `async`/`Pin` coloring. Works identically on Linux, macOS, Windows, Android, and WebAssembly.

## Architecture & LOC Breakdown

| Module | Lines | What It Implements |
| :--- | ---: | :--- |
| [`crypto/crypto.glorious`](crypto/crypto.glorious) | 1,048 | Pure-Glorious FIPS 180-4 SHA-256 & SHA-512, RFC 5869 HKDF, TLS 1.3 `HKDF-Expand-Label`, NIST AES-128-GCM + AES-ECB HP, RFC 8439 ChaCha20-Poly1305 + ChaCha20 HP, RFC 7748 X25519, RFC 8032 Ed25519 |
| [`wire/wire.glorious`](wire/wire.glorious) | 568 | RFC 9000 varints, Long/Short headers, Appendix A PN reconstruction, RFC 9001 AEAD & Header Protection, all 18 QUIC & RFC 9221 `DATAGRAM` frames |
| [`tls/tls.glorious`](tls/tls.glorious) | 766 | RFC 8446 TLS 1.3 + RFC 9001 QUIC-TLS key schedule, X25519 ECDHE, mutual Ed25519 `NodeId` auth (RFC 7250 RawPublicKey SPKI & X.509), ALPN, RFC 9000 §18.2 Transport Parameters |
| [`quic/quic.glorious`](quic/quic.glorious) | 848 | 3 packet spaces (Initial/Handshake/1-RTT), coalesced datagrams, ordered CRYPTO/STREAM reassembly, RFC 9002 RTT/PTO/packet-threshold loss recovery + NewReno congestion control, flow control, path validation |
| [`relay/relay.glorious`](relay/relay.glorious) | 317 | Iroh Relay binary frame codec (`SendPacket`/`RecvPacket`/`ServerKey`/…), embeddable `RelayServer`, RFC 5389 STUN (`XOR-MAPPED-ADDRESS`), encrypted Iroh DISCO (`TS💬`) `CallMeMaybe`/`Ping`/`Pong` hole-punching |
| [`endpoint/endpoint.glorious`](endpoint/endpoint.glorious) | 384 | `SecretKey`, `NodeId`, `NodeAddr`, `NodeTicket` (`iroh1:...`), ALPN `Router`, linear `Use<[1, 1]>` `LinearConn`/`LinearSendStream`, `effect IrohLink` with live OS `UdpSocket` and deterministic loss/NAT/relay `SimNetwork` handlers |
| [`iroh.glorious`](iroh.glorious) | 10 | Public library root |
| **Total** | **3,941** | Complete zero-dependency QUIC v1 + TLS 1.3 + Iroh P2P stack |

## Glorious Idioms Highlighted

- **True Linear `Use<[1, 1]>` Connections & Streams:** `LinearConn` and `LinearSendStream` cannot be silently dropped on an early return — you must explicitly call `linear_stream_finish` and `linear_conn_close` (statically verified by compile-fail tests).
- **Zero-Color Effect-Swappable Transport (`effect IrohLink`):** The exact same QUIC handshake & stream code runs over **real OS UDP sockets** (`run_live_udp_pair`) AND under a **deterministic loss/reordering/NAT/relay simulator** (`run_sim_network`) simply by swapping the effect handler.

## Running the Test Suite

```bash
sh packages/iroh/test/run.sh
```

Verifies:
1. Official NIST & RFC test vectors (SHA-256/512, HKDF RFC 5869, AES-128-GCM NIST + tamper reject, ChaCha20-Poly1305 RFC 8439, X25519 RFC 7748, Ed25519 RFC 8032, RFC 9001 Appendix A.1 QUIC v1 Initial keys).
2. Live loopback UDP (`127.0.0.1:0`) QUIC v1 + TLS 1.3 mutual-Ed25519 handshake, ALPN Router, 16 KB + 4 KB + uni multiplexed streams, RFC 9221 Datagrams, `PATH_CHALLENGE`/`PATH_RESPONSE`, and `CONNECTION_CLOSE`.
3. 20% packet loss + out-of-order delivery proving RFC 9002 retransmission delivers an 8 KB stream byte-for-byte intact.
4. NAT-blocked Iroh Relay fallback + RFC 5389 STUN + encrypted DISCO hole-punching + `NodeTicket` round-trip + ALPN mismatch rejection.
5. Static compile-fail rejection of leaked `LinearConn` and `LinearSendStream`.
