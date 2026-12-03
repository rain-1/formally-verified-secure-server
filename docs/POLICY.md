# Scope decisions (what the server accepts)

## HTTP
HTTP/1.1 only; `GET` and `HEAD`; origin-form targets; keep-alive and sequential pipelining; no request bodies
(`Content-Length` other than 0 and any `Transfer-Encoding` are rejected with 400); exactly one `Host` header.
No percent-decoding: files must be named `[A-Za-z0-9._~-]` (no leading dot) to be served. Query strings are ignored.
`/dir/` serves `/dir/index.html`. Anything outside this subset gets 400/405/431 — never best-effort parsing.
Limits: 8 KiB request head, 2 KiB target, 1 KiB path, 100 header lines. Idle timeout 15 s.
The server requests connection closure when a `Connection` field contains the ASCII substring `close`, using case-insensitive matching for both the name and the substring.
Not implemented: HTTP/2, range requests, conditional requests (ETag/Last-Modified), compression, caching headers, redirects.

## TLS
TLS 1.3 only (no 1.2, by decision). Suites: `TLS_AES_128_GCM_SHA256` (needs AES-NI + PCLMULQDQ; checked at startup) and
`TLS_CHACHA20_POLY1305_SHA256`; the first one the client lists that we support wins (honours client preference).
By default the server uses X25519. With `--tls-require-hybrid`, the client must advertise `X25519MLKEM768` and send its complete 1,216-byte key share in the ClientHello. An invalid ML-KEM encapsulation key or an all-zero X25519 result triggers `illegal_parameter`. Both modes use an ECDSA P-256 server certificate (`ecdsa_secp256r1_sha256`) with a chain of at most 12,000 bytes. [RFC 10024](https://www.rfc-editor.org/rfc/rfc10024.html#section-4)
ALPN: `http/1.1` (clients offering only `h2` get a `no_application_protocol` alert).

Each server write epoch can protect up to 2²⁴ records with AES-128-GCM or 2⁴⁸ records with ChaCha20-Poly1305. Protected handshake, application, and alert records all count in the epoch that protects them. When a response needs another record after exhaustion, the connection closes. The receive side retains its 2⁴⁸ sequence guard. [TLS 1.3 key-usage limits](https://www.rfc-editor.org/rfc/rfc9846.html#section-5.5)

Not implemented: HelloRetryRequest (a client that omits the required key share is rejected with handshake_failure),
`TLS_AES_256_GCM_SHA384`, secp256r1 key exchange, resumption/tickets, 0-RTT, client certificates, KeyUpdate, OCSP stapling.
Practical effect: all current mainstream browsers, curl, OpenSSL, Go, Java 11+, Python and Windows Schannel (AES-128-GCM)
can connect; very old clients and TLS 1.2-only clients cannot.
