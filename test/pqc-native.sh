#!/usr/bin/env bash
# Native TLS 1.3 interoperability. Requires OpenSSL 3.5 or later. Also uses Go when available.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."

if ! tls_groups=$(openssl list -tls-groups -tls1_3 2>/dev/null) ||
   [[ ":$tls_groups:" != *:X25519MLKEM768:* ]]; then
    printf 'Native hybrid TLS tests require OpenSSL 3.5 or later with X25519MLKEM768 support\n' >&2
    exit 1
fi

work=$(mktemp -d)
server_pid=
cleanup() {
    if [[ -n "$server_pid" ]]; then
        kill "$server_pid" 2>/dev/null || true
        wait "$server_pid" 2>/dev/null || true
    fi
    rm -rf -- "$work"
}
trap cleanup EXIT

openssl req -x509 -noenc -newkey EC -pkeyopt ec_paramgen_curve:prime256v1 \
    -subj /CN=localhost -addext subjectAltName=DNS:localhost -days 1 \
    -keyout "$work/key.pem" -out "$work/cert.pem" 2>"$work/cert.log"
python3 tools/prepare-cert.py "$work/cert.pem" "$work/key.pem" "$work" >/dev/null
port=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
"${BIN:-_build/server}" --root test/site --bind 127.0.0.1 --port "$port" \
    --tls-chain "$work/chain.bin" --tls-key "$work/key.bin" --tls-require-hybrid \
    >"$work/server.log" 2>&1 &
server_pid=$!
for ((attempt = 0; attempt < 100; attempt++)); do
    if grep -q '^listening on ' "$work/server.log"; then break; fi
    if ! kill -0 "$server_pid" 2>/dev/null; then break; fi
    sleep 0.05
done
if ! grep -q '^listening on ' "$work/server.log"; then
    cat "$work/server.log" >&2
    exit 1
fi

client=(openssl s_client -connect "127.0.0.1:$port" -servername localhost -verify_hostname localhost
    -CAfile "$work/cert.pem" -verify_return_error -alpn http/1.1 -brief -tls1_3)
suites=(TLS_CHACHA20_POLY1305_SHA256)
if grep -q 'AES-128-GCM' "$work/server.log"; then
    suites+=(TLS_AES_128_GCM_SHA256)
fi
for suite in "${suites[@]}"; do
    for groups in X25519MLKEM768 '*X25519:*X25519MLKEM768'; do
        if ! printf 'GET / HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n' |
            timeout 10 "${client[@]}" -ciphersuites "$suite" -groups "$groups" -ign_eof >"$work/http" 2>"$work/tls" ||
            ! grep -q '^Negotiated TLS1\.3 group: X25519MLKEM768$' "$work/tls" ||
            ! grep -q '^Verification: OK$' "$work/tls" ||
            ! grep -aq '^HTTP/1\.1 200 ' "$work/http"; then
            printf '%s failed with groups %s\n' "$suite" "$groups" >&2
            cat "$work/tls" "$work/server.log" >&2
            exit 1
        fi
    done
done

for groups in X25519 '*X25519:X25519MLKEM768'; do
    if timeout 10 "${client[@]}" -groups "$groups" </dev/null >"$work/tls" 2>&1 ||
       ! grep -qi 'alert handshake failure' "$work/tls"; then
        cat "$work/tls" "$work/server.log" >&2
        exit 1
    fi
done

# RFC 10024 requires illegal_parameter for either invalid component.
python3 - "$port" <<'PY' || { cat "$work/server.log" >&2; exit 1; }
import socket
import sys


def vector(data, width=2):
    return len(data).to_bytes(width, "big") + data


def extension(kind, data):
    return kind.to_bytes(2, "big") + vector(data)


def client_hello(kem_key, x25519_share):
    group = bytes.fromhex("11ec")
    extensions = (
        extension(10, vector(group))
        + extension(13, vector(bytes.fromhex("0403")))
        + extension(43, vector(bytes.fromhex("0304"), 1))
        + extension(51, vector(group + vector(kem_key + x25519_share)))
    )
    body = bytes.fromhex("0303") + bytes(32) + b"\0"  # legacy version, random, session ID
    body += vector(bytes.fromhex("1303")) + b"\x01\x00" + vector(extensions)
    return bytes.fromhex("160301") + vector(b"\x01" + vector(body, 3))


port = int(sys.argv[1])
cases = (
    ("noncanonical ML-KEM encapsulation key", b"\xff" * 1152 + bytes(32), b"\x09" + bytes(31)),
    ("all-zero X25519 share", bytes(1184), bytes(32)),
)
for name, kem_key, x25519_share in cases:
    with socket.create_connection(("127.0.0.1", port), timeout=5) as sock:
        sock.sendall(client_hello(kem_key, x25519_share))
        with sock.makefile("rb") as wire:
            alert = wire.read(7)
        if alert != bytes.fromhex("1503030002022f"):
            raise SystemExit(f"{name}: expected fatal illegal_parameter, received {alert.hex()}")
PY

if command -v go >/dev/null && GOTOOLCHAIN=local go doc crypto/tls.X25519MLKEM768 >/dev/null 2>&1; then
    if ! GOTOOLCHAIN=local timeout 60 go run test/pqc-client.go "127.0.0.1:$port" "$work/cert.pem"; then
        cat "$work/server.log" >&2
        exit 1
    fi
else
    printf 'Skipped Go interoperability check (Go 1.24 or later with X25519MLKEM768 required)\n'
fi

if ! kill -0 "$server_pid" 2>/dev/null; then
    cat "$work/server.log" >&2
    exit 1
fi
printf 'Native X25519MLKEM768 served HTTP with %s and rejected missing or invalid shares\n' "${suites[*]}"
