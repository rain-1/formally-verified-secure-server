#!/usr/bin/env bash
# Check a running deployment with OpenSSL 3.5 or newer and a site serving GET /.
set -euo pipefail

if (( $# < 2 || $# > 3 )); then
    echo "usage: bash test/pqc-edge.sh ADDRESS:PORT DNS_NAME [CA_PEM]" >&2
    exit 2
fi

address=$1
hostname=$2
client=(openssl s_client -connect "$address" -servername "$hostname"
    -verify_hostname "$hostname" -verify_return_error -alpn http/1.1 -brief)
if (( $# == 3 )); then
    client+=(-CAfile "$3" -no-CApath -no-CAstore)
fi

work=$(mktemp -d)
trap 'rm -- "$work"/*; rmdir -- "$work"' EXIT

if ! printf 'GET / HTTP/1.1\r\nHost: %s\r\nConnection: close\r\n\r\n' "$hostname" |
     timeout 10 "${client[@]}" -tls1_3 -groups X25519MLKEM768 -ign_eof -ignore_unexpected_eof \
         >"$work/response" 2>"$work/handshake" ||
   ! grep -q '^Negotiated TLS1\.3 group: X25519MLKEM768$' "$work/handshake" ||
   ! grep -q '^Verification: OK$' "$work/handshake" ||
   ! grep -aq '^HTTP/1\.1 200 ' "$work/response"; then
    cat "$work/handshake" >&2
    echo 'Expected a verified X25519MLKEM768 handshake and an HTTP 200 response' >&2
    exit 1
fi

if timeout 10 "${client[@]}" -tls1_3 -groups X25519 </dev/null >"$work/rejected" 2>&1 ||
   ! grep -qi 'alert handshake failure' "$work/rejected"; then
    cat "$work/rejected" >&2
    echo 'Expected the server to reject a classical-only X25519 handshake' >&2
    exit 1
fi

echo 'Verified hybrid TLS and HTTP serving, and rejection of a classical-only client'
