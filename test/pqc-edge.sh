#!/usr/bin/env bash
# Check a running deployment with OpenSSL 3.5 or newer and a site serving GET /.
set -euo pipefail
export LC_ALL=C

if (( $# < 2 || $# > 3 )); then
    echo "usage: bash test/pqc-edge.sh ADDRESS:PORT DNS_NAME [CA_PEM]" >&2
    exit 2
fi

address=$1
hostname=$2
client=(openssl s_client -connect "$address" -servername "$hostname"
    -verify_hostname "$hostname" -verify_return_error -alpn http/1.1)
if (( $# == 3 )); then
    client+=(-CAfile "$3" -no-CApath -no-CAstore)
fi

work=$(mktemp -d)
trap 'rm -- "$work"/*; rmdir -- "$work"' EXIT

request() {
    printf 'GET / HTTP/1.1\r\nHost: %s\r\nConnection: close\r\n\r\n' "$hostname" |
        timeout 10 "${client[@]}" -tls1_3 -groups X25519MLKEM768 -ign_eof -ignore_unexpected_eof "$@"
}

if ! request -brief -sess_out "$work/session.pem" \
         >"$work/response" 2>"$work/handshake" ||
   ! grep -q '^Negotiated TLS1\.3 group: X25519MLKEM768$' "$work/handshake" ||
   ! grep -q '^Verification: OK$' "$work/handshake" ||
   ! grep -aq '^HTTP/1\.1 200 ' "$work/response"; then
    cat "$work/handshake" >&2
    echo 'Expected a verified X25519MLKEM768 handshake and an HTTP 200 response' >&2
    exit 1
fi

if [[ -s "$work/session.pem" ]]; then
    if ! request -sess_in "$work/session.pem" >"$work/reconnect" 2>&1 ||
       ! grep -aq '^New, TLSv1\.3, Cipher is ' "$work/reconnect" ||
       ! grep -aq '^HTTP/1\.1 200 ' "$work/reconnect"; then
        cat "$work/reconnect" >&2
        echo 'Expected a new hybrid TLS handshake when presenting the previous ticket' >&2
        exit 1
    fi
fi

if timeout 10 "${client[@]}" -brief -tls1_3 -groups X25519 </dev/null >"$work/rejected" 2>&1 ||
   ! grep -qi 'alert handshake failure' "$work/rejected"; then
    cat "$work/rejected" >&2
    echo 'Expected the server to reject a classical-only X25519 handshake' >&2
    exit 1
fi

if timeout 10 "${client[@]}" -brief -tls1_2 </dev/null >"$work/rejected" 2>&1 ||
   ! grep -qi 'alert protocol version' "$work/rejected"; then
    cat "$work/rejected" >&2
    echo 'Expected the server to reject a TLS 1.2 connection' >&2
    exit 1
fi

echo 'Verified hybrid TLS and HTTP serving, with classical-only TLS, TLS 1.2, and resumption excluded'
