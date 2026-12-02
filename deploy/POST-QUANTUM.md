# Post-quantum TLS deployment

This profile puts HAProxy on public TCP port 443 and moves the existing server to `127.0.0.1:8443`. The edge requires TLS 1.3 and `X25519MLKEM768` for key establishment. Clients that only offer classical key exchange cannot connect. HAProxy forwards the HTTP/1.1 byte stream to the origin over TLS and verifies the origin's certificate and DNS identity. [RFC 10024](https://www.rfc-editor.org/rfc/rfc10024.html) · [HAProxy 3.2 configuration manual](https://docs.haproxy.org/3.2/configuration.html)

## Certificates

- **Public edge.** Install the leaf certificate, intermediates, and private key as one PEM at `/etc/secure-web-server/edge.pem`. Keep the file readable only by the HAProxy service startup account. Use ML-DSA when clients support it and you control their trust chain. For existing Web PKI clients, use a P-384 or RSA-3072-or-stronger leaf as interim authentication. Review the issuing and trust-anchor keys too. An ML-DSA leaf under a classical issuer still relies on that issuer's signature. The edge permits ML-DSA, P-384 and RSA TLS signatures and sets OpenSSL security level 3, which requires RSA keys of at least 3072 bits. Verify the exact served chain with your clients. [OpenSSL security levels](https://docs.openssl.org/3.5/man3/SSL_CTX_set_security_level/) · [Valsorda's analysis](https://words.filippo.io/nsa-advisory/)
- **Loopback origin.** Issue a separate ECDSA P-256 server certificate with the DNS SAN `origin.secure-web-server.internal` from a dedicated private origin CA. Convert the origin full chain and key with `python3 tools/prepare-cert.py origin-fullchain.pem origin-key.pem OUTDIR`. Install `chain.bin` and `key.bin` in `/etc/secure-web-server/` and restrict `key.bin` to the origin startup account. Put the origin CA certificate in `/etc/secure-web-server/origin-ca.pem`. Provision the new origin before replacing any deployed certificate files.

The hybrid protects the public key exchange. Authentication depends on the public certificate chain, and the same-host origin hop still uses X25519 and P-256. The hybrid profile is for general TLS deployments. CNSA 2.0 for National Security Systems has separate algorithm and product requirements. [CNSA 2.0 TLS profile draft](https://datatracker.ietf.org/doc/draft-becker-cnsa2-tls-profile/)

`make verify-pqc` checks the exact checked-in HAProxy profile, the matching systemd origin drop-in, and the RFC hybrid byte layout. Apply and test the runtime configuration separately. [Proof scope](../docs/PROOFS.md#post-quantum-tls-edge)

## Cutover and verification

1. Use HAProxy 3.2 with OpenSSL 3.5 or later. Check `haproxy -vv` for the runtime SSL library. Validate the configuration and certificate files with `haproxy -c -f deploy/haproxy-pqc.cfg` before changing the current listener. Test with representative clients on a staging host first.
2. On a host running the [example systemd service](secure-web-server.service), install [pqc-origin.conf](pqc-origin.conf) as `/etc/systemd/system/secure-web-server.service.d/pqc-origin.conf`. Run `systemctl daemon-reload` and restart `secure-web-server.service` to move it to loopback. Confirm it is listening on `127.0.0.1:8443`.
3. Load [haproxy-pqc.cfg](haproxy-pqc.cfg) in the HAProxy service and start the public listener on 443. The configuration is for a dedicated instance. From a client with OpenSSL 3.5 or later, run `bash test/pqc-edge.sh ADDRESS:443 DNS_NAME`. Supply the client's CA bundle as the third argument for a private PKI. The check verifies the DNS name and negotiated group, requests the root page through the proxy, and checks that a classical-only client is rejected. HAProxy connection logs include the negotiated group.

To roll back an existing direct deployment, stop the dedicated HAProxy instance, restore the previous origin credentials if they were replaced, remove the cutover drop-in, reload systemd, and restart `secure-web-server.service`. The direct listener uses classical key exchange.
