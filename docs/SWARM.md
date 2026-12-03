# The swarm and the hybrid handshake

Three agents set out to follow one `X25519MLKEM768` handshake. The first started where the ClientHello crossed from Rust into the native core. The agent gave the receive call a proof receipt for its exact buffers and results. The replay checker could match that receipt to a numbered callback and its preceding guard.

The second agent took the client's side. It read the server flight from the wire, derived the shared secret, and checked Server Finished. Assuming the client's ML-KEM key pair gave matching encapsulation and decapsulation secrets, F\* proved that both sides arrived at the same application keys, with both record counters starting at zero.

The third agent knocked on the server's door with OpenSSL and Go. Both clients got HTTP 200 on all seven builds. After all that cryptography, all they had asked for was the same little web page.

One job stayed on the board. Carry the hybrid proof through a whole live server run.
