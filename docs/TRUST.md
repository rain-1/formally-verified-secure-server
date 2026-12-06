# Trusted computing base

A proof is a statement about a model. These are the things the guarantees depend on:

**Toolchain (soundness of the proofs and of the generated code)**
- F* + Z3 for the proofs, KaRaMeL for C extraction, GCC for the C core, and rustc/LLVM for the shell.
  Mitigation: none beyond tool maturity; this is the standard HACL*/EverParse trust story.
- Extraction is tail-recursive-heavy; gcc -O2 turns these into loops, but it is not guaranteed. Worst-case recursion
  depth is bounded by input sizes (<= 8 KiB request, <= 16 KiB record), well within the default stack.

**Crypto**
- HACL* / EverCrypt / Vale as vendored in `csrc/hacl` (published proofs, not re-checked here).
- The native hybrid path binds a fixed-size ML-KEM-768 encapsulation call to libcrux 0.0.12's portable Rust implementation. F* takes the adapter contract as an assumption. Kani proves the adapter’s output frame and byte handoff given modeled libcrux and memory-wipe operations. Rust obtains the encapsulation input from the kernel entropy source. Upstream reports partial proof coverage across the pinned libcrux implementation. [Local primitive contract](../src/Rust.MlKem768.fst) · [Adapter proof](../shell/verify/pqc_abi.rs) · [Pinned upstream verification status](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/libcrux-ml-kem/proofs/verification_status.md)
- The honest hybrid peer theorem assumes the client’s ML-KEM decapsulation agrees with encapsulation for its offered public key. The server uses encapsulation only. Interoperability exercises actual peer decapsulation and certificate validation with OpenSSL and Go. [Agreement premise](../src/Tls.PqcPeer.fst) · [Interoperability gate](../test/pqc-native.sh)
- The assumed contracts in `src/Hacl.*.fst` link SHA-256, HMAC, HKDF, X25519, ECDSA P-256 signing, and ChaCha20-Poly1305 to the vendored HACL* specifications. The AES-128-GCM binding assumes that the linked EverCrypt and Vale implementations compute the pinned Vale GCM specification and report backend availability after EverCrypt initialization. The specification depends on Vale's assumed AES round operations and word semantics. The counter-mode proof uses `reveal_ixor` from the matching upstream revision to interpret Vale word XOR as bitwise XOR. The linked backend evidence covers initialization and dispatch with modeled probe results. We trust the assembly probes and continued support for the selected instructions across the CPUs that can run the server. [Proof scope](PROOFS.md#assumed-trusted-interfaces) · [Backend evidence](PROOFS.md#rust-tls-credential-handoff) · [Pinned XOR interpretation](../third_party/hacl-fstar/vale/Vale.Def.TypesNative_s.fst#L11)
- The peer's CertificateVerify check uses the vendored P-256 verifier model. The local proof checks the P-256 field and scalar primes and proves that successful modeled signing verifies under the derived public key. It uses the pinned group and projection lemmas. The vendored model still admits field primality internally, affine addition closure and associativity, and the projective addition and doubling refinements. The authorized peer path extracts the leaf point from the received Certificate message. It assumes a certificate policy that judges the exact received list and the extracted key. [Signing theorem](../src/Tls.P256Signing.fst#L114) · [Peer signature check](../src/Tls.PeerCertificate.fst#L99) · [Vendored P-256 lemmas](../third_party/hacl-fstar/specs/Spec.P256.Lemmas.fst)
- The exact-leaf pin theorem assumes that a trusted provisioner associates the configured DER certificate with the reference identity and authorizes it for server authentication during the configured interval. The caller supplies the reference identity and time. General X.509 path validation is open. [Pin model and theorem](../src/Tls.PinnedPeer.fst#L14)
- Constant-time assurance combines upstream guarantees with scoped timing measurements, machine-code review, and Memcheck traces. The auditor treats observable outcomes such as the Finished match bit as public at the return boundary. Platform-dependent leakage and unexercised paths remain part of the trust assumptions. [Constant-time checks](ASSURANCE.md#constant-time-checks)

**Specifications**
- `src/Http.Spec.fst` and docs/POLICY.md. A wrong specification is proven faithfully. Review these first.
- The F\* ClientHello binding assumes heap preservation and both directions of exact prefix recognition. Aristotle's C-level result gives evidence for the binding on Linux x86-64 under the stated library and platform contracts. The concrete F\* and Lean grammars are matched by review at the interface. [ClientHello evidence](evidence/aristotle-clienthello-validator.md)

**Unverified code**
- The Rust shell uses owned file descriptors, checked indexing, and typed buffers. The hand-written C ABIs in `shell/src/core.rs` and `shell/src/site.rs` must uphold the Low* contracts. Kani checks the site snapshot table construction, bounded site traversal, the seccomp verdict, and the Landlock ruleset. The deployed site loader uses extracted Low* to validate names and write keys, with exact output slices linked to the F* traversal model. Applying the model to the rest of the Rust walk beyond the Kani models remains open. The Linux syscall wrappers and kernel enforcement remain trusted. The socket suite exercises the combined binary, and ASan/UBSan instrument the C core in the sanitizer build. [Site loader proof](PROOFS.md#site-snapshot-loader) · [Sandbox proof](PROOFS.md#sandbox-policy)
- The startup DER traversal identifies the first CertificateEntry's named-curve P-256 SPKI. `Credentials` passes the same chain and key to the TLS core after the Low* key match. Kani checks the Rust traversal’s individual selection stages. Kani also checks which buffers the Rust wrapper passes across the ABI under modeled native calls. The argument uses review of the Rust and F* grammar correspondence and assumes the linked native functions implement the Low* contracts. Certificate signatures, issuers, validity periods, names, and key custody remain part of deployment and peer validation. [Leaf extraction](../shell/src/credential.rs) · [Credential ownership](../shell/src/core.rs) · [Key-check contract](../src/Tls.Credentials.fst)
- The offline conversion tool `tools/prepare-cert.py` runs at deploy time. The server checks the resulting leaf and scalar at startup.

**Environment**
- Linux kernel, glibc, hardware, `pf`, `sshd`, certificate issuance/renewal (ACME is out of scope; restart the server to reload certs).

**Defense in depth (not proofs, but limits the damage of a bug in any of the above)**
- After startup the process is confined with `no_new_privs`, Landlock (covered filesystem operations and, on supported kernels, new TCP binds and connects),
  and a seccomp-BPF syscall allowlist. It never touches the filesystem while serving
  (site is loaded into memory once), so path traversal is structurally impossible in addition to being proved impossible at the key level.
- Optional numeric `--uid` and `--gid` drop privileges before the sandbox is applied.
