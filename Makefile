# Targets:
#   make verify   verify all F* sources
#   make verify-pqc   verify the native X25519MLKEM768 handshake and peer agreement
#   make verify-pqc-abi   verify the Rust ML-KEM adapter with Kani
#   make verify-shell-tls   verify Rust TLS ingress, queued writes, and startup credentials with Kani
#   make verify-shell-dispatch   check the bounded TLS wake and writable resumption harness
#   make verify-shell-receipts   run the bounded server-loop receipt harnesses
#   make verify-shell-table   check token routing in a bounded Rust connection table
#   make verify-shell-startup   verify the sandbox policy and the site loader with Kani
#   make verify-aes-backend   verify the vendored AES-GCM dispatch with CBMC
#   make verify-aes-backend-deployment   check the linked AES-GCM initialization boundary
#   make c        extract verified code to C (_build/c)
#   make server   build the server binary
#   make test-pqc test native hybrid TLS on the dynamic and static release binaries
#   make test-matrix test runtime behavior across C optimization levels and with sanitizers
#   make timing   measure compiled TLS crypto paths
#   make ct-trace check secret-derived branches and addresses with Memcheck
E := $(CURDIR)/.toolchain/everparse/everparse
FSTAR := $(E)/bin/fstar.exe
KRML := $(E)/bin/krml
KANI ?= kani
CARGO_KANI ?= cargo kani
RECEIPT_HARNESS ?= live_loop_positions_
GOTO_CC ?= goto-cc
CBMC ?= cbmc
CACHE := _build/cache
FSTFLAGS := --include $(E)/lib/krml --include src --include third_party/hacl-fstar/specs --include third_party/hacl-fstar/lib --include third_party/hacl-fstar/vale --cache_checked_modules --cache_dir $(CACHE)
# Verify the Vale specification sources and interfaces in dependency order.
VALE_SOURCES := $(addprefix third_party/hacl-fstar/vale/,Vale.Def.Opaque_s.fsti Vale.Def.Opaque_s.fst \
  Vale.Def.Prop_s.fst Vale.Lib.Seqs_s.fst Vale.Def.Words_s.fsti Vale.Def.Words_s.fst \
  Vale.Def.Words.Two_s.fsti Vale.Def.Words.Two_s.fst Vale.Def.Words.Four_s.fsti Vale.Def.Words.Four_s.fst \
  Vale.Def.Words.Seq_s.fsti Vale.Def.Words.Seq_s.fst Vale.Def.Types_s.fst Vale.Def.TypesNative_s.fst Vale.Math.Poly2.Defs_s.fst \
  Vale.Math.Poly2_s.fsti Vale.Math.Poly2_s.fst Vale.Math.Poly2.Bits_s.fsti Vale.Math.Poly2.Bits_s.fst \
  Vale.AES.GF128_s.fsti Vale.AES.GF128_s.fst Vale.AES.AES_common_s.fst Vale.AES.AES_s.fst \
  Vale.AES.GCTR_s.fst Vale.AES.GHash_s.fst Vale.AES.GCM_s.fst)
# dependency order
MODS := Tls.Spec Http.Spec Http.Core Http.Parse Http.Server Site.Key Site.Pack \
        Hacl.Hash.SHA2 Hacl.HMAC Hacl.HKDF Hacl.Curve25519_51 Hacl.AEAD_Chacha20Poly1305 Hacl.P256 EverCrypt.AEAD \
        Tls.Util Tls.Credentials Tls.Crypto Tls.ChValid Tls.Hello Tls.State Tls.Kdf Tls.Flight Tls.Server Tls.Conn
FST_SOURCES := $(addprefix src/,$(addsuffix .fst,$(MODS)))
FST_PQC_SOURCES := src/Rust.MlKem768.fst src/Tls.PqcHybrid.fst src/Tls.PqcServer.fst src/Tls.PqcConn.fst src/Tls.ReceiveAbi.fst
FST_PQC_INPUT := $(addprefix src/,Tls.Spec.fst Tls.Hello.fst Tls.Kdf.fst)
FST_PQC_CORE := $(addprefix src/,Tls.Flight.fst Tls.Server.fst Tls.Conn.fst)
FST_PQC_PEER := src/Tls.PqcPeerWire.fst src/Tls.PqcPeer.fst src/Tls.PqcReceive.fst
FST_PQC_PROOFS := src/Tls.PqcFinished.fst $(FST_PQC_PEER)
FST_AES_MODEL := src/Tls.ByteXor.fst src/Tls.AesCounter.fst src/Tls.AesGcm.fsti src/Tls.AesGcm.fst
FST_PROOFS := src/Site.Traversal.fst src/Site.Snapshot.fst src/Site.Replay.fst src/Site.DirectoryReplay.fst src/Tls.Sequence.fst src/Tls.ReceiveHistory.fst src/Tls.SocketIngress.fst src/Tls.SocketEgress.fst \
  src/Tls.ResponseChunk.fst src/Tls.ReplyRetirement.fst src/Tls.ConnectionLifetime.fst \
  src/Tls.DriverProgress.fst src/Tls.HandshakeDriver.fst src/Tls.DriverBytes.fst \
  src/Tls.HandshakeBytes.fst src/Tls.ApplicationDriver.fst \
  src/Tls.ApplicationBytes.fst src/Tls.Reactor.fst src/Tls.ReactorSnapshot.fst src/Tls.ReactorPoll.fst \
  src/Tls.RecordPrefix.fst src/Tls.Primality.fst \
  src/Tls.X25519Scalar.fst src/Tls.X25519Arithmetic.fst src/Tls.X25519Curve.fst \
  src/Tls.X25519Ladder.fst src/Tls.X25519.fst src/Tls.X25519Prime.fst src/Tls.X25519Group.fst \
  src/Tls.ByteSequence.fst src/Tls.ChaChaRoundTrip.fst src/Tls.PeerFinished.fst \
  src/Tls.Der.fst src/Tls.CertificateDer.fst src/Tls.X509Leaf.fst src/Tls.X509Extensions.fst \
  src/Tls.X509Identity.fst src/Tls.X509Names.fst \
  src/Tls.P256Prime.fst src/Tls.P256Group.fst src/Tls.P256PointEncoding.fst src/Tls.P256Signing.fst \
  src/Tls.PeerCertificate.fst src/Tls.PeerCredential.fst src/Tls.X509Signature.fst src/Tls.X509Validity.fst \
  src/Tls.X509Path.fst src/Tls.Trace.fst src/Tls.CaPeer.fst \
  src/Tls.HttpReply.fst src/Tls.HttpTrace.fst src/Tls.NativeReceive.fst src/Tls.NativeEpoch.fst \
  src/Tls.TerminalEpoch.fst src/Tls.WakeEpoch.fst src/Tls.HandshakeWake.fst src/Tls.AcceptWake.fst \
  src/Tls.ReceiveGateEpoch.fst src/Tls.ConnectionEpoch.fst \
  src/Tls.HandshakeReceiveEpoch.fst src/Tls.ApplicationReceiveEpoch.fst src/Tls.ResponseEpoch.fst src/Tls.PollEpoch.fst \
  src/Tls.ActionEpoch.fst src/Tls.PollTable.fst src/Tls.PollTranscript.fst src/Tls.PeerHandshake.fst src/Tls.PinnedPeer.fst \
  src/Tls.SecurityTrace.fst src/Tls.SecurityProjection.fst src/Tls.SecurityBudget.fst src/Tls.SecuritySchedule.fst \
  src/Tls.ServerLoop.fst src/Tls.ServerBatch.fst src/Tls.ServerReplay.fst \
  test/Tls.FiniteHttpReceipt.fst
CC ?= gcc
OBJDUMP ?= objdump
READELF ?= readelf
VALGRIND ?= valgrind
LOCAL_RUST := $(CURDIR)/.toolchain/rust
ifneq ($(wildcard $(LOCAL_RUST)/cargo/bin/cargo),)
CARGO ?= env RUSTUP_HOME="$(LOCAL_RUST)/rustup" CARGO_HOME="$(LOCAL_RUST)/cargo" "$(LOCAL_RUST)/cargo/bin/cargo"
else
CARGO ?= cargo
endif
OUT ?= _build/server
STATIC_OUT ?= _build/server-static
HARDEN := -fstack-protector-strong -fstack-clash-protection -fcf-protection=full -ftrivial-auto-var-init=zero -D_FORTIFY_SOURCE=3 -fPIE
OPT ?= -O2
CFLAGS ?= -std=gnu11 $(OPT) -Wall -Wextra -Wno-parentheses $(HARDEN)
# The trace report identifies reviewed branches by their debug source locations.
TRACE_DEBUG := $(if $(filter ct-trace,$(MAKECMDGOALS)),-g)
LDFLAGS ?= -Wl,-z,relro,-z,now,-z,noexecstack
AUTO_CONFIG_SRC := csrc/hacl/EverCrypt_AutoConfig2.c
HACL_SRC := $(addprefix csrc/hacl/,Hacl_AEAD_Chacha20Poly1305.c Hacl_Bignum256.c Hacl_Bignum.c Hacl_Chacha20.c \
  Hacl_Curve25519_51.c Hacl_Hash_Base.c Hacl_Hash_MD5.c Hacl_Hash_SHA1.c Hacl_Hash_SHA2.c Hacl_HKDF.c Hacl_HMAC.c \
  Hacl_MAC_Poly1305.c Hacl_P256.c Lib_Memzero0.c Hacl_Hash_SHA3.c Hacl_Hash_Blake2b.c Hacl_Hash_Blake2s.c \
  EverCrypt_AEAD.c EverCrypt_Chacha20Poly1305.c EverCrypt_Poly1305.c Vale.c) $(AUTO_CONFIG_SRC) \
  csrc/hacl/aesgcm-x86_64-linux.S csrc/hacl/cpuid-x86_64-linux.S csrc/hacl/poly1305-x86_64-linux.S
CORE_SRC := _build/c/Http_Server.c _build/c/Site_Key.c _build/c/Site_Pack.c _build/c/Tls_Credentials.c _build/c/Tls_Conn.c csrc/everparse/ClientHello.c csrc/everparse/ch_check.c $(HACL_SRC)
PQC_SRC := _build/c/Tls_PqcConn.c _build/c/Tls_ReceiveAbi.c
CORE_INCLUDE_DIRS := _build/c csrc/hacl csrc/krml csrc/everparse
RUST_LINK := $(RUST_LIBS) $(addprefix -C link-arg=,$(LDFLAGS))
export PATH := $(E)/bin:$(PATH)

.PHONY: verify verify-pqc verify-pqc-abi verify-shell-tls verify-shell-dispatch verify-shell-receipts verify-shell-table verify-shell-startup verify-aes-backend verify-aes-backend-deployment c native server server-static test-pqc test-matrix fuzz timing ct-trace clean
verify:
	@mkdir -p $(CACHE)
	@for source in $(VALE_SOURCES) $(FST_AES_MODEL) $(FST_SOURCES) $(FST_PQC_SOURCES) $(FST_PROOFS) $(FST_PQC_PROOFS); do \
	  printf '%-68s' "$$source"; \
	  if out=$$($(FSTAR) $(FSTFLAGS) "$$source" 2>&1); then echo ok; \
	  else echo FAILED; printf '%s\n' "$$out"; exit 1; fi; \
	done

verify-pqc:
	mkdir -p $(CACHE)
	$(FSTAR) $(FSTFLAGS) $(FST_PQC_INPUT)
	$(FSTAR) $(FSTFLAGS) $(FST_PQC_CORE)
	$(FSTAR) $(FSTFLAGS) $(FST_PQC_SOURCES) src/Tls.PqcFinished.fst
	@for source in $(FST_PQC_PEER); do \
	  $(FSTAR) $(FSTFLAGS) "$$source" || exit 1; \
	done

verify-pqc-abi:
	$(CARGO_KANI) -Z stubbing --manifest-path shell/Cargo.toml --target-dir _build/kani/pqc-abi \
	  --bin secure-web-server --harness pqc::verification

verify-shell-tls: verify-pqc-abi verify-shell-startup
	mkdir -p _build/kani/input _build/kani/output _build/kani/staging _build/kani/retirement _build/kani/events _build/kani/socket-read _build/kani/credential _build/kani/credential-abi _build/kani/drive-actions _build/kani/action-seal
	$(KANI) --target-dir _build/kani/input shell/verify/tls_input.rs
	$(KANI) --target-dir _build/kani/output shell/verify/tls_output.rs
	$(KANI) --target-dir _build/kani/retirement shell/verify/reply_retirement.rs
	$(KANI) --target-dir _build/kani/events shell/verify/connection_events.rs
	$(KANI) -Z unstable-options --target-dir _build/kani/staging shell/verify/tls_staging.rs \
	  --cbmc-args --arrays-uf-always
	$(KANI) -Z unstable-options --target-dir _build/kani/socket-read shell/verify/socket_read.rs \
	  --cbmc-args --arrays-uf-always
	$(KANI) -Z unstable-options --target-dir _build/kani/credential shell/verify/tls_credential.rs \
	  --cbmc-args --arrays-uf-always
	RUSTFLAGS="$(strip $(RUSTFLAGS) --edition=2021 --check-cfg=cfg(kani_dispatch))" \
	  $(KANI) -Z stubbing --target-dir _build/kani/credential-abi shell/verify/tls_credential_abi.rs
	RUSTFLAGS="$(strip $(RUSTFLAGS) --edition=2021 --cfg=kani_dispatch --check-cfg=cfg(kani_dispatch) --check-cfg=cfg(test))" \
	  $(KANI) -Z stubbing -Z unstable-options --target-dir _build/kani/drive-actions \
	    --harness guarded_snapshot_uses_the_same_live_spans_and_reply \
	    --harness epoll_dispatch_joins_a_blocked_write_to_its_retained_view \
	    --harness receive_action_observes_the_committed_spans \
	    --harness parse_action_observes_and_installs_the_native_reply \
	    --harness half_close_action_observes_the_exact_result_and_activity \
	    shell/verify/tls_credential_abi.rs --cbmc-args --symex-cache-dereferences
	RUSTFLAGS="$(strip $(RUSTFLAGS) --edition=2021 --cfg=kani_dispatch --check-cfg=cfg(kani_dispatch) --check-cfg=cfg(test))" \
	  $(KANI) -Z stubbing -Z unstable-options --target-dir _build/kani/action-seal \
	    --harness seal_action_observes_the_exact_staged_plaintext_and_queue \
	    --harness retirement_action_reports_its_exact_close_result \
	    shell/verify/tls_credential_abi.rs --cbmc-args --symex-cache-dereferences --arrays-uf-always
	$(CARGO_KANI) -Z stubbing --manifest-path shell/Cargo.toml --target-dir _build/kani/linux-abi \
	  --bin secure-web-server --harness linux::abi_proof

verify-shell-dispatch:
	mkdir -p _build/kani/dispatch
	$(CARGO_KANI) -Z unstable-options --manifest-path shell/Cargo.toml --target-dir _build/kani/server-position \
	  --bin secure-web-server --harness server_loop::position_verification --output-format terse \
	  --cbmc-args --symex-cache-dereferences --arrays-uf-always
	ulimit -S -s 262144 && \
	  RUSTFLAGS="$(strip $(RUSTFLAGS) --edition=2021 --cfg=kani_dispatch --check-cfg=cfg(kani_dispatch) --check-cfg=cfg(test))" \
	  $(KANI) -Z stubbing -Z unstable-options --target-dir _build/kani/dispatch --no-assertion-reach-checks \
	    --harness flight_retry_retains_exact_bytes_for_the_writable_wake shell/verify/tls_credential_abi.rs \
	    --cbmc-args --symex-cache-dereferences

verify-shell-receipts:
	ulimit -S -s 262144 && \
	  RUSTFLAGS="$(strip $(RUSTFLAGS) --edition=2021 --cfg=kani_dispatch --check-cfg=cfg(kani_dispatch) --check-cfg=cfg(test))" \
	  $(KANI) -Z stubbing -Z unstable-options --target-dir _build/kani/server-receipts --no-assertion-reach-checks \
	    --harness "$(RECEIPT_HARNESS)" shell/verify/tls_credential_abi.rs \
	    --cbmc-args --symex-cache-dereferences --arrays-uf-always

verify-shell-table:
	$(KANI) --target-dir _build/kani/poll-table shell/verify/connection_table.rs

verify-shell-startup:
	$(CARGO_KANI) --manifest-path shell/Cargo.toml --target-dir _build/kani/sandbox \
	  --bin secure-web-server --harness sandbox::policy_proof
	$(CARGO_KANI) --manifest-path shell/Cargo.toml --target-dir _build/kani/site \
	  --bin secure-web-server --exact \
	  --harness site::loader_proof::append_extends_the_tiled_snapshot \
	  --harness site::loader_proof::entry_words_are_exact_and_bounded \
	  --harness site::loader_proof::table_length_fits_http_abi_after_each_append \
	  --harness site::loader_proof::walk_reports_ordered_directory_observations \
	  --harness site::loader_proof::admissible_segments_are_routable \
	  --harness site::loader_proof::one_byte_admissibility_is_exact \
	  --harness site::loader_proof::walk_reports_the_snapshot_files \
	  --harness site::loader_proof::walk_propagates_the_first_fault \
	  --harness site::loader_proof::segment_end_respects_key_capacity \
	  --harness site::loader_proof::walk_respects_depth_limit

verify-aes-backend:
	mkdir -p _build/aes-backend
	$(GOTO_CC) -std=gnu11 -I csrc/hacl -I csrc/krml \
	  test/verify_aes_backend.c csrc/hacl/EverCrypt_AEAD.c -o _build/aes-backend/dispatch.goto
	$(CBMC) _build/aes-backend/dispatch.goto --unwind 2 --unwinding-assertions
	$(GOTO_CC) -std=gnu11 -I csrc/hacl -I csrc/krml \
	  test/verify_aes_initialization.c $(AUTO_CONFIG_SRC) -o _build/aes-backend/initialize.goto
	$(CBMC) _build/aes-backend/initialize.goto --unwind 2 --unwinding-assertions

verify-aes-backend-deployment: verify-aes-backend
	$(MAKE) server server-static OUT=_build/aes-backend/server STATIC_OUT=_build/aes-backend/server-static
	LC_ALL=C python3 tools/check_aes_backend_link.py --readelf "$(READELF)" --objdump "$(OBJDUMP)" \
	  _build/aes-backend/server _build/aes-backend/server-static

c:
	rm -rf _build/c && mkdir -p _build/c
	$(KRML) -fstar tools/fstar-krml.sh -I src -tmpdir _build/c \
	  -bundle 'Http.Server=Http.Server,Http.Parse,Http.Core,Http.Spec' \
	  -bundle 'Site.Key=Site.Key' -bundle 'Site.Pack=Site.Pack' \
	  -bundle 'Tls.Conn=Tls.Conn,Tls.Server,Tls.Flight,Tls.Kdf,Tls.State,Tls.Crypto,Tls.Hello,Tls.Util' \
	  -bundle 'Tls.PqcConn=Tls.PqcConn,Tls.PqcServer' -bundle 'Tls.ReceiveAbi=Tls.ReceiveAbi' -bundle Rust.MlKem768 \
	  -bundle 'Tls.Credentials=Tls.Credentials' -bundle Tls.ChValid -bundle Hacl.Hash.SHA2 -bundle Hacl.HMAC -bundle Hacl.HKDF -bundle Hacl.Curve25519_51 \
	  -bundle Hacl.AEAD_Chacha20Poly1305 -bundle Hacl.P256 -bundle EverCrypt.AEAD -skip-compilation -warn-error -1..27 \
	  $(FST_SOURCES) $(FST_PQC_SOURCES) > _build/krml.log 2>&1 || { cat _build/krml.log; exit 1; }
	@for source in _build/c/Http_Server.c _build/c/Site_Key.c _build/c/Site_Pack.c _build/c/Tls_Credentials.c _build/c/Tls_Conn.c $(PQC_SRC); do test -f "$$source" || exit 1; done
	@# warnings are fatal only for OUR code (ghost HACL* spec modules trigger benign ones before being dropped)
	@! grep -E '^Warning [0-9]+: .*(Tls\.(Util|Credentials|Crypto|Hello|State|Kdf|Flight|Server|Conn|Pqc|ReceiveAbi)|Http\.(Core|Parse|Server)|Site\.(Key|Pack)|Rust\.MlKem768|Hacl\.(Hash|HMAC|HKDF|Curve|AEAD|P256)|EverCrypt)' _build/krml.log
	@# HACL* is linked from the vendored upstream C: replace krml's generated stub headers with forwarders
	rm -f _build/c/internal/Hacl_*.h; mkdir -p _build/c/internal
	@for h in Hacl_P256 Hacl_Hash_SHA2 Hacl_HMAC Hacl_HKDF Hacl_Curve25519_51 Hacl_AEAD_Chacha20Poly1305; do echo "#include <$$h.h>" > _build/c/internal/$$h.h; done

native: c
	rm -rf _build/native && mkdir -p _build/native
	cd _build/native && $(CC) $(CFLAGS) $(TRACE_DEBUG) $(addprefix -I$(CURDIR)/,$(CORE_INCLUDE_DIRS)) \
	  -c $(abspath $(filter-out $(AUTO_CONFIG_SRC),$(CORE_SRC)) $(PQC_SRC))
	@# Allow the linker to discard the unused feature disablers in the deployment.
	cd _build/native && $(CC) $(CFLAGS) $(TRACE_DEBUG) $(addprefix -I$(CURDIR)/,$(CORE_INCLUDE_DIRS)) \
	  -ffunction-sections -c $(abspath $(AUTO_CONFIG_SRC))
	$(AR) rcs _build/native/libsws_core.a _build/native/*.o

server: native
	$(CARGO) rustc --locked --release --manifest-path shell/Cargo.toml --target-dir _build/rust -- $(RUST_LINK)
	cp _build/rust/release/secure-web-server $(OUT)

# fully static PIE (no dynamic loader/libc search, smaller attack surface); recommended for deployment
server-static: native
	$(CARGO) rustc --locked --release --manifest-path shell/Cargo.toml --target-dir _build/rust-static -- \
	  -C target-feature=+crt-static $(RUST_LINK)
	cp _build/rust-static/release/secure-web-server $(STATIC_OUT)

# native hybrid interoperability on both release binaries
test-pqc: server server-static
	BIN="$(OUT)" test/pqc-native.sh
	BIN="$(STATIC_OUT)" test/pqc-native.sh

# differential testing: the same runtime suites across optimization levels and C sanitizers
test-matrix:
	@mkdir -p _build
	@for o in -O0 -O1 -O2 -O3 -Os; do echo "=== $$o"; \
	  $(MAKE) -s server OPT=$$o OUT=_build/server$$o > _build/matrix-build.log 2>&1 || { cat _build/matrix-build.log; exit 1; }; \
	  BIN=_build/server$$o test/run.sh > _build/matrix-test.log 2>&1 || { cat _build/matrix-test.log; exit 1; }; \
	  tail -1 _build/matrix-test.log; \
	  BIN=_build/server$$o test/pqc-native.sh || exit 1; done
	@echo "=== Static release"; $(MAKE) -s server-static > _build/matrix-build.log 2>&1 || { cat _build/matrix-build.log; exit 1; }
	BIN="$(STATIC_OUT)" test/pqc-native.sh
	@echo "=== ASan+UBSan -O1"; $(MAKE) -s server OPT="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined" \
	  RUST_LIBS="-l dylib=asan -l dylib=ubsan" OUT=_build/server-asan > _build/matrix-build.log 2>&1 || { cat _build/matrix-build.log; exit 1; }; \
	  ASAN_OPTIONS=detect_leaks=0 BIN=_build/server-asan test/run.sh > _build/matrix-test.log 2>&1 || { cat _build/matrix-test.log; exit 1; }; \
	  tail -1 _build/matrix-test.log
	ASAN_OPTIONS=detect_leaks=0 BIN=_build/server-asan test/pqc-native.sh

# in-process fuzzing of the extracted entry points under ASan+UBSan
fuzz: c
	$(CC) -std=gnu11 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined -Wno-parentheses $(addprefix -I,$(CORE_INCLUDE_DIRS)) \
	  -o _build/fuzz test/fuzz_inproc.c $(CORE_SRC) -fsanitize=address,undefined
	ASAN_OPTIONS=detect_leaks=0 _build/fuzz $(or $(ITERS),400000)

timing: server
	$(CC) -std=gnu11 -O2 -Wall -Wextra $(addprefix -I,$(CORE_INCLUDE_DIRS)) \
	  -o _build/timing test/timing.c _build/native/libsws_core.a -lm
	@$(OBJDUMP) -d --disassemble=Tls_Util_ct_eq "$(OUT)" > _build/timing-server.disasm
	@$(OBJDUMP) -d --disassemble=Tls_Util_ct_eq _build/timing > _build/timing-harness.disasm
	@for variant in server harness; do \
	  awk -F '\t' '/^[[:space:]]*[[:xdigit:]]+:/ {gsub(/[[:space:]]/, "", $$2); print $$2}' \
	    "_build/timing-$$variant.disasm" > "_build/timing-$$variant.bytes"; \
	done
	test -s _build/timing-server.bytes && cmp _build/timing-server.bytes _build/timing-harness.bytes
	$(if $(TIMING_CPU),taskset -c $(TIMING_CPU)) _build/timing $(or $(SAMPLES),500000)

ct-trace: native
	$(CC) -std=gnu11 -O2 -g -Wall -Wextra $(addprefix -I,$(CORE_INCLUDE_DIRS)) \
	  -Wl,--wrap=Hacl_P256_ecdsa_sign_p256_sha2 -o _build/ct-trace test/ct_trace.c _build/native/libsws_core.a
	@status=0; $(VALGRIND) --tool=memcheck --quiet --error-exitcode=99 _build/ct-trace control \
	  > _build/ct-trace-control.log 2>&1 || status=$$?; \
	  if [ "$$status" -ne 99 ] || ! grep -q 'Conditional jump or move depends' _build/ct-trace-control.log; then \
	    cat _build/ct-trace-control.log; exit 1; \
	  fi
	$(VALGRIND) --tool=memcheck --track-origins=yes --xml=yes --xml-file=_build/ct-trace.xml _build/ct-trace
	python3 test/check_ct_trace.py _build/ct-trace.xml

clean:
	rm -rf _build
