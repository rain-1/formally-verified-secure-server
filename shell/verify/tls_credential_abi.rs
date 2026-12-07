#![allow(dead_code)]

#[path = "../src/connection_events.rs"]
mod connection_events;
#[path = "../src/credential.rs"]
mod credential;
#[path = "../src/socket_io.rs"]
mod socket_io;
#[path = "../src/tls_input.rs"]
mod tls_input;

#[cfg(kani_dispatch)]
use deployed::{self as core, connection};

mod linux {
    pub fn fill_random(_bytes: &mut [u8]) -> std::io::Result<()> {
        Ok(())
    }
}

mod site {
    pub struct Site<'a> {
        pub entries: &'a [u32],
        pub blob: &'a [u8],
    }

    impl Site<'_> {
        pub fn as_parts(&self) -> (&[u32], &[u8]) {
            (self.entries, self.blob)
        }
    }
}

mod deployed {
    include!("../src/core.rs");

    use std::ptr;

    fn assert_native_input_report(
        actual: Option<NativeInputReport>,
        expected: Option<NativeInputReport>,
    ) {
        match (actual, expected) {
            (None, None) => (),
            (Some(actual), Some(expected)) => {
                assert_eq!(actual.kind, expected.kind);
                assert_eq!(actual.wire_len, expected.wire_len);
                assert_eq!(actual.app_capacity, expected.app_capacity);
                let [consumed, output, app, status] = actual.words;
                let [want_consumed, want_output, want_app, want_status] = expected.words;
                assert_eq!(consumed, want_consumed);
                assert_eq!(output, want_output);
                assert_eq!(app, want_app);
                assert_eq!(status, want_status);
            }
            _ => panic!("native input call presence differs from the modeled call"),
        }
    }

    #[cfg(kani_dispatch)]
    pub(crate) mod connection {
        include!("../src/connection.rs");

        mod snapshot_proof {
            include!("tls_snapshot.rs");
        }

        mod retry_proof {
            include!("tls_retry.rs");
        }

        mod receive_proof {
            include!("tls_receive.rs");
        }

        mod parse_proof {
            include!("http_parse_action.rs");
        }

        mod response_proof {
            include!("tls_response_action.rs");
        }
    }

    #[cfg(kani_dispatch)]
    mod dispatch {
        include!("tls_dispatch.rs");
    }

    #[cfg(kani_dispatch)]
    mod server_loop {
        include!("../src/server_loop.rs");

        mod receipt_proof {
            include!("server_receipts.rs");
        }
    }

    #[derive(Clone, Copy)]
    struct CredentialCase {
        chain: *const u8,
        length: usize,
        key: *const u8,
        point: Option<(usize, usize)>,
        matches: bool,
        aes: bool,
    }

    // A harness is single-threaded. The saved pointers name the live inputs
    // of the production operations being checked.
    static mut CREDENTIAL: CredentialCase = CredentialCase {
        chain: ptr::null(),
        length: 0,
        key: ptr::null(),
        point: None,
        matches: false,
        aes: false,
    };
    static mut PARSES: u8 = 0;
    static mut KEY_CHECKS: u8 = 0;
    static mut INIT_CALLS: u8 = 0;
    static mut CORE_CALLS: u8 = 0;
    static mut INPUT_LENGTHS: (usize, usize) = (0, 0);
    static mut BACKEND_INITIALIZED: bool = false;
    static mut BACKEND_FLAGS: [bool; 5] = [false; 5];

    #[derive(Clone, Copy)]
    struct HandshakeInput {
        wire: *const u8,
        app: *const u8,
        output: *const u8,
        probe: usize,
        marker: u8,
        phase: u8,
        next_phase: u8,
        consumed: u32,
        emitted: u32,
        status: u32,
    }

    static mut HANDSHAKE_INPUT: Option<HandshakeInput> = None;

    #[derive(Clone, Copy)]
    struct HybridHandoff {
        state: *const u8,
        transcript: *const u8,
        state_at: usize,
        transcript_at: usize,
        state_byte: u8,
        transcript_byte: u8,
    }

    static mut HYBRID_HANDOFF: Option<HybridHandoff> = None;

    #[derive(Clone, Copy)]
    struct ApplicationInput {
        state: *const u8,
        transcript: *const u8,
        wire: *const u8,
        app: *const u8,
        output: *const u8,
        words: [u32; 4],
        sample: usize,
        plaintext_byte: u8,
        alert_byte: u8,
        close_byte: u8,
        close_len: u32,
    }

    static mut APPLICATION_INPUT: Option<ApplicationInput> = None;
    static mut ENTROPY_CALLS: u8 = 0;
    static mut ENTROPY_LENGTH: usize = 96;
    static mut ENTROPY_FAILURE: bool = false;
    static mut ENTROPY_PROBE: (usize, u8) = (0, 0);
    static mut ENTROPY_BUFFER: *const u8 = ptr::null();

    #[derive(Clone, Copy)]
    struct OutputCase {
        state: *const u8,
        plain: *const u8,
        length: usize,
        wire: *const u8,
        sealed: u32,
        closed: u32,
    }

    static mut OUTPUT: OutputCase = OutputCase {
        state: ptr::null(),
        plain: ptr::null(),
        length: 0,
        wire: ptr::null(),
        sealed: 0,
        closed: 0,
    };
    static mut SEAL_CALLS: u8 = 0;
    static mut CLOSE_CALLS: u8 = 0;

    #[derive(Clone, Copy)]
    struct HttpCall {
        request: (*const u8, usize),
        entries: (*const u32, usize),
        blob: (*const u8, usize),
        header: *const u8,
        probe: usize,
        marker: u8,
        words: [u32; 10],
    }

    static mut HTTP_CALL: Option<HttpCall> = None;
    static mut HTTP_CALLED: bool = false;

    fn model_leaf_point(chain: &[u8]) -> Option<&[u8]> {
        let expected = unsafe {
            PARSES += 1;
            CREDENTIAL
        };
        assert!(ptr::eq(chain.as_ptr(), expected.chain));
        assert_eq!(chain.len(), expected.length);
        expected
            .point
            .map(|(offset, len)| &chain[offset..offset + len])
    }

    // Arbitrary offsets let one check cover every byte in both nonempty spans.
    unsafe fn check_live_disjoint(a: *const u8, a_len: usize, b: *const u8, b_len: usize) {
        assert!(a_len > 0 && b_len > 0);
        let a_index: usize = kani::any();
        let b_index: usize = kani::any();
        kani::assume(a_index < a_len && b_index < b_len);
        let a = a.add(a_index);
        let b = b.add(b_index);
        let _ = a.read_volatile();
        let _ = b.read_volatile();
        assert!(!ptr::eq(a, b));
    }

    unsafe fn check_span_pairs<const N: usize>(spans: [(*const u8, usize); N]) {
        let i: usize = kani::any();
        let j: usize = kani::any();
        kani::assume(i < N && j < N && i != j);
        let (a, a_len) = spans[i];
        let (b, b_len) = spans[j];
        if a_len != 0 && b_len != 0 {
            check_live_disjoint(a, a_len, b, b_len);
        }
    }

    unsafe extern "C" fn model_http_handle(
        request: *const u8,
        length: u32,
        entries: *const u32,
        count: u32,
        blob: *const u8,
        blob_len: u32,
        header: *mut u8,
        result: *mut u32,
    ) {
        HTTP_CALLED = true;
        let expected = HTTP_CALL.unwrap();
        assert!(ptr::eq(request, expected.request.0));
        assert_eq!(length as usize, expected.request.1);
        assert!(ptr::eq(entries, expected.entries.0));
        assert_eq!(count as usize * 4, expected.entries.1);
        assert!(ptr::eq(blob, expected.blob.0));
        assert_eq!(blob_len as usize, expected.blob.1);
        assert!(ptr::eq(header, expected.header));
        check_span_pairs([
            (request, length as usize),
            (entries.cast(), count as usize * size_of::<[u32; 4]>()),
            (blob, blob_len as usize),
            (header, HEADER_CAP),
            (result.cast(), size_of::<[u32; 10]>()),
        ]);
        header.add(expected.probe).write(expected.marker);
        result.copy_from_nonoverlapping(expected.words.as_ptr(), expected.words.len());
    }

    fn assert_http_call_report(report: NativeHttpReport, call: HttpCall) {
        assert_eq!(report.request_len as usize, call.request.1);
        assert_eq!(report.entry_count as usize * 4, call.entries.1);
        assert_eq!(report.blob_len as usize, call.blob.1);
        let word: usize = kani::any();
        kani::assume(word < call.words.len());
        assert_eq!(report.words[word], call.words[word]);
    }

    #[kani::proof]
    #[kani::stub(Http_Server_handle, model_http_handle)]
    fn http_parse_to_reply_selects_the_reported_slices() {
        let request = [0; REQUEST_CAP];
        let entries = [0; 8];
        let blob = [0; 64];
        let mut header = [0; HEADER_CAP];
        let request_len: usize = kani::any();
        let table_len: usize = kani::any();
        let blob_len: usize = kani::any();
        let probe: usize = kani::any();
        kani::assume(request_len <= request.len() && blob_len <= blob.len());
        kani::assume(table_len <= entries.len() && table_len % 4 == 0);
        kani::assume(probe < header.len());
        let site = Site {
            entries: &entries[..table_len],
            blob: &blob[..blob_len],
        };
        let words: [u32; 10] = kani::any();
        let marker: u8 = kani::any();
        unsafe {
            HTTP_CALL = Some(HttpCall {
                request: (request.as_ptr(), request_len),
                entries: (entries.as_ptr(), table_len),
                blob: (blob.as_ptr(), blob_len),
                header: header.as_ptr(),
                probe,
                marker,
                words,
            });
        }
        let mut parse_pending = true;
        let mut native = None;
        let parsed = crate::socket_io::parse_request_step(
            &request,
            request_len,
            &mut parse_pending,
            |input| self::request(input, &site, &mut header, &mut native),
        );
        assert!(!parse_pending);
        assert!(unsafe { HTTP_CALLED });
        assert_http_call_report(native.unwrap(), unsafe { HTTP_CALL.unwrap() });
        let [status, consumed, head, start, length, close, ..] = words;
        let (used, head, start, len) = (
            consumed as usize,
            head as usize,
            start as usize,
            length as usize,
        );
        let end = start as u64 + len as u64;
        if status == 0 {
            if request_len < REQUEST_CAP {
                assert!(matches!(parsed, Ok(None)));
            } else {
                assert!(matches!(
                    parsed,
                    Err(crate::socket_io::ParseFailure::IncompleteAtCapacity)
                ));
            }
        } else if status == 1
            && 0 < used
            && used <= request_len
            && head <= HEADER_CAP
            && end <= blob_len as u64
        {
            let Ok(Some(reply)) = parsed else {
                panic!("the native report is in bounds");
            };
            assert_eq!(reply.consumed, used);
            assert_eq!(reply.header_len, head);
            assert_eq!(reply.body, start..end as usize);
            assert_eq!(reply.close, close != 0);
            let sent: usize = kani::any();
            let remaining = reply.remaining(&header, site.blob, sent);
            if sent > head + len {
                assert!(matches!(remaining, Err(err) if err.kind() == io::ErrorKind::InvalidData));
            } else {
                let header_sent = sent.min(head);
                let body_sent = sent - header_sent;
                let Ok((header_tail, body_tail)) = remaining else {
                    panic!("the cursor is in bounds");
                };
                assert!(ptr::eq(header_tail, &header[header_sent..head]));
                assert!(ptr::eq(body_tail, &blob[start + body_sent..end as usize]));
                assert_eq!(header_tail.len() + body_tail.len(), head + len - sent);
                if header_sent <= probe && probe < head {
                    assert_eq!(header_tail[probe - header_sent], marker);
                }
            }
        } else {
            assert!(
                matches!(parsed, Err(crate::socket_io::ParseFailure::Parser(err))
                if err.kind() == io::ErrorKind::InvalidData)
            );
        }
    }

    unsafe extern "C" fn model_key_check(key: *const u8, point: *const u8, len: u32) -> bool {
        KEY_CHECKS += 1;
        let expected = CREDENTIAL;
        let (offset, length) = expected.point.unwrap();
        assert!(ptr::eq(key, expected.key));
        assert!(ptr::eq(point, expected.chain.add(offset)));
        assert_eq!(len as usize, length);
        check_live_disjoint(key, 32, point, length);
        expected.matches
    }

    fn model_backend() -> bool {
        unsafe { CREDENTIAL.aes }
    }

    unsafe extern "C" fn model_backend_init() {
        assert!(!BACKEND_INITIALIZED);
        BACKEND_INITIALIZED = true;
    }

    fn backend_feature(index: usize) -> bool {
        unsafe {
            assert!(BACKEND_INITIALIZED);
            BACKEND_FLAGS[index]
        }
    }

    unsafe extern "C" fn model_has_aesni() -> bool {
        backend_feature(0)
    }

    unsafe extern "C" fn model_has_pclmulqdq() -> bool {
        backend_feature(1)
    }

    unsafe extern "C" fn model_has_sse() -> bool {
        backend_feature(2)
    }

    unsafe extern "C" fn model_has_avx() -> bool {
        backend_feature(3)
    }

    unsafe extern "C" fn model_has_movbe() -> bool {
        backend_feature(4)
    }

    unsafe extern "C" fn model_wipe(dst: *mut u8, len: u64) {
        // Model the write frame of the memory wipe.
        dst.write_bytes(0, len as usize);
    }

    unsafe extern "C" fn model_init(state: *mut u8, aes: u8) {
        INIT_CALLS += 1;
        assert_eq!(aes, u8::from(CREDENTIAL.aes));
        state.write_bytes(0, STATE_LEN);
        // Tls.Conn.init zeroes every byte except the capability at Tls.State.o_aesok.
        state.add(246).write(aes);
    }

    fn model_fill_random(bytes: &mut [u8]) -> io::Result<()> {
        assert_eq!(bytes.len(), unsafe { ENTROPY_LENGTH });
        unsafe {
            ENTROPY_CALLS += 1;
            if ENTROPY_FAILURE {
                return Err(io::ErrorKind::Other.into());
            }
            let (index, byte) = ENTROPY_PROBE;
            bytes[index] = byte;
            ENTROPY_BUFFER = bytes.as_ptr();
        }
        Ok(())
    }

    // Use the checked count contract of Record::consume in this handoff
    // harness. The destination bytes are covered by the compaction harness.
    fn model_consume_counts(record: &Record, pending: &mut [u8], request_len: &mut usize) -> usize {
        *request_len += record.app;
        pending.len() - record.consumed
    }

    unsafe extern "C" fn model_input(
        state: *mut u8,
        transcript: *mut u8,
        chain: *const u8,
        len: u32,
        key: *const u8,
        random: *const u8,
        input: *const u8,
        input_len: u32,
        out: *mut u8,
        app: *mut u8,
        cap: u32,
        result: *mut u32,
    ) {
        CORE_CALLS += 1;
        let expected = CREDENTIAL;
        let key_checks = KEY_CHECKS;
        assert_eq!(key_checks, 1);
        assert!(expected.matches);
        assert!(ptr::eq(chain, expected.chain));
        assert_eq!(len as usize, expected.length);
        assert!(ptr::eq(key, expected.key));
        let input_lengths = INPUT_LENGTHS;
        assert_eq!((input_len as usize, cap as usize), input_lengths);

        if let Some(handshake) = HANDSHAKE_INPUT {
            assert!(ptr::eq(input, handshake.wire));
            assert!(ptr::eq(app, handshake.app));
            assert!(ptr::eq(out, handshake.output));
            assert_eq!(state.read(), handshake.phase);
            if let Some(handoff) = HYBRID_HANDOFF {
                assert_eq!(handshake.phase, 1);
                assert!(ptr::eq(state, handoff.state));
                assert!(ptr::eq(transcript, handoff.transcript));
                assert_eq!(state.add(handoff.state_at).read(), handoff.state_byte);
                assert_eq!(transcript.add(handoff.transcript_at).read(), handoff.transcript_byte);
            }
            if handshake.probe < input_len as usize {
                assert_eq!(input.add(handshake.probe).read(), handshake.marker);
            }
            let (index, byte) = ENTROPY_PROBE;
            if handshake.phase == 0 {
                assert!(ptr::eq(random, ENTROPY_BUFFER));
                assert_eq!(random.add(index).read(), byte);
            } else {
                assert_eq!(random.add(index).read(), 0);
            }
            state.write(handshake.next_phase);
            result.write(handshake.consumed);
            result.add(1).write(handshake.emitted);
            result.add(2).write(0);
            result.add(3).write(handshake.status);
        } else {
            check_span_pairs([
                (state.cast_const(), STATE_LEN),
                (transcript.cast_const(), TRANSCRIPT_LEN),
                (chain, len as usize),
                (key, 32),
                (random, 96),
                (input, input_len as usize),
                (out.cast_const(), RECORD_OUTPUT_CAP),
                (app.cast_const(), cap as usize),
                (result.cast::<u8>().cast_const(), size_of::<[u32; 4]>()),
            ]);
            let phase: u8 = kani::any();
            kani::assume(phase <= 2);
            state.write(phase);
            result.write_bytes(0, 4);
        }
    }

    unsafe extern "C" fn model_hybrid_hello(
        state: *mut u8,
        transcript: *mut u8,
        chain: *const u8,
        len: u32,
        key: *const u8,
        random: *const u8,
        input: *const u8,
        input_len: u32,
        out: *mut u8,
        result: *mut u32,
    ) {
        CORE_CALLS += 1;
        let cut = HANDSHAKE_INPUT.unwrap();
        let expected = CREDENTIAL;
        let lengths = INPUT_LENGTHS;
        let (index, byte) = ENTROPY_PROBE;
        assert!(ptr::eq(chain, expected.chain) && ptr::eq(key, expected.key));
        assert_eq!(len as usize, expected.length);
        assert_eq!(input_len as usize, lengths.0);
        assert!(ptr::eq(input, cut.wire) && ptr::eq(out, cut.output));
        assert_eq!(state.read(), 0);
        assert!(ptr::eq(random, ENTROPY_BUFFER));
        assert_eq!(random.add(index).read(), byte);
        check_span_pairs([
            (state.cast_const(), STATE_LEN),
            (transcript.cast_const(), TRANSCRIPT_LEN),
            (chain, len as usize),
            (key, 32),
            (random, 128),
            (input, input_len as usize),
            (out.cast_const(), RECORD_OUTPUT_CAP),
            (result.cast::<u8>().cast_const(), size_of::<[u32; 4]>()),
        ]);
        if let Some(handoff) = HYBRID_HANDOFF {
            assert!(ptr::eq(state, handoff.state));
            assert!(ptr::eq(transcript, handoff.transcript));
            state.add(handoff.state_at).write(handoff.state_byte);
            transcript.add(handoff.transcript_at).write(handoff.transcript_byte);
        }
        state.write(cut.next_phase);
        result.write(cut.consumed);
        result.add(1).write(cut.emitted);
        result.add(2).write(0);
        result.add(3).write(cut.status);
    }

    #[kani::proof]
    #[kani::unwind(12)]
    #[kani::stub(crate::credential::leaf_p256_point, model_leaf_point)]
    #[kani::stub(crate::linux::fill_random, model_fill_random)]
    #[kani::stub(Tls_Credentials_matches, model_key_check)]
    #[kani::stub(aes_backend_available, model_backend)]
    #[kani::stub(Tls_Conn_init, model_init)]
    #[kani::stub(Tls_ReceiveAbi_input_hello, model_hybrid_hello)]
    #[kani::stub(Tls_ReceiveAbi_input, model_input)]
    #[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
    fn hybrid_hello_hands_off_all_128_random_bytes_and_checked_spans() {
        let chain = vec![0; 33];
        let key = Box::new(Secret([0; 32]));
        unsafe {
            CREDENTIAL = CredentialCase {
                chain: chain.as_ptr(),
                length: chain.len(),
                key: key.0.as_ptr(),
                point: Some((0, 33)),
                matches: true,
                aes: kani::any(),
            };
        }
        let mut credentials = Credentials::new(chain, key).unwrap();
        credentials.require_hybrid();
        let input = [0; crate::tls_input::RECORD_INPUT_CAP];
        let input_len = kani::any::<usize>();
        let index = kani::any::<usize>();
        kani::assume(input_len > 0 && input_len <= input.len() && index < 128);
        let mut out = [0; RECORD_OUTPUT_CAP];
        let mut app = [42; 1];
        let mut state = TlsState::new(&credentials);
        let incomplete: bool = kani::any();
        let (consumed, emitted, next_phase) = if incomplete {
            (0, 0, 0)
        } else {
            (input_len as u32, 12, 1)
        };
        unsafe {
            if !incomplete {
                HYBRID_HANDOFF = Some(HybridHandoff {
                    state: state.state.0.as_ptr(),
                    transcript: state.transcript.as_ptr(),
                    state_at: kani::any_where(|&at| 0 < at && at < STATE_LEN),
                    transcript_at: kani::any_where(|&at| at < TRANSCRIPT_LEN),
                    state_byte: kani::any(),
                    transcript_byte: kani::any(),
                });
            }
            INPUT_LENGTHS = (input_len, app.len());
            ENTROPY_LENGTH = 128;
            ENTROPY_PROBE = (index, kani::any());
            HANDSHAKE_INPUT = Some(HandshakeInput {
                wire: input.as_ptr(), app: app.as_ptr(), output: out.as_ptr(),
                probe: 0, marker: 0, phase: 0, next_phase,
                consumed, emitted, status: 0,
            });
        }
        let mut native = None;
        let record = state.input(&input[..input_len], &mut out, &mut app, &mut native).unwrap();
        assert_eq!(record.consumed, consumed as usize);
        assert_eq!(record.output, emitted as usize);
        assert_eq!(record.app, 0);
        assert_eq!(app, [42]);
        assert_eq!(state.phase(), next_phase);
        assert!(state.receive_gate_open());
        assert_native_input_report(
            native,
            Some(NativeInputReport {
                kind: NativeInputKind::HybridHello,
                wire_len: input_len,
                app_capacity: app.len(),
                words: [consumed, emitted, 0, 0],
            }),
        );
        assert_eq!(unsafe { ENTROPY_CALLS }, 1);
        assert_eq!(unsafe { CORE_CALLS }, 1);
        if incomplete {
            return;
        }

        // A modeled Finished consumes the original native state and transcript.
        let finished_len: usize = kani::any_where(|&len| (58..=16645).contains(&len));
        unsafe {
            INPUT_LENGTHS = (finished_len, app.len());
            ENTROPY_PROBE = (kani::any_where(|&at| at < 96), 0);
            HANDSHAKE_INPUT = Some(HandshakeInput {
                wire: input.as_ptr(),
                app: app.as_ptr(),
                output: out.as_ptr(),
                probe: 0,
                marker: 0,
                phase: 1,
                next_phase: 2,
                consumed: finished_len as u32,
                emitted: 0,
                status: 0,
            });
        }
        let record = state
            .input(&input[..finished_len], &mut out, &mut app, &mut native)
            .unwrap();
        assert_eq!((record.consumed, record.output, record.app), (finished_len, 0, 0));
        assert_native_input_report(
            native,
            Some(NativeInputReport {
                kind: NativeInputKind::Records,
                wire_len: finished_len,
                app_capacity: app.len(),
                words: [finished_len as u32, 0, 0, 0],
            }),
        );
        assert_eq!(app, [42]);
        assert_eq!(state.phase(), 2);
        assert_eq!(unsafe { ENTROPY_CALLS }, 1);
        assert_eq!(unsafe { CORE_CALLS }, 2);
    }

    unsafe extern "C" fn model_seal(
        state: *mut u8,
        plain: *const u8,
        len: u32,
        out: *mut u8,
    ) -> u32 {
        SEAL_CALLS += 1;
        let expected = OUTPUT;
        let len = len as usize;
        assert!(len <= MAX_PLAINTEXT);
        assert_eq!(len, expected.length);
        assert!(ptr::eq(state, expected.state));
        assert!(ptr::eq(plain, expected.plain) && ptr::eq(out, expected.wire));
        assert!(len + 22 <= RECORD_OUTPUT_CAP);
        check_span_pairs([
            (state.cast_const(), STATE_LEN),
            (plain, len),
            (out.cast_const(), RECORD_OUTPUT_CAP),
        ]);
        expected.sealed
    }

    unsafe extern "C" fn model_close(state: *mut u8, out: *mut u8) -> u32 {
        CLOSE_CALLS += 1;
        let expected = OUTPUT;
        assert!(ptr::eq(state, expected.state));
        assert!(ptr::eq(out, expected.wire));
        check_live_disjoint(state, STATE_LEN, out, RECORD_OUTPUT_CAP);
        expected.closed
    }

    unsafe extern "C" fn model_application_input(
        state: *mut u8,
        transcript: *mut u8,
        chain: *const u8,
        len: u32,
        key: *const u8,
        random: *const u8,
        input: *const u8,
        input_len: u32,
        out: *mut u8,
        app: *mut u8,
        cap: u32,
        result: *mut u32,
    ) {
        CORE_CALLS += 1;
        let expected = APPLICATION_INPUT.unwrap();
        let credential = CREDENTIAL;
        let lengths = INPUT_LENGTHS;
        assert!(ptr::eq(state, expected.state) && ptr::eq(transcript, expected.transcript));
        assert!(ptr::eq(chain, credential.chain) && ptr::eq(key, credential.key));
        assert_eq!(len as usize, credential.length);
        assert_eq!((input_len as usize, cap as usize), lengths);
        assert!(ptr::eq(input, expected.wire) && ptr::eq(app, expected.app));
        assert!(ptr::eq(out, expected.output));
        assert_eq!(state.read(), 2);
        let random_index: usize = kani::any();
        kani::assume(random_index < 96);
        assert_eq!(random.add(random_index).read(), 0);
        let [consumed, emitted, delivered, status] = expected.words;
        if expected.sample < delivered as usize {
            app.add(expected.sample).write(expected.plaintext_byte);
        }
        if expected.sample < emitted as usize {
            out.add(expected.sample).write(expected.alert_byte);
        }
        result.write(consumed);
        result.add(1).write(emitted);
        result.add(2).write(delivered);
        result.add(3).write(status);
    }

    unsafe extern "C" fn model_application_close(state: *mut u8, out: *mut u8) -> u32 {
        CLOSE_CALLS += 1;
        let expected = APPLICATION_INPUT.unwrap();
        assert_eq!(state.read(), 2);
        assert!(ptr::eq(state, expected.state) && ptr::eq(out, expected.output));
        if expected.sample < expected.close_len as usize {
            out.add(expected.sample).write(expected.close_byte);
        }
        expected.close_len
    }

    #[kani::proof]
    #[kani::unwind(8)]
    #[kani::stub(EverCrypt_AutoConfig2_init, model_backend_init)]
    #[kani::stub(EverCrypt_AutoConfig2_has_aesni, model_has_aesni)]
    #[kani::stub(EverCrypt_AutoConfig2_has_pclmulqdq, model_has_pclmulqdq)]
    #[kani::stub(EverCrypt_AutoConfig2_has_sse, model_has_sse)]
    #[kani::stub(EverCrypt_AutoConfig2_has_avx, model_has_avx)]
    #[kani::stub(EverCrypt_AutoConfig2_has_movbe, model_has_movbe)]
    fn aes_capability_caches_the_initialized_features() {
        let flags: [bool; 5] = kani::any();
        unsafe { BACKEND_FLAGS = flags };
        let expected = flags.iter().all(|&present| present);
        assert_eq!(aes_backend_available(), expected);
        assert!(unsafe { BACKEND_INITIALIZED });

        unsafe { BACKEND_FLAGS = kani::any() };
        assert_eq!(aes_backend_available(), expected);
    }

    #[kani::proof]
    #[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
    fn tls_observation_reads_the_credential_and_protected_suite() {
        let aes_enabled: bool = kani::any();
        let credentials = Credentials {
            chain: Vec::new(),
            key: Box::new(Secret([0; 32])),
            aes_ok: aes_enabled,
            hybrid_required: false,
        };
        let mut tls = TlsState {
            credentials: &credentials,
            state: Secret([0; STATE_LEN]),
            transcript: Box::new([0; TRANSCRIPT_LEN]),
            receive: Default::default(),
        };
        let phase: u8 = kani::any();
        let suite: u8 = kani::any();
        tls.state.0[0] = phase;
        tls.state.0[245] = suite;
        tls.state.0[246] = kani::any();
        assert_eq!(tls.aes_enabled(), aes_enabled);
        assert_eq!(tls.cipher_suite(), matches!(phase, 1 | 2).then_some(suite));
    }

    #[kani::proof]
    #[kani::unwind(8)]
    #[kani::stub(crate::credential::leaf_p256_point, model_leaf_point)]
    #[kani::stub(Tls_Credentials_matches, model_key_check)]
    #[kani::stub(EverCrypt_AutoConfig2_init, model_backend_init)]
    #[kani::stub(EverCrypt_AutoConfig2_has_aesni, model_has_aesni)]
    #[kani::stub(EverCrypt_AutoConfig2_has_pclmulqdq, model_has_pclmulqdq)]
    #[kani::stub(EverCrypt_AutoConfig2_has_sse, model_has_sse)]
    #[kani::stub(EverCrypt_AutoConfig2_has_avx, model_has_avx)]
    #[kani::stub(EverCrypt_AutoConfig2_has_movbe, model_has_movbe)]
    #[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
    #[kani::stub(Tls_Conn_init, model_init)]
    fn tls_constructor_preserves_credentials_and_initial_native_state() {
        let chain = vec![0; 33];
        let key = Box::new(Secret([0; 32]));
        let flags: [bool; 5] = kani::any();
        let aes = flags.iter().all(|&present| present);
        unsafe {
            BACKEND_FLAGS = flags;
            CREDENTIAL = CredentialCase {
                chain: chain.as_ptr(),
                length: chain.len(),
                key: key.0.as_ptr(),
                point: Some((0, 33)),
                matches: true,
                aes,
            };
        }
        let Ok(credentials) = Credentials::new(chain, key) else {
            panic!("the modeled startup accepted the credential");
        };
        assert!(unsafe { BACKEND_INITIALIZED });
        assert_eq!(credentials.aes_ok(), aes);
        let mut tls = TlsState::new(&credentials);
        assert_eq!(unsafe { INIT_CALLS }, 1);
        assert!(ptr::eq(tls.credentials, &credentials));
        assert_eq!(tls.phase(), 0);
        let state_index: usize = kani::any();
        let transcript_index: usize = kani::any();
        kani::assume(state_index < STATE_LEN && transcript_index < TRANSCRIPT_LEN);
        assert_eq!(
            tls.state.0[state_index],
            u8::from(state_index == 246 && aes)
        );
        assert_eq!(tls.transcript[transcript_index], 0);

        let mut called = false;
        let first = tls.receive.input(0, REQUEST_CAP, || {
            called = true;
            Ok([0; 4])
        });
        assert!(called && matches!(first, Ok(record) if record.consumed == 0));
    }

    #[kani::proof]
    #[kani::unwind(12)]
    #[kani::stub(crate::credential::leaf_p256_point, model_leaf_point)]
    #[kani::stub(Tls_Credentials_matches, model_key_check)]
    #[kani::stub(aes_backend_available, model_backend)]
    #[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
    #[kani::stub(Tls_Conn_init, model_init)]
    #[kani::stub(Tls_ReceiveAbi_seal_app, model_seal)]
    #[kani::stub(Tls_ReceiveAbi_close_notify, model_close)]
    fn output_wrappers_pass_exact_spans_and_check_reported_lengths() {
        let chain = vec![0; 33];
        let key = Box::new(Secret([0; 32]));
        unsafe {
            CREDENTIAL = CredentialCase {
                chain: chain.as_ptr(),
                length: chain.len(),
                key: key.0.as_ptr(),
                point: Some((0, 33)),
                matches: true,
                aes: kani::any(),
            };
        }
        let Ok(credentials) = Credentials::new(chain, key) else {
            panic!("the modeled startup accepted the credential");
        };
        let mut state = TlsState::new(&credentials);
        let mut wire = [0; RECORD_OUTPUT_CAP];
        let plain = [0; MAX_PLAINTEXT + 1];
        let len: usize = kani::any();
        kani::assume(len <= plain.len());
        let sealed: u32 = kani::any();
        let closed: u32 = kani::any();
        let phase: u8 = kani::any();
        kani::assume(phase <= 2);
        state.state.0[0] = phase;
        unsafe {
            OUTPUT = OutputCase {
                state: state.state.0.as_ptr(),
                plain: plain.as_ptr(),
                length: len,
                wire: wire.as_ptr(),
                sealed,
                closed,
            };
        }

        let mut seal_word = Some(123);
        let record = state.seal(&plain[..len], &mut wire, &mut seal_word);
        assert_eq!(seal_word, (len <= MAX_PLAINTEXT).then_some(sealed));
        assert_eq!(unsafe { SEAL_CALLS }, u8::from(len <= MAX_PLAINTEXT));
        if len <= MAX_PLAINTEXT && sealed as usize == len + 22 {
            assert!(matches!(record, Ok(n) if n == len + 22));
        } else if len <= MAX_PLAINTEXT && sealed == 0 {
            assert!(
                matches!(record, Err(error) if error.kind() == io::ErrorKind::ConnectionAborted)
            );
        } else {
            assert!(matches!(record, Err(error) if error.kind() == io::ErrorKind::InvalidData));
        }
        let mut close_word = None;
        let alert = state.close(&mut wire, &mut close_word);
        assert_eq!(close_word, Some(closed));
        assert_eq!(unsafe { CLOSE_CALLS }, 1);
        let valid_close = if phase == 0 {
            closed == 7
        } else {
            matches!(closed, 0 | 24)
        };
        if valid_close {
            assert!(matches!(alert, Ok(n) if n == closed as usize));
        } else {
            assert!(matches!(alert, Err(error) if error.kind() == io::ErrorKind::InvalidData));
        }
    }

    #[kani::proof]
    #[kani::stub(crate::credential::leaf_p256_point, model_leaf_point)]
    #[kani::stub(Tls_Credentials_matches, model_key_check)]
    #[kani::stub(aes_backend_available, model_backend)]
    #[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
    #[kani::stub(Tls_Conn_init, model_init)]
    #[kani::stub(Tls_ReceiveAbi_input, model_input)]
    fn startup_and_tls_use_the_same_credential() {
        let length: usize = kani::any();
        kani::assume(length <= MAX_CHAIN + 1);
        let mut chain = vec![0; MAX_CHAIN + 1];
        chain.truncate(length);
        let key = Box::new(Secret(kani::any::<[u8; 32]>()));
        let size_ok = length != 0 && length <= MAX_CHAIN;
        let point = if size_ok && kani::any() {
            let point_len = if kani::any() { 33 } else { 65 };
            let offset: usize = kani::any();
            kani::assume(offset <= length && point_len <= length - offset);
            Some((offset, point_len))
        } else {
            None
        };
        let matches = kani::any();
        let aes = kani::any();
        unsafe {
            CREDENTIAL = CredentialCase {
                chain: chain.as_ptr(),
                length,
                key: key.0.as_ptr(),
                point,
                matches,
                aes,
            };
        }
        let credentials = Credentials::new(chain, key);
        assert_eq!(unsafe { PARSES }, u8::from(size_ok));
        assert_eq!(unsafe { KEY_CHECKS }, u8::from(point.is_some()));
        assert_eq!(credentials.is_ok(), point.is_some() && matches);
        if let Ok(credentials) = credentials {
            assert_eq!(credentials.aes_ok(), aes);
            let mut state = TlsState::new(&credentials);
            let mut out = [0; RECORD_OUTPUT_CAP];
            let mut native = None;
            assert!(state.input(&[], &mut out, &mut [], &mut native).is_ok());
            let input = [0; crate::tls_input::RECORD_INPUT_CAP];
            let mut app = [0; REQUEST_CAP];
            let input_len: usize = kani::any();
            let app_len: usize = kani::any();
            kani::assume(input_len <= input.len() && app_len <= app.len());
            unsafe { INPUT_LENGTHS = (input_len, app_len) };
            assert!(state
                .input(&input[..input_len], &mut out, &mut app[..app_len], &mut native)
                .is_ok());
            assert_eq!(unsafe { CORE_CALLS }, 2);
        } else {
            assert_eq!(unsafe { CORE_CALLS }, 0);
        }
    }

    #[kani::proof]
    #[kani::unwind(6)]
    #[kani::stub(crate::credential::leaf_p256_point, model_leaf_point)]
    #[kani::stub(crate::linux::fill_random, model_fill_random)]
    #[kani::stub(Tls_Credentials_matches, model_key_check)]
    #[kani::stub(aes_backend_available, model_backend)]
    #[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
    #[kani::stub(Tls_Conn_init, model_init)]
    #[kani::stub(Tls_ReceiveAbi_input, model_application_input)]
    #[kani::stub(Tls_ReceiveAbi_close_notify, model_application_close)]
    #[kani::stub(Record::consume, model_consume_counts)]
    fn application_receive_abi_projects_the_checked_native_result() {
        use crate::socket_io::{process_tls_input, ReceiveSpans, ReceiveStep, TlsOutput};
        use crate::tls_input::{Disposition, RECORD_INPUT_CAP};

        let chain = vec![0; 33];
        let key = Box::new(Secret([0; 32]));
        unsafe {
            CREDENTIAL = CredentialCase {
                chain: chain.as_ptr(),
                length: chain.len(),
                key: key.0.as_ptr(),
                point: Some((0, 33)),
                matches: true,
                aes: kani::any(),
            };
        }
        let Ok(credentials) = Credentials::new(chain, key) else {
            panic!("the modeled startup accepted the credential");
        };
        let mut tls = TlsState::new(&credentials);
        tls.state.0[0] = 2;
        assert!(tls.receive_gate_open());
        let mut wire = Box::new([0; RECORD_INPUT_CAP]);
        let mut request = Box::new([0; REQUEST_CAP]);
        let mut transmit = Box::new([0; RECORD_OUTPUT_CAP]);
        let mut output = TlsOutput::default();
        let input_len: usize = kani::any();
        let old_request: usize = kani::any();
        let sample: usize = kani::any();
        kani::assume(input_len <= wire.len() && old_request <= request.len());
        kani::assume(sample < transmit.len());
        let consumed: u32 = kani::any();
        let emitted: u32 = kani::any();
        let delivered: u32 = kani::any();
        let status: u32 = kani::any();
        let close_len: u32 = kani::any();
        kani::assume(consumed as usize <= input_len && emitted as usize <= transmit.len());
        kani::assume(delivered as usize <= request.len() - old_request && status <= 2);
        kani::assume(if consumed == 0 {
            emitted == 0 && delivered == 0 && status == 0
        } else if status == 0 {
            emitted == 0
        } else {
            delivered == 0 && (status != 2 || emitted == 0)
        });
        kani::assume(matches!(close_len, 0 | 24 | 25));
        let native = ApplicationInput {
            state: tls.state.0.as_ptr(),
            transcript: tls.transcript.as_ptr(),
            wire: wire.as_ptr(),
            app: request.as_ptr().wrapping_add(old_request),
            output: transmit.as_ptr(),
            words: [consumed, emitted, delivered, status],
            sample,
            plaintext_byte: kani::any(),
            alert_byte: kani::any(),
            close_byte: kani::any(),
            close_len,
        };
        unsafe {
            INPUT_LENGTHS = (input_len, request.len() - old_request);
            APPLICATION_INPUT = Some(native);
        }
        let mut wire_len = input_len;
        let mut request_len = old_request;
        let mut native_report = None;
        let mut fallback_word = None;
        let received = process_tls_input(
            (&mut wire[..], &mut wire_len),
            (&mut request[..], &mut request_len),
            (&mut transmit, &mut output),
            &mut tls,
            |state, wire, output, app| state.input(wire, output, app, &mut native_report),
            |state, output| state.close(output, &mut fallback_word),
        );
        assert_native_input_report(
            native_report,
            (input_len != 0).then_some(NativeInputReport {
                kind: crate::tls_input::NativeInputKind::Records,
                wire_len: input_len,
                app_capacity: REQUEST_CAP - old_request,
                words: native.words,
            }),
        );
        let spans = ReceiveSpans::capture(
            (&wire[..], wire_len),
            (&request[..], old_request, request_len),
            (&transmit, &output),
        );
        let synthesized = status == 2 && emitted == 0;
        assert_eq!(fallback_word, synthesized.then_some(close_len));
        let close_failed = synthesized && close_len == 25;
        assert_eq!(unsafe { CORE_CALLS }, u8::from(input_len != 0));
        assert_eq!(unsafe { ENTROPY_CALLS }, 0);
        assert_eq!(unsafe { CLOSE_CALLS }, u8::from(synthesized));
        assert_eq!(tls.phase(), 2);
        assert_eq!(tls.receive_gate_open(), input_len == 0 || status == 0);
        assert!(ptr::eq(
            spans.pending_wire,
            &wire[..input_len - consumed as usize]
        ));
        let appended = delivered as usize;
        assert!(ptr::eq(
            spans.pending_request,
            &request[..old_request + appended]
        ));
        assert!(ptr::eq(
            spans.application,
            &request[old_request..old_request + appended]
        ));
        if sample < appended {
            assert_eq!(spans.application[sample], native.plaintext_byte);
        }
        let queued = if close_failed {
            0
        } else if synthesized {
            close_len
        } else {
            emitted
        } as usize;
        assert!(ptr::eq(spans.output, &transmit[..queued]));
        assert_eq!(spans.closing, status != 0 && !close_failed);
        if sample < queued {
            assert_eq!(
                spans.output[sample],
                if synthesized {
                    native.close_byte
                } else {
                    native.alert_byte
                }
            );
        }
        if input_len == 0 {
            assert!(matches!(received, Ok(ReceiveStep::EmptyInput)));
        } else if consumed == 0 {
            assert!(matches!(received, Ok(ReceiveStep::NeedMore)));
        } else {
            let record = Record {
                consumed: consumed as usize,
                output: emitted as usize,
                app: appended,
                disposition: match status {
                    0 => Disposition::Continue,
                    1 => Disposition::Fatal,
                    _ => Disposition::Shutdown,
                },
            };
            if close_failed {
                assert!(matches!(received, Err(failure) if failure.committed == Some(record)));
            } else {
                assert!(
                    matches!(received, Ok(ReceiveStep::Progress { record: actual, queued: count })
                    if actual == record && count == queued)
                );
            }
        }
    }

    #[kani::proof]
    #[kani::unwind(6)]
    #[kani::stub(crate::credential::leaf_p256_point, model_leaf_point)]
    #[kani::stub(crate::linux::fill_random, model_fill_random)]
    #[kani::stub(Tls_Credentials_matches, model_key_check)]
    #[kani::stub(aes_backend_available, model_backend)]
    #[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
    #[kani::stub(Tls_Conn_init, model_init)]
    #[kani::stub(Tls_ReceiveAbi_input, model_input)]
    #[kani::stub(Tls_ReceiveAbi_close_notify, model_close)]
    #[kani::stub(Record::consume, model_consume_counts)]
    fn readable_handshake_dispatch_reaches_the_abi_with_the_assembled_input() {
        use crate::connection_events::{drive_socket_read, DriveAction, DriveProgress};
        use crate::socket_io::{process_tls_input, ReceiveStep, TlsOutput, Transfer};
        use crate::tls_input::{Disposition, RECORD_INPUT_CAP};

        let chain = vec![0; 33];
        let key = Box::new(Secret([0; 32]));
        unsafe {
            CREDENTIAL = CredentialCase {
                chain: chain.as_ptr(),
                length: chain.len(),
                key: key.0.as_ptr(),
                point: Some((0, 33)),
                matches: true,
                aes: kani::any(),
            };
        }
        let Ok(credentials) = Credentials::new(chain, key) else {
            panic!("the modeled startup accepted the credential");
        };
        let mut state = TlsState::new(&credentials);
        let mut rx = vec![0; RECORD_INPUT_CAP];
        assert!(state.receive_gate_open());
        let mut tx = Box::new([0; RECORD_OUTPUT_CAP]);
        let mut request = [0; REQUEST_CAP];
        let mut request_len = 0;
        let mut output = TlsOutput::default();
        let buffered: usize = kani::any();
        let read: usize = kani::any();
        kani::assume(buffered < rx.len() && read <= rx.len() - buffered);
        let available = buffered + read;
        let probe: usize = kani::any();
        kani::assume(probe < RECORD_INPUT_CAP);
        let marker: u8 = kani::any();
        if probe < buffered {
            rx[probe] = marker;
        }
        // A phase-1 step starts from the pre-Finished state of the core contract.
        let phase: u8 = kani::any();
        kani::assume(phase <= 1);
        state.state.0[0] = phase;
        let incomplete: bool = kani::any();
        let status: u32 = kani::any();
        kani::assume(status <= 2 && (!incomplete || status == 0));
        let (consumed, emitted, next_phase) = if incomplete {
            (0, 0, phase)
        } else if status != 0 {
            let consumed: usize = kani::any();
            let emitted: usize = kani::any();
            kani::assume(0 < consumed && consumed <= available && emitted <= RECORD_OUTPUT_CAP);
            (consumed, emitted, phase)
        } else if phase == 0 {
            let consumed: usize = kani::any();
            let emitted: usize = kani::any();
            kani::assume((9..=4105).contains(&consumed) && consumed <= available);
            kani::assume(0 < emitted && emitted <= RECORD_OUTPUT_CAP);
            (consumed, emitted, 1)
        } else if kani::any() {
            kani::assume(available >= 6);
            (6, 0, 1)
        } else {
            let consumed: usize = kani::any();
            kani::assume((58..=16645).contains(&consumed) && consumed <= available);
            (consumed, 0, 2)
        };
        let entropy_failure: bool = kani::any();
        let entropy_index: usize = kani::any();
        kani::assume(entropy_index < 96);
        let close_len: u32 = kani::any();
        kani::assume(matches!(close_len, 0 | 7 | 24 | 25));
        unsafe {
            INPUT_LENGTHS = (available, REQUEST_CAP);
            HANDSHAKE_INPUT = Some(HandshakeInput {
                wire: rx.as_ptr(),
                app: request.as_ptr(),
                output: tx.as_ptr(),
                probe,
                marker,
                phase,
                next_phase,
                consumed: consumed as u32,
                emitted: emitted as u32,
                status,
            });
            OUTPUT.state = state.state.0.as_ptr();
            OUTPUT.wire = tx.as_ptr();
            OUTPUT.closed = close_len;
            ENTROPY_FAILURE = entropy_failure;
            ENTROPY_PROBE = (entropy_index, kani::any());
        }

        let mut rx_len = buffered;
        let mut activity = false;
        let read_result = drive_socket_read(
            true,
            (&mut request, &mut request_len),
            Some((&mut rx[..], &mut rx_len)),
            &mut activity,
            || true,
            |free| {
                assert_eq!(free.len(), RECORD_INPUT_CAP - buffered);
                if read == 0 {
                    return Err(io::ErrorKind::WouldBlock.into());
                }
                if buffered <= probe && probe < available {
                    free[probe - buffered] = marker;
                }
                Ok(read)
            },
        );
        if read == 0 {
            assert!(matches!(read_result, Ok(Some(Transfer::Retry))));
        } else {
            assert!(matches!(read_result, Ok(Some(Transfer::Transferred(n))) if n.get() == read));
        }
        assert_eq!(activity, read != 0);
        assert_eq!(rx_len, available);
        let Ok(before) =
            DriveProgress::capture(request_len, false, None, 0, Some((rx_len, &output)))
        else {
            panic!("there is no response cursor to validate");
        };
        assert_eq!(before.next_action(true, false), DriveAction::ReceiveTls);
        assert_eq!(before.request_pending, 0);
        assert_eq!(before.response_remaining, 0);

        let mut native = None;
        let mut fallback_word = None;
        let result = process_tls_input(
            (&mut rx[..], &mut rx_len),
            (&mut request, &mut request_len),
            (&mut tx, &mut output),
            &mut state,
            |state, wire, output, app| state.input(wire, output, app, &mut native),
            |state, output| state.close(output, &mut fallback_word),
        );
        let has_input = available != 0;
        let needs_random = phase == 0 && has_input;
        let failed = needs_random && entropy_failure;
        assert_native_input_report(
            native,
            (has_input && !failed).then_some(NativeInputReport {
                kind: crate::tls_input::NativeInputKind::Records,
                wire_len: available,
                app_capacity: REQUEST_CAP,
                words: [consumed as u32, emitted as u32, 0, status],
            }),
        );
        assert_eq!(
            state.receive_gate_open(),
            !has_input || (!failed && status == 0)
        );
        assert_eq!(unsafe { CORE_CALLS }, u8::from(has_input && !failed));
        assert_eq!(unsafe { ENTROPY_CALLS }, u8::from(needs_random));
        assert_eq!(request_len, 0);
        let has_fallback = has_input && !failed && status == 2 && emitted == 0;
        assert_eq!(fallback_word, has_fallback.then_some(close_len));
        assert_eq!(unsafe { CLOSE_CALLS }, u8::from(has_fallback));
        if failed {
            assert!(matches!(result, Err(failure) if failure.committed.is_none()
                && failure.error.kind() == io::ErrorKind::Other));
            assert_eq!(state.state.0[0], phase);
            assert_eq!(rx_len, available);
            assert_eq!(output.pending_len(), 0);
        } else {
            assert_eq!(state.state.0[0], next_phase);
            assert_eq!(rx_len, available - consumed);
            let valid_close = if phase == 0 {
                close_len == 7
            } else {
                matches!(close_len, 0 | 24)
            };
            let close_failed = has_fallback && !valid_close;
            let staged = if close_failed {
                0
            } else if has_fallback {
                close_len as usize
            } else {
                emitted
            };
            assert_eq!(output.pending_len(), staged);
            assert_eq!(output.is_closing(), status != 0 && !close_failed);
            if !has_input {
                assert!(matches!(result, Ok(ReceiveStep::EmptyInput)));
            } else if consumed == 0 {
                assert!(matches!(result, Ok(ReceiveStep::NeedMore)));
            } else {
                let record = Record {
                    consumed,
                    output: emitted,
                    app: 0,
                    disposition: match status {
                        0 => Disposition::Continue,
                        1 => Disposition::Fatal,
                        _ => Disposition::Shutdown,
                    },
                };
                if close_failed {
                    assert!(matches!(result, Err(failure) if failure.committed == Some(record)));
                    return;
                }
                assert!(
                    matches!(result, Ok(ReceiveStep::Progress { record: actual, queued })
                    if actual == record && queued == staged)
                );
                let Ok(after) =
                    DriveProgress::capture(request_len, false, None, 0, Some((rx_len, &output)))
                else {
                    panic!("there is no response cursor to validate");
                };
                assert!(after < before);
                let expected = if staged != 0 {
                    DriveAction::WriteTls
                } else if status != 0 {
                    DriveAction::Linger
                } else {
                    DriveAction::ReceiveTls
                };
                assert_eq!(after.next_action(true, false), expected);
            }
        }
    }
}
