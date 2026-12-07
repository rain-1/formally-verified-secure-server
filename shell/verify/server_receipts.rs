use super::super::*;
use super::*;
use crate::connection::{DispatchObservation, DriveObservation};
use crate::connection_events::{
    AdmissionChange, DispatchOutcome, DriveAction, EPOLL_READ, LISTENER,
};
use crate::socket_io::ReceiveStep;
use std::cell::Cell;
use std::hash::{BuildHasherDefault, Hasher};
use std::io::{Read, Write};

macro_rules! check_eq {
    ($actual:expr, $expected:expr $(,)?) => {
        kani::assert($actual == $expected, stringify!($actual == $expected))
    };
}

const CLIENT_BYTES: usize = 11;
const HELLO_BYTES: usize = 10;
const FLIGHT_BYTES: usize = 4;

fn check_bytes(actual: &[u8], expected: &[u8]) {
    kani::assert(actual.len() == expected.len(), "reported slice length");
    if !expected.is_empty() {
        let index: usize = kani::any();
        kani::assume(index < expected.len());
        kani::assert(
            actual[index] == expected[index],
            "reported byte at any index",
        );
    }
}

#[derive(Clone, Copy)]
struct Case {
    hybrid: bool,
    incomplete: bool,
    wire: [u8; CLIENT_BYTES],
    flight: [u8; FLIGHT_BYTES],
}

impl Case {
    fn offered(self) -> usize {
        if self.incomplete {
            1
        } else {
            CLIENT_BYTES
        }
    }
}

#[derive(Clone, Copy)]
struct Guard {
    position: u128,
    wire: *const u8,
    wire_len: usize,
    request: *const u8,
    phase: u8,
}

#[derive(Clone, Copy)]
struct MeasuredInput {
    guard: Guard,
    kind: NativeInputKind,
    words: [u32; 4],
    output: *const u8,
    state: *const u8,
    transcript: *const u8,
}

static mut CASE: Option<Case> = None;
static mut GUARD: Option<Guard> = None;
static mut CALL: Option<MeasuredInput> = None;
static mut READS: u8 = 0;
static mut WRITES: u8 = 0;
static mut TIME: ClockTime = 0;

fn now() -> ClockTime {
    unsafe {
        TIME += 1;
        TIME
    }
}

// Run the production map operations with a fixed hash in this proof.
#[derive(Default)]
struct FixedHash;

impl Hasher for FixedHash {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, _: &[u8]) {}
}

struct Socket;

impl Read for Socket {
    fn read(&mut self, free: &mut [u8]) -> io::Result<usize> {
        let case = unsafe {
            check_eq!(READS, 0);
            READS += 1;
            CASE.unwrap()
        };
        check_eq!(free.len(), crate::tls_input::RECORD_INPUT_CAP);
        let offered = case.offered();
        free[..offered].copy_from_slice(&case.wire[..offered]);
        Ok(offered)
    }
}

impl Write for Socket {
    fn write(&mut self, offered: &[u8]) -> io::Result<usize> {
        let case = unsafe {
            check_eq!(WRITES, 0);
            check_eq!(CORE_CALLS, 1);
            WRITES += 1;
            CASE.unwrap()
        };
        assert!(!case.incomplete);
        check_bytes(offered, &case.flight);
        Ok(FLIGHT_BYTES)
    }

    fn flush(&mut self) -> io::Result<()> {
        unreachable!("no flush in the loop")
    }
}

impl ConnectionSocket for Socket {
    fn half_close(&self) -> io::Result<()> {
        unreachable!("the modeled receives keep the connection open")
    }
}

struct Io {
    waited: Cell<bool>,
    accepted: Cell<bool>,
}

impl ServerIo for Io {
    type Socket = Socket;
    type Event = (u64, u32);

    fn stopping(&self) -> bool {
        self.waited.get()
    }

    fn wait(&self, storage: &mut [Self::Event; POLL_BATCH_CAP]) -> io::Result<usize> {
        assert!(!self.waited.replace(true));
        storage[0] = (LISTENER, EPOLL_READ);
        storage[1] = (1, EPOLL_READ);
        Ok(2)
    }

    fn notice(event: &Self::Event) -> (u64, u32) {
        *event
    }

    fn accept(&self) -> io::Result<AcceptedSocket<Socket>> {
        Ok(if self.accepted.replace(true) {
            AcceptedSocket::QueueDrained
        } else {
            AcceptedSocket::Socket(Socket)
        })
    }

    fn register(&self, _: &Socket, id: u64, interest: Interest) -> io::Result<()> {
        check_eq!((id, interest), (1, Interest::Read));
        Ok(())
    }

    fn modify(&self, _: &Socket, _: u64, _: Interest) -> io::Result<()> {
        unreachable!("the incomplete receive yields the already registered read watch")
    }

    fn now(&self) -> ClockTime {
        now()
    }
}

// Supply the native result while recording the guard and buffers of that call.
unsafe fn input_result(
    kind: NativeInputKind,
    state: *mut u8,
    transcript: *mut u8,
    chain: *const u8,
    chain_len: u32,
    key: *const u8,
    random: *const u8,
    input: *const u8,
    input_len: u32,
    output: *mut u8,
    result: *mut u32,
) {
    let case = CASE.unwrap();
    let guard = GUARD.unwrap();
    GUARD = None;
    let credentials = CREDENTIAL;
    check_eq!(chain_len as usize, credentials.length);
    assert!(ptr::eq(chain, credentials.chain) && ptr::eq(key, credentials.key));
    assert!(ptr::eq(input, guard.wire));
    check_eq!(input_len as usize, guard.wire_len);
    check_eq!(state.read(), guard.phase);
    check_eq!(state.add(246).read(), credentials.aes as u8);
    CORE_CALLS += 1;
    let words = if CORE_CALLS == 1 {
        check_eq!((guard.position, guard.phase), (6, 0));
        check_eq!(
            kind,
            if case.hybrid {
                NativeInputKind::HybridHello
            } else {
                NativeInputKind::Records
            }
        );
        assert!(ptr::eq(random, ENTROPY_BUFFER));
        check_eq!(random.add(ENTROPY_PROBE.0).read(), ENTROPY_PROBE.1);
        check_bytes(
            std::slice::from_raw_parts(input, guard.wire_len),
            &case.wire[..case.offered()],
        );
        if case.incomplete {
            [0; 4]
        } else {
            state.write(1);
            state.add(245).write(3);
            transcript.write(case.flight[0]);
            ptr::copy_nonoverlapping(case.flight.as_ptr(), output, FLIGHT_BYTES);
            [HELLO_BYTES as u32, FLIGHT_BYTES as u32, 0, 0]
        }
    } else {
        let previous = CALL.unwrap();
        assert!(!case.incomplete);
        check_eq!(CORE_CALLS, 2);
        check_eq!((guard.position, guard.phase), (10, 1));
        check_eq!(kind, NativeInputKind::Records);
        assert!(ptr::eq(state, previous.state) && ptr::eq(transcript, previous.transcript));
        check_eq!(transcript.read(), case.flight[0]);
        check_eq!(state.add(245).read(), 3);
        check_eq!(random.read(), 0);
        check_eq!(guard.wire_len, 1);
        check_eq!(input.read(), case.wire[HELLO_BYTES]);
        [0; 4]
    };
    ptr::copy_nonoverlapping(words.as_ptr(), result, words.len());
    CALL = Some(MeasuredInput {
        guard,
        kind,
        words,
        output,
        state,
        transcript,
    });
}

unsafe extern "C" fn records(
    state: *mut u8,
    transcript: *mut u8,
    chain: *const u8,
    chain_len: u32,
    key: *const u8,
    random: *const u8,
    input: *const u8,
    input_len: u32,
    output: *mut u8,
    app: *mut u8,
    app_cap: u32,
    result: *mut u32,
) {
    check_eq!(app_cap as usize, REQUEST_CAP);
    assert!(ptr::eq(app, GUARD.unwrap().request));
    input_result(
        NativeInputKind::Records,
        state,
        transcript,
        chain,
        chain_len,
        key,
        random,
        input,
        input_len,
        output,
        result,
    );
}

unsafe extern "C" fn hybrid_hello(
    state: *mut u8,
    transcript: *mut u8,
    chain: *const u8,
    chain_len: u32,
    key: *const u8,
    random: *const u8,
    input: *const u8,
    input_len: u32,
    output: *mut u8,
    result: *mut u32,
) {
    input_result(
        NativeInputKind::HybridHello,
        state,
        transcript,
        chain,
        chain_len,
        key,
        random,
        input,
        input_len,
        output,
        result,
    );
}

macro_rules! receive_harness {
    ($harness:ident, $hybrid:literal, $incomplete:literal) => {
        #[kani::proof]
        #[kani::unwind(5)]
        #[kani::stub(crate::connection_events::clock_now, now)]
        #[kani::stub(crate::linux::fill_random, model_fill_random)]
        #[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
        #[kani::stub(Tls_Conn_init, model_init)]
        #[kani::stub(Tls_ReceiveAbi_input, records)]
        #[kani::stub(Tls_ReceiveAbi_input_hello, hybrid_hello)]
        #[kani::stub(TlsState::seal, super::super::dispatch::unexpected_seal)]
        #[kani::stub(TlsState::close, super::super::dispatch::unexpected_close)]
        #[kani::stub(crate::core::request, super::super::dispatch::unexpected_parse)]
        fn $harness() {
            check_receive_trace::<$hybrid, $incomplete>();
            kani::cover!(true, "the modeled server run reaches shutdown");
        }
    };
}

receive_harness!(live_loop_positions_classical_incomplete_hello, false, true);
receive_harness!(live_loop_positions_hybrid_incomplete_hello, true, true);
receive_harness!(
    live_loop_positions_classical_flight_and_next_record,
    false,
    false
);
receive_harness!(
    live_loop_positions_hybrid_flight_and_next_record,
    true,
    false
);

fn check_receive_trace<const HYBRID: bool, const INCOMPLETE: bool>() {
    let case = Case {
        hybrid: HYBRID,
        incomplete: INCOMPLETE,
        wire: kani::any(),
        flight: kani::any(),
    };
    let credentials = Credentials {
        chain: vec![0; 33],
        key: Box::new(Secret([0; 32])),
        aes_ok: kani::any(),
        hybrid_required: case.hybrid,
    };
    unsafe {
        CASE = Some(case);
        CREDENTIAL = CredentialCase {
            chain: credentials.chain.as_ptr(),
            length: credentials.chain.len(),
            key: credentials.key.0.as_ptr(),
            point: None,
            matches: true,
            aes: credentials.aes_ok(),
        };
        ENTROPY_LENGTH = if case.hybrid { 128 } else { 96 };
        ENTROPY_PROBE = (kani::any::<u8>() as usize, kani::any());
        kani::assume(ENTROPY_PROBE.0 < ENTROPY_LENGTH);
    }
    let io = Io {
        waited: Cell::new(false),
        accepted: Cell::new(false),
    };
    let site = Site {
        entries: &[],
        blob: &[],
    };
    let mut events = [(0, 0); POLL_BATCH_CAP];
    let mut scratch = [0; MAX_PLAINTEXT];
    let mut position = 0;
    let mut received = 0;
    let mut dropped = false;
    let server = ServerLoop {
        live: HashMap::with_capacity_and_hasher(2, BuildHasherDefault::<FixedHash>::default()),
    };
    let result = server.run(&io, &site, Some(&credentials), &mut events, &mut scratch, |at, event| {
        check_eq!(at, Some(position));
        match event {
            ServerObservation::Started { entries, blob, tls_aes, .. } => {
                check_eq!(position, 0);
                assert!(ptr::eq(entries, site.entries) && ptr::eq(blob, site.blob));
                check_eq!(tls_aes, Some(credentials.aes_ok()));
            }
            ServerObservation::Admission(admission) if position == 2 => {
                assert!(matches!(admission.change, AdmissionChange::Registered { id: 1, connection: Some(view) }
                    if view.native_phase == 0 && view.gate_open));
            }
            ServerObservation::Socket(SocketPollObservation::Wake { id, mask, observation }) => {
                check_eq!((id, mask), (1, EPOLL_READ));
                match observation {
                    DispatchObservation::Drive(DriveObservation::Iteration {
                        action: DriveAction::ReceiveTls, tls, ..
                    }) => {
                        let wire = tls.wire.unwrap();
                        let request = tls.request.unwrap();
                        assert!(request.is_empty() && tls.queued.is_empty() && tls.gate_open);
                        check_eq!(tls.aes_enabled, credentials.aes_ok());
                        unsafe {
                            assert!(matches!(GUARD, None));
                            GUARD = Some(Guard { position, wire: wire.as_ptr(), wire_len: wire.len(),
                                request: request.as_ptr(), phase: tls.native_phase });
                        }
                    }
                    DispatchObservation::Drive(DriveObservation::ReceiveTls {
                        phase_before, phase_after, suite_before, suite_after, gate_open_before,
                        gate_open_after, native, fallback_close_word, result, spans,
                    }) => {
                        let call = unsafe { CALL.unwrap() };
                        assert!(unsafe { matches!(GUARD, None) });
                        check_eq!(position, call.guard.position + 1);
                        check_eq!(phase_before, call.guard.phase);
                        check_eq!(suite_before, (phase_before != 0).then_some(3));
                        check_eq!(suite_after, (phase_after != 0).then_some(3));
                        assert!(gate_open_before && gate_open_after);
                        check_eq!(fallback_close_word, None);
                        assert_native_input_report(native, Some(NativeInputReport {
                            kind: call.kind, wire_len: call.guard.wire_len,
                            app_capacity: REQUEST_CAP, words: call.words,
                        }));
                        assert!(ptr::eq(spans.pending_wire.as_ptr(), call.guard.wire));
                        assert!(spans.pending_request.is_empty() && spans.application.is_empty() && !spans.closing);
                        if received == 0 && !INCOMPLETE {
                            check_eq!(phase_after, 1);
                            assert!(ptr::eq(spans.output.as_ptr(), call.output));
                            assert!(matches!(result, Ok(ReceiveStep::Progress { record, queued })
                                if record.consumed == HELLO_BYTES && *queued == FLIGHT_BYTES));
                            check_bytes(spans.output, &case.flight);
                            check_bytes(spans.pending_wire, &case.wire[HELLO_BYTES..]);
                        } else {
                            check_eq!(phase_before, phase_after);
                            assert!(matches!(result, Ok(ReceiveStep::NeedMore)));
                            assert!(spans.output.is_empty());
                            check_bytes(spans.pending_wire, if INCOMPLETE { &case.wire[..1] } else { &case.wire[HELLO_BYTES..] });
                        }
                        received += 1;
                    }
                    DispatchObservation::Complete { outcome, retained } => {
                        check_eq!(position, if INCOMPLETE { 8 } else { 12 });
                        check_eq!(outcome, DispatchOutcome::InterestUnchanged);
                        assert!(retained.is_some());
                    }
                    _ => ()
                }
            }
            ServerObservation::Dropped(report) => {
                assert!(!dropped);
                check_eq!(report.id, 1);
                dropped = true;
            }
            _ => (),
        }
        position += 1;
    });
    assert!(result.is_ok() && dropped);
    check_eq!(received, if INCOMPLETE { 1 } else { 2 });
    check_eq!(position, if INCOMPLETE { 14 } else { 18 });
    check_eq!(
        unsafe { (CORE_CALLS, ENTROPY_CALLS, READS, WRITES) },
        (received, 1, 1, (!INCOMPLETE) as u8)
    );
}
