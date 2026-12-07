use super::*;
use crate::connection::{
    Connection, ConnectionSocket, DispatchObservation, DriveObservation, ReadTarget, TlsIteration,
};
use crate::connection_events::{
    clock_now, ClockTime, DispatchOutcome, DriveAction, DrivePhase, DriveSnapshot, Interest, SocketReady,
};
use crate::site::Site;
use crate::socket_io::{ReceiveStep, TransferObservation};
use std::io::{Read, Write};

const WIRE_LEN: usize = 4;
const CONSUMED: usize = 2;
const FLIGHT_LEN: usize = 4;
const CHACHA: u8 = 3;
static mut WIRE: [u8; WIRE_LEN] = [0; WIRE_LEN];
static mut FLIGHT: [u8; FLIGHT_LEN] = [0; FLIGHT_LEN];
static mut TICKS: u32 = 0;

fn check_span(actual: &[u8], expected: &[u8]) {
    kani::assert(
        actual.len() == expected.len(),
        "the spans have the same length",
    );
    // An arbitrary index checks every byte without unrolling a memcmp for each report.
    let index: usize = kani::any();
    if index < expected.len() {
        kani::assert(
            actual.get(index) == expected.get(index),
            "the spans have the same bytes",
        );
    }
}

fn check_pending(actual: Option<&[u8]>, expected: &[u8]) {
    let Some(bytes) = actual else {
        unreachable!("the pending buffer is within capacity");
    };
    check_span(bytes, expected);
}

fn check_transfer(actual: TransferObservation<'_>, expected: &[u8]) {
    let TransferObservation::Transferred(bytes) = actual else {
        unreachable!("the socket transfers a positive count");
    };
    check_span(bytes, expected);
}

fn time(ticks: u32) -> ClockTime {
    u128::from(ticks)
}

fn model_now() -> ClockTime {
    unsafe {
        TICKS += 1;
        time(TICKS)
    }
}

struct Socket {
    wire: [u8; WIRE_LEN],
    flight: [u8; FLIGHT_LEN],
    split: usize,
    reads: u8,
    writes: u8,
}

impl Read for Socket {
    fn read(&mut self, target: &mut [u8]) -> io::Result<usize> {
        assert_eq!(self.reads, 0);
        assert_eq!(target.len(), crate::tls_input::RECORD_INPUT_CAP);
        self.reads += 1;
        target[..WIRE_LEN].copy_from_slice(&self.wire);
        Ok(WIRE_LEN)
    }
}

impl Write for Socket {
    fn write(&mut self, offered: &[u8]) -> io::Result<usize> {
        self.writes += 1;
        match self.writes {
            1 => {
                check_span(offered, &self.flight);
                Ok(self.split)
            }
            2 => {
                check_span(offered, &self.flight[self.split..]);
                Err(io::ErrorKind::WouldBlock.into())
            }
            3 => {
                check_span(offered, &self.flight[self.split..]);
                Ok(FLIGHT_LEN - self.split)
            }
            _ => unreachable!("the wake has no further queued output"),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        unreachable!("the event driver does not flush sockets")
    }
}

impl ConnectionSocket for Socket {
    fn half_close(&self) -> io::Result<()> {
        unreachable!("this input keeps the TLS connection open")
    }
}

unsafe extern "C" fn model_flight_and_incomplete_record(
    state: *mut u8,
    _transcript: *mut u8,
    chain: *const u8,
    chain_len: u32,
    key: *const u8,
    random: *const u8,
    input: *const u8,
    input_len: u32,
    output: *mut u8,
    _app: *mut u8,
    app_cap: u32,
    result: *mut u32,
) {
    let credential = CREDENTIAL;
    assert!(ptr::eq(chain, credential.chain) && ptr::eq(key, credential.key));
    assert_eq!(chain_len as usize, credential.length);
    assert_eq!(app_cap as usize, REQUEST_CAP);
    CORE_CALLS += 1;
    let calls = CORE_CALLS;
    let wire = WIRE;
    if calls == 1 {
        assert_eq!(state.read(), 0);
        assert!(ptr::eq(random, ENTROPY_BUFFER));
        assert_eq!(input_len as usize, WIRE_LEN);
        check_span(std::slice::from_raw_parts(input, WIRE_LEN), &wire);
        state.write(1);
        state.add(245).write(CHACHA);
        let flight = FLIGHT;
        ptr::copy_nonoverlapping(flight.as_ptr(), output, FLIGHT_LEN);
        ptr::copy_nonoverlapping(
            [CONSUMED as u32, FLIGHT_LEN as u32, 0, 0].as_ptr(),
            result,
            4,
        );
    } else {
        assert_eq!(calls, 2);
        assert_eq!(state.read(), 1);
        assert_eq!(state.add(245).read(), CHACHA);
        assert_eq!(random.read(), 0);
        assert_eq!(input_len as usize, WIRE_LEN - CONSUMED);
        check_span(
            std::slice::from_raw_parts(input, WIRE_LEN - CONSUMED),
            &wire[CONSUMED..],
        );
        result.write_bytes(0, 4);
    }
}

fn check_view(
    view: &TlsIteration<'_>,
    phase: u8,
    wire: &[u8],
    queued: &[u8],
    interest: Interest,
    ticks: u32,
    aes: bool,
) {
    assert_eq!(view.native_phase, phase);
    assert_eq!(view.suite, (phase == 1).then_some(CHACHA));
    assert_eq!(view.aes_enabled, aes);
    assert!(view.gate_open && !view.closing && !view.lingering && !view.parse_pending);
    assert_eq!(view.registered, interest);
    assert_eq!(view.last_activity, time(ticks));
    check_pending(view.wire, wire);
    check_span(view.queued, queued);
    check_pending(view.request, &[]);
    assert!(view.reply.is_none() && view.response.is_none());
    assert_eq!(view.sent, 0);
}

fn check_snapshot(snapshot: DriveSnapshot, action: DriveAction, view: &TlsIteration<'_>) {
    assert!(snapshot.tls_enabled && !snapshot.reply_active);
    let progress = snapshot.progress;
    assert_eq!(progress.wire_pending, view.wire.unwrap().len());
    assert_eq!(progress.output_pending, view.queued.len());
    assert_eq!(progress.request_pending, 0);
    assert_eq!(progress.response_remaining, 0);
    assert_eq!(progress.phase, DrivePhase::Serving);
    assert_eq!(
        action,
        if view.queued.is_empty() {
            DriveAction::ReceiveTls
        } else {
            DriveAction::WriteTls
        }
    );
}

pub(super) fn unexpected_parse(
    _: &[u8],
    _: &Site,
    _: &mut [u8; HEADER_CAP],
    _: &mut Option<NativeHttpReport>,
) -> io::Result<Option<Reply>> {
    unreachable!("a partial handshake never reaches HTTP")
}

pub(super) fn unexpected_seal<'cred>(
    _: &mut TlsState<'cred>,
    _: &[u8],
    _: &mut [u8; RECORD_OUTPUT_CAP],
    _: &mut Option<u32>,
) -> io::Result<usize>
where
    'cred: 'cred,
{
    unreachable!("a partial handshake never seals an HTTP reply")
}

pub(super) fn unexpected_close<'cred>(
    _: &mut TlsState<'cred>,
    _: &mut [u8; RECORD_OUTPUT_CAP],
    _: &mut Option<u32>,
) -> io::Result<usize>
where
    'cred: 'cred,
{
    unreachable!("the modeled TLS input keeps the connection open")
}

#[kani::proof]
#[kani::unwind(3)] // Receive, short write, then retry is the longest wake.
#[kani::stub(clock_now, model_now)]
#[kani::stub(crate::linux::fill_random, model_fill_random)]
#[kani::stub(Lib_Memzero0_memzero0, model_wipe)]
#[kani::stub(Tls_Conn_init, model_init)]
#[kani::stub(Tls_ReceiveAbi_input, model_flight_and_incomplete_record)]
#[kani::stub(TlsState::seal, unexpected_seal)]
#[kani::stub(TlsState::close, unexpected_close)]
#[kani::stub(crate::core::request, unexpected_parse)]
fn flight_retry_retains_exact_bytes_for_the_writable_wake() {
    let wire: [u8; WIRE_LEN] = kani::any();
    let flight: [u8; FLIGHT_LEN] = kani::any();
    let split: usize = kani::any();
    kani::assume(0 < split && split < FLIGHT_LEN);
    let aes: bool = kani::any();
    let registration_fails: bool = kani::any();
    let credentials = Credentials {
        chain: vec![0; 33],
        key: Box::new(Secret([0; 32])),
        aes_ok: aes,
        hybrid_required: false,
    };
    unsafe {
        CREDENTIAL = CredentialCase {
            chain: credentials.chain.as_ptr(),
            length: credentials.chain.len(),
            key: credentials.key.0.as_ptr(),
            point: None,
            matches: true,
            aes,
        };
        WIRE = wire;
        FLIGHT = flight;
    }
    let socket = Socket {
        wire,
        flight,
        split,
        reads: 0,
        writes: 0,
    };
    let mut connection = Connection::new(socket, Some(&credentials));
    let site = Site {
        entries: &[],
        blob: &[],
    };
    let mut scratch = [0; MAX_PLAINTEXT];
    let suffix = &wire[CONSUMED..];
    let remaining = &flight[split..];
    let readable = SocketReady {
        readable: true,
        writable: false,
        hung_up: false,
    };
    let mut count = 0;
    let mut registered = false;
    let first = connection.dispatch_observed(
        readable, &site, &mut scratch,
        |socket, interest| {
            assert_eq!((socket.reads, socket.writes, interest), (1, 2, Interest::Write));
            registered = true;
            Ok(())
        },
        |event| {
            match (count, event) {
                (0, DispatchObservation::Begin { ready, tls: Some(view) }) => {
                    assert_eq!(ready, readable);
                    check_view(&view, 0, &[], &[], Interest::Read, 1, aes);
                }
                (1, DispatchObservation::Drive(DriveObservation::Read { target, read, last_activity })) => {
                    assert_eq!(target, ReadTarget::Wire);
                    assert_eq!(last_activity, time(2));
                    assert_eq!(read.capacity, crate::tls_input::RECORD_INPUT_CAP);
                    check_pending(read.pending, &wire);
                    check_transfer(read.transfer, &wire);
                }
                (2, DispatchObservation::Drive(DriveObservation::Iteration { snapshot, action, tls })) => {
                    check_view(&tls, 0, &wire, &[], Interest::Read, 2, aes);
                    check_snapshot(snapshot, action, &tls);
                }
                (3, DispatchObservation::Drive(DriveObservation::ReceiveTls {
                    phase_before, phase_after, suite_before, suite_after,
                    gate_open_before, gate_open_after, native, fallback_close_word: None, result, spans,
                })) => {
                    assert_eq!((phase_before, phase_after), (0, 1));
                    assert_eq!((suite_before, suite_after), (None, Some(CHACHA)));
                    assert!(gate_open_before && gate_open_after);
                    crate::core::assert_native_input_report(native, Some(NativeInputReport {
                        kind: crate::tls_input::NativeInputKind::Records,
                        wire_len: CONSUMED + suffix.len(),
                        app_capacity: REQUEST_CAP,
                        words: [CONSUMED as u32, FLIGHT_LEN as u32, 0, 0],
                    }));
                    let expected = Record { consumed: CONSUMED, output: FLIGHT_LEN, app: 0, disposition: crate::tls_input::Disposition::Continue };
                    assert!(matches!(result, Ok(ReceiveStep::Progress { record, queued }) if *record == expected && *queued == FLIGHT_LEN));
                    check_span(spans.pending_wire, suffix);
                    check_span(spans.output, &flight);
                    assert!(spans.pending_request.is_empty() && spans.application.is_empty() && !spans.closing);
                }
                (4 | 6, DispatchObservation::Drive(DriveObservation::Iteration { snapshot, action, tls })) => {
                    let (queued, ticks) = if count == 4 { (&flight[..], 2) } else { (remaining, 3) };
                    check_view(&tls, 1, suffix, queued, Interest::Read, ticks, aes);
                    check_snapshot(snapshot, action, &tls);
                }
                (5 | 7, DispatchObservation::Drive(DriveObservation::WriteTls { write, last_activity })) => {
                    check_span(write.remaining, remaining);
                    assert_eq!(last_activity, time(3));
                    if count == 5 {
                        check_span(write.offered, &flight);
                        check_transfer(write.transfer, &flight[..split]);
                    } else {
                        check_span(write.offered, remaining);
                        assert!(matches!(write.transfer, TransferObservation::Retry));
                    }
                }
                (8, DispatchObservation::Complete { outcome, retained: Some(view) }) => {
                    assert_eq!(outcome, DispatchOutcome::InterestChanged(Interest::Write));
                    check_view(&view, 1, suffix, remaining, Interest::Write, 3, aes);
                }
                _ => unreachable!("unexpected readable wake observation"),
            }
            count += 1;
        },
    );
    assert_eq!(count, 9);
    assert!(registered);
    assert_eq!(first, DispatchOutcome::InterestChanged(Interest::Write));
    assert_eq!(unsafe { CORE_CALLS }, 1);

    let writable = SocketReady {
        writable: true,
        ..readable
    };
    let expected = if registration_fails {
        DispatchOutcome::RegistrationFailed(Interest::Read)
    } else {
        DispatchOutcome::InterestChanged(Interest::Read)
    };
    let mut count = 0;
    let mut registered = false;
    let second = connection.dispatch_observed(
        writable,
        &site,
        &mut scratch,
        |socket, interest| {
            assert_eq!(
                (socket.reads, socket.writes, interest),
                (1, 3, Interest::Read)
            );
            registered = true;
            if registration_fails {
                Err(io::ErrorKind::BrokenPipe.into())
            } else {
                Ok(())
            }
        },
        |event| {
            match (count, event) {
                (
                    0,
                    DispatchObservation::Begin {
                        ready,
                        tls: Some(view),
                    },
                ) => {
                    assert_eq!(ready, writable);
                    check_view(&view, 1, suffix, remaining, Interest::Write, 3, aes);
                }
                (
                    1,
                    DispatchObservation::Drive(DriveObservation::Read {
                        target,
                        read,
                        last_activity,
                    }),
                ) => {
                    assert_eq!(target, ReadTarget::Wire);
                    assert!(matches!(read.transfer, TransferObservation::Skipped));
                    check_pending(read.pending, suffix);
                    assert_eq!(last_activity, time(3));
                }
                (
                    2 | 4,
                    DispatchObservation::Drive(DriveObservation::Iteration {
                        snapshot,
                        action,
                        tls,
                    }),
                ) => {
                    let (queued, ticks) = if count == 2 {
                        (remaining, 3)
                    } else {
                        (&[][..], 4)
                    };
                    check_view(&tls, 1, suffix, queued, Interest::Write, ticks, aes);
                    check_snapshot(snapshot, action, &tls);
                }
                (
                    3,
                    DispatchObservation::Drive(DriveObservation::WriteTls {
                        write,
                        last_activity,
                    }),
                ) => {
                    check_span(write.offered, remaining);
                    check_transfer(write.transfer, remaining);
                    assert!(write.remaining.is_empty());
                    assert_eq!(last_activity, time(4));
                }
                (
                    5,
                    DispatchObservation::Drive(DriveObservation::ReceiveTls {
                        phase_before,
                        phase_after,
                        suite_before,
                        suite_after,
                        gate_open_before,
                        gate_open_after,
                        native,
                        fallback_close_word: None,
                        result,
                        spans,
                    }),
                ) => {
                    assert_eq!((phase_before, phase_after), (1, 1));
                    assert_eq!((suite_before, suite_after), (Some(CHACHA), Some(CHACHA)));
                    assert!(gate_open_before && gate_open_after);
                    assert!(matches!(result, Ok(ReceiveStep::NeedMore)));
                    crate::core::assert_native_input_report(native, Some(NativeInputReport {
                        kind: crate::tls_input::NativeInputKind::Records,
                        wire_len: spans.pending_wire.len(),
                        app_capacity: REQUEST_CAP,
                        words: [0; 4],
                    }));
                    check_span(spans.pending_wire, suffix);
                    assert!(
                        spans.pending_request.is_empty()
                            && spans.application.is_empty()
                            && spans.output.is_empty()
                            && !spans.closing
                    );
                }
                (6, DispatchObservation::Complete { outcome, retained }) => {
                    assert_eq!(outcome, expected);
                    assert_eq!(retained.is_none(), registration_fails);
                    if let Some(view) = retained {
                        check_view(&view, 1, suffix, &[], Interest::Read, 4, aes);
                    }
                }
                _ => unreachable!("unexpected writable wake observation"),
            }
            count += 1;
        },
    );
    assert_eq!(count, 7);
    assert!(registered);
    assert_eq!(second, expected);
    assert_eq!(unsafe { CORE_CALLS }, 2);
    assert_eq!(unsafe { ENTROPY_CALLS }, 1);
    kani::cover!(
        !registration_fails,
        "the socket is retained for read interest"
    );
    kani::cover!(
        registration_fails,
        "failed registration returns no retained view"
    );
}
