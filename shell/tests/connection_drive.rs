#![allow(dead_code)]

#[path = "../src/connection.rs"]
mod connection;
#[path = "../src/connection_events.rs"]
mod connection_events;
#[path = "../src/server_loop.rs"]
mod server_loop;
#[path = "../src/socket_io.rs"]
mod socket_io;
#[path = "../src/tls_input.rs"]
mod tls_input;

use connection::{
    dispatch_observed_socket, CloseObservation, Connection, ConnectionSocket, DispatchObservation,
    DriveObservation, ReadTarget, SocketPollObservation, TlsIteration,
};
use connection_events::{
    admit_ready, clock_now, dispatch_live_socket, dispatch_socket_event, run_poll_batch,
    shutdown_live, sweep_idle, AcceptedSocket, AdmissionChange, DispatchOutcome, DriveAction,
    DrivePhase, DriveProgress, DriveSnapshot, Interest, PollTarget, SocketDispatchReport,
    SocketReady, ACCEPT_BATCH_CAP, EPOLL_HANGUP, EPOLL_READ, EPOLL_WRITE, LISTENER, POLL_BATCH_CAP,
};
use core::CloseBehavior;
use server_loop::{
    NativeCall, PositionedNativeCall, PositionedServerObservation, ServerIo, ServerLoop,
    ServerObservation,
};
use socket_io::{
    ReadObservation, ReceiveSpans, ReceiveStep, Retirement, TransferObservation, WriteObservation,
};
use std::cell::Cell;
use std::collections::HashMap;
use std::io::{self, Read, Write};
use std::time::Duration;
use tls_input::{NativeInputReport, REQUEST_CAP};

fn assert_native_input(native: Option<NativeInputReport>, wire_len: usize, words: [u32; 4]) {
    assert_eq!(
        native,
        Some(NativeInputReport {
            kind: crate::tls_input::NativeInputKind::Records,
            wire_len,
            app_capacity: REQUEST_CAP,
            words,
        })
    );
}

const FIRST_LEN: usize = 9;
const WIRE: [u8; 15] = [22, 3, 3, 0, 4, 1, 0, 0, 0, 20, 3, 3, 0, 1, 1];
const FINISHED_LEN: usize = 58;
const FINISHED_END: usize = WIRE.len() + FINISHED_LEN;
const APPLICATION_PREFIX: [u8; 4] = [23, 3, 3, 0];
const COALESCED_WIRE: [u8; FINISHED_END + APPLICATION_PREFIX.len()] = {
    let mut wire = [0; FINISHED_END + APPLICATION_PREFIX.len()];
    let mut i = 0;
    while i < WIRE.len() {
        wire[i] = WIRE[i];
        i += 1;
    }
    wire[WIRE.len()] = 23;
    wire[WIRE.len() + 1] = 3;
    wire[WIRE.len() + 2] = 3;
    wire[WIRE.len() + 4] = (FINISHED_LEN - 5) as u8;
    i = 0;
    while i < APPLICATION_PREFIX.len() {
        wire[FINISHED_END + i] = APPLICATION_PREFIX[i];
        i += 1;
    }
    wire
};
const FLIGHT: [u8; 8] = *b"response";
const CLOSING_INPUT: &[u8] = b"application record and buffered suffix";
const CLOSING_RECORD_LEN: usize = b"application record".len();
const CLOSING_HEAD: &[u8] = b"GET / HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";
const REQUESTS: &[u8] =
    b"GET / HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\nGET /next HTTP/1.1\r\nHost: localhost\r\n\r\n";
const RESPONSE_HEADER: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\nConnection: close\r\n\r\n";
const RESPONSE_BODY: &[u8] = b"body";
const SEALED_RESPONSE: [u8; RESPONSE_HEADER.len() + RESPONSE_BODY.len() + 22] =
    [0xa9; RESPONSE_HEADER.len() + RESPONSE_BODY.len() + 22];
const CLOSE_ALERT: [u8; 24] = [0xb4; 24];

mod site {
    pub struct Site;

    impl Site {
        pub fn as_parts(&self) -> (&[u32], &[u8]) {
            (&[], crate::RESPONSE_BODY)
        }
    }
}

mod core {
    use crate::site::Site;
    use crate::socket_io::{NativeHttpReport, Reply};
    use crate::tls_input::{NativeInputReport, ReceiveGate, Record, RECORD_OUTPUT_CAP, REQUEST_CAP};
    use crate::{
        APPLICATION_PREFIX, CLOSE_ALERT, CLOSING_HEAD, CLOSING_INPUT, CLOSING_RECORD_LEN,
        COALESCED_WIRE, FINISHED_LEN, FIRST_LEN, FLIGHT, REQUESTS, RESPONSE_BODY, RESPONSE_HEADER,
        SEALED_RESPONSE, WIRE,
    };
    use std::cell::Cell;
    use std::io;

    pub const HEADER_CAP: usize = 4096;
    pub const MAX_PLAINTEXT: usize = 16384;

    #[derive(Clone, Copy)]
    pub enum CloseBehavior {
        Alert,
        AlertOnReceive,
        Empty,
        FailOnReceive,
        FailOnRetirement,
        FailOnSeal,
    }

    pub struct Credentials {
        pub aes_enabled: bool,
        pub negotiated_suite: u8,
        pub split: usize,
        pub inputs: Cell<u8>,
        pub close_behavior: Option<CloseBehavior>,
        pub close_calls: Cell<u8>,
        pub coalesced_finished: bool,
    }

    impl Credentials {
        pub fn aes_ok(&self) -> bool {
            self.aes_enabled
        }
    }

    pub struct TlsState<'a> {
        credentials: &'a Credentials,
        receive: ReceiveGate,
    }

    impl<'a> TlsState<'a> {
        pub fn new(credentials: &'a Credentials) -> Self {
            Self {
                credentials,
                receive: ReceiveGate::default(),
            }
        }

        pub fn phase(&self) -> u8 {
            if self.credentials.close_behavior.is_some() {
                2
            } else {
                match self.credentials.inputs.get() {
                    0..=2 => 0,
                    3..=4 => 1,
                    _ => 2,
                }
            }
        }

        pub(crate) fn aes_enabled(&self) -> bool {
            self.credentials.aes_enabled
        }

        pub(crate) fn cipher_suite(&self) -> Option<u8> {
            (self.phase() != 0).then_some(self.credentials.negotiated_suite)
        }

        pub(crate) fn receive_gate_open(&self) -> bool {
            self.receive.is_open()
        }

        // Model the public receive results through the application handoff.
        // The driver still uses its real receive gate.
        pub fn input(
            &mut self,
            wire: &[u8],
            output: &mut [u8; RECORD_OUTPUT_CAP],
            app: &mut [u8],
            native: &mut Option<NativeInputReport>,
        ) -> io::Result<Record> {
            *native = None;
            let credentials = self.credentials;
            self.receive.input(wire.len(), app.len(), || {
                let words = Self::model_input(credentials, wire, output, app);
                *native = Some(NativeInputReport {
                    kind: crate::tls_input::NativeInputKind::Records,
                    wire_len: wire.len(),
                    app_capacity: app.len(),
                    words,
                });
                Ok(words)
            })
        }

        fn model_input(
            credentials: &Credentials,
            wire: &[u8],
            output: &mut [u8; RECORD_OUTPUT_CAP],
            app: &mut [u8],
        ) -> [u32; 4] {
            let call = credentials.inputs.get();
            credentials.inputs.set(call + 1);
            assert_eq!(app.len(), REQUEST_CAP);
            if credentials.close_behavior.is_some() {
                assert_eq!(call, 0);
                assert_eq!(wire, CLOSING_INPUT);
                if matches!(
                    credentials.close_behavior,
                    Some(CloseBehavior::AlertOnReceive | CloseBehavior::FailOnReceive)
                ) {
                    return [CLOSING_RECORD_LEN as u32, 0, 0, 2];
                }
                app[..REQUESTS.len()].copy_from_slice(REQUESTS);
                return [CLOSING_RECORD_LEN as u32, 0, REQUESTS.len() as u32, 0];
            }
            let handshake = if credentials.coalesced_finished {
                &COALESCED_WIRE[..]
            } else {
                &WIRE[..]
            };
            match call {
                0 | 1 => {
                    assert_eq!(wire, &WIRE[..credentials.split]);
                    [0; 4]
                }
                2 => {
                    assert_eq!(wire, handshake);
                    output[..FLIGHT.len()].copy_from_slice(&FLIGHT);
                    [FIRST_LEN as u32, FLIGHT.len() as u32, 0, 0]
                }
                3 => {
                    assert_eq!(wire, &handshake[FIRST_LEN..]);
                    [(WIRE.len() - FIRST_LEN) as u32, 0, 0, 0]
                }
                4 if credentials.coalesced_finished => {
                    assert_eq!(wire, &handshake[WIRE.len()..]);
                    [FINISHED_LEN as u32, 0, 0, 0]
                }
                5 if credentials.coalesced_finished => {
                    assert_eq!(wire, APPLICATION_PREFIX);
                    [0; 4]
                }
                _ => unreachable!(),
            }
        }

        pub fn close(
            &mut self,
            output: &mut [u8; RECORD_OUTPUT_CAP],
            native: &mut Option<u32>,
        ) -> io::Result<usize> {
            self.credentials
                .close_calls
                .set(self.credentials.close_calls.get() + 1);
            match self.credentials.close_behavior.unwrap() {
                CloseBehavior::Alert | CloseBehavior::AlertOnReceive => {
                    *native = Some(CLOSE_ALERT.len() as u32);
                    output[..CLOSE_ALERT.len()].copy_from_slice(&CLOSE_ALERT);
                    Ok(CLOSE_ALERT.len())
                }
                CloseBehavior::Empty => {
                    *native = Some(0);
                    Ok(0)
                }
                CloseBehavior::FailOnReceive | CloseBehavior::FailOnRetirement => {
                    *native = Some(25);
                    Err(io::ErrorKind::BrokenPipe.into())
                }
                CloseBehavior::FailOnSeal => unreachable!("failed seal aborts before close"),
            }
        }

        pub fn seal(
            &mut self,
            plain: &[u8],
            output: &mut [u8; RECORD_OUTPUT_CAP],
            native: &mut Option<u32>,
        ) -> io::Result<usize> {
            assert!(self.credentials.close_behavior.is_some());
            assert_eq!(
                plain.split_at(RESPONSE_HEADER.len()),
                (RESPONSE_HEADER, RESPONSE_BODY)
            );
            if matches!(
                self.credentials.close_behavior,
                Some(CloseBehavior::FailOnSeal)
            ) {
                *native = Some(0);
                return Err(io::ErrorKind::ConnectionAborted.into());
            }
            *native = Some(SEALED_RESPONSE.len() as u32);
            output[..SEALED_RESPONSE.len()].copy_from_slice(&SEALED_RESPONSE);
            Ok(SEALED_RESPONSE.len())
        }
    }

    pub fn request(
        request: &[u8],
        site: &Site,
        header: &mut [u8; HEADER_CAP],
        native: &mut Option<NativeHttpReport>,
    ) -> io::Result<Option<Reply>> {
        assert_eq!(request, REQUESTS);
        header[..RESPONSE_HEADER.len()].copy_from_slice(RESPONSE_HEADER);
        let (entries, blob) = site.as_parts();
        *native = Some(NativeHttpReport {
            request_len: request.len() as u32,
            entry_count: (entries.len() / 4) as u32,
            blob_len: blob.len() as u32,
            words: [
                1, CLOSING_HEAD.len() as u32, RESPONSE_HEADER.len() as u32,
                0, RESPONSE_BODY.len() as u32, 1, 0, 0, 0, 0,
            ],
        });
        Ok(Some(Reply {
            consumed: CLOSING_HEAD.len(),
            header_len: RESPONSE_HEADER.len(),
            body: 0..RESPONSE_BODY.len(),
            close: true,
        }))
    }
}

struct Socket {
    split: usize,
    wire: &'static [u8],
    first_write: usize,
    reads: u8,
    writes: u8,
}

impl Read for Socket {
    fn read(&mut self, free: &mut [u8]) -> io::Result<usize> {
        let call = self.reads;
        self.reads += 1;
        let bytes = match call {
            0 => &self.wire[..self.split],
            1 => return Err(io::ErrorKind::WouldBlock.into()),
            2 => &self.wire[self.split..],
            _ => unreachable!(),
        };
        free[..bytes.len()].copy_from_slice(bytes);
        Ok(bytes.len())
    }
}

impl Write for Socket {
    fn write(&mut self, pending: &[u8]) -> io::Result<usize> {
        let call = self.writes;
        self.writes += 1;
        match call {
            0 => {
                assert_eq!(pending, &FLIGHT);
                Ok(self.first_write)
            }
            1 => {
                assert_eq!(pending, &FLIGHT[self.first_write..]);
                Err(io::ErrorKind::WouldBlock.into())
            }
            2 => {
                assert_eq!(pending, &FLIGHT[self.first_write..]);
                Ok(pending.len())
            }
            _ => unreachable!(),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        unreachable!()
    }
}

impl ConnectionSocket for Socket {
    fn half_close(&self) -> io::Result<()> {
        unreachable!()
    }
}

fn assert_partial_input_wake(
    connection: &mut Connection<'_, Socket>,
    credentials: &core::Credentials,
    scratch: &mut [u8; core::MAX_PLAINTEXT],
) {
    let first = observe_prefix_wake(connection, scratch, false);
    assert!(matches!(first, Ok(Interest::Read)));
    assert_eq!(credentials.inputs.get(), 1);
    assert_eq!(connection.socket.reads, 1);
    assert_eq!(connection.socket.writes, 0);
}

fn check_tls_iteration(snapshot: DriveSnapshot, action: DriveAction, tls: &TlsIteration<'_>) {
    assert!(!tls.lingering);
    if action == DriveAction::ReceiveTls {
        assert!(tls.gate_open);
    }
    assert_eq!(tls.suite.is_some(), tls.native_phase != 0);
    if let Some(suite) = tls.suite {
        assert!(suite == 3 || (suite == 1 && tls.aes_enabled));
    }
    let (phase, remaining) = match (tls.reply, tls.response) {
        (Some(reply), Some((head, body))) => {
            assert!((1..=tls.request.unwrap().len()).contains(&reply.consumed));
            assert_eq!(head.len(), reply.header_len);
            assert_eq!(body.len(), reply.body.len());
            assert!(!tls.closing);
            (DrivePhase::Serving, head.len() + body.len() - tls.sent)
        }
        (None, None) => {
            assert_eq!(tls.sent, 0);
            let phase = if tls.closing {
                DrivePhase::Closing
            } else if tls.parse_pending {
                DrivePhase::NeedsParse
            } else {
                DrivePhase::Serving
            };
            (phase, 0)
        }
        _ => panic!("an active reply must have checked header and body bytes"),
    };
    assert!(snapshot.tls_enabled);
    assert_eq!(snapshot.reply_active, tls.reply.is_some());
    assert_eq!(
        snapshot.progress,
        DriveProgress {
            wire_pending: tls.wire.unwrap().len(),
            request_pending: tls.request.unwrap().len(),
            phase,
            response_remaining: remaining,
            output_pending: tls.queued.len(),
        }
    );
    assert_eq!(
        action,
        snapshot.progress.next_action(true, snapshot.reply_active)
    );
}

fn observe_prefix_wake(
    connection: &mut Connection<'_, Socket>,
    scratch: &mut [u8; core::MAX_PLAINTEXT],
    retry: bool,
) -> io::Result<Interest> {
    let prefix = &WIRE[..connection.socket.split];
    let previous_activity = connection.activity().0;
    let mut count = 0;
    let mut iterations = 0;
    let mut read_activity = None;
    let result = connection.drive_observed(true, &site::Site, scratch, |event| {
        match (count, event) {
            (1, DriveObservation::Iteration { snapshot, action, tls }) => {
                check_tls_iteration(snapshot, action, &tls);
                assert_eq!(action, DriveAction::ReceiveTls);
                assert_eq!(tls.native_phase, 0);
                assert_eq!(tls.registered, Interest::Read);
                assert_eq!(tls.wire, Some(prefix));
                assert_eq!(Some(tls.last_activity), read_activity);
                assert_eq!(tls.request, Some(&[][..]));
                assert!(tls.queued.is_empty());
                iterations += 1;
                return;
            }
            (0, DriveObservation::Read { target: ReadTarget::Wire, read, last_activity }) => {
                assert_eq!(read.capacity, tls_input::RECORD_INPUT_CAP);
                assert_eq!(read.pending, Some(prefix));
                read_activity = Some(last_activity);
                if retry {
                    assert!(matches!(read.transfer, TransferObservation::Retry));
                    assert_eq!(last_activity, previous_activity);
                } else {
                    assert!(matches!(read.transfer, TransferObservation::Transferred(bytes) if bytes == prefix));
                    assert!(last_activity >= previous_activity);
                }
            }
            (1, DriveObservation::ReceiveTls {
                phase_before: 0,
                phase_after: 0,
                suite_before: None,
                suite_after: None,
                result: Ok(ReceiveStep::NeedMore),
                gate_open_before: true, gate_open_after: true,
                native,
                fallback_close_word: None,
                spans: ReceiveSpans { pending_wire, application: [], output: [], pending_request: [], closing: false },
            }) => {
                assert_eq!(pending_wire, prefix);
                assert_native_input(native, prefix.len(), [0; 4]);
            }
            (position, other) => panic!("unexpected observation {position}: {other:?}"),
        }
        count += 1;
    });
    assert_eq!(count, 2);
    assert_eq!(iterations, 1);
    result
}

fn check_fragmented_input(
    split: usize,
    first_write: usize,
    coalesced_finished: bool,
    aes_enabled: bool,
    negotiated_suite: u8,
) {
    let suite = Some(negotiated_suite);
    let credentials = core::Credentials {
        aes_enabled,
        negotiated_suite,
        split,
        inputs: Default::default(),
        close_behavior: None,
        close_calls: Default::default(),
        coalesced_finished,
    };
    let wire = if coalesced_finished {
        &COALESCED_WIRE[..]
    } else {
        &WIRE[..]
    };
    let socket = Socket {
        split,
        wire,
        first_write,
        reads: 0,
        writes: 0,
    };
    let mut connection = Connection::new(socket, Some(&credentials));
    let mut scratch = [0; core::MAX_PLAINTEXT];

    assert_partial_input_wake(&mut connection, &credentials, &mut scratch);

    let read_ready = SocketReady {
        readable: true,
        writable: false,
        hung_up: false,
    };
    let retry = dispatch_socket_event(
        &mut connection,
        Interest::Read,
        read_ready,
        |conn, readable| {
            assert!(readable);
            observe_prefix_wake(conn, &mut scratch, true)
        },
        |_, _| unreachable!("read interest is unchanged"),
    );
    assert_eq!(retry, DispatchOutcome::InterestUnchanged);
    assert_eq!(credentials.inputs.get(), 2);
    assert_eq!(connection.socket.reads, 2);
    assert_eq!(connection.socket.writes, 0);

    let mut count = 0;
    let mut iterations = 0;
    let completion = dispatch_socket_event(
        &mut connection,
        Interest::Read,
        read_ready,
        |conn, readable| {
            conn.drive_observed(readable, &site::Site, &mut scratch, |event| {
                match (count, event) {
                    (
                        position,
                        DriveObservation::Iteration {
                            snapshot,
                            action,
                            tls,
                        },
                    ) => {
                        check_tls_iteration(snapshot, action, &tls);
                        assert_eq!(tls.aes_enabled, aes_enabled);
                        let expected_suite = if tls.native_phase == 0 { None } else { suite };
                        assert_eq!(tls.suite, expected_suite);
                        let (phase, wire, queued, expected_action) = match position {
                            1 => (0, wire, &[][..], DriveAction::ReceiveTls),
                            2 => (1, &wire[FIRST_LEN..], &FLIGHT[..], DriveAction::WriteTls),
                            3 => (
                                1,
                                &wire[FIRST_LEN..],
                                &FLIGHT[first_write..],
                                DriveAction::WriteTls,
                            ),
                            _ => panic!("unexpected iteration at {position}"),
                        };
                        assert_eq!(tls.native_phase, phase);
                        assert_eq!(tls.registered, Interest::Read);
                        assert_eq!(tls.wire, Some(wire));
                        assert_eq!(tls.queued, queued);
                        assert_eq!(action, expected_action);
                        iterations += 1;
                        return;
                    }
                    (
                        0,
                        DriveObservation::Read {
                            target: ReadTarget::Wire,
                            read:
                                ReadObservation {
                                    capacity: tls_input::RECORD_INPUT_CAP,
                                    pending: Some(pending),
                                    transfer: TransferObservation::Transferred(bytes),
                                },
                            ..
                        },
                    ) => {
                        assert_eq!(pending, wire);
                        assert_eq!(bytes, &wire[split..]);
                    }
                    (
                        1,
                        DriveObservation::ReceiveTls {
                            phase_before: 0,
                            phase_after: 1,
                            suite_before: None,
                            suite_after,
                            gate_open_before: true,
                            gate_open_after: true,
                            native,
                            fallback_close_word: None,
                            result: Ok(ReceiveStep::Progress { record, queued }),
                            spans:
                                ReceiveSpans {
                                    pending_wire,
                                    application: [],
                                    output,
                                    pending_request: [],
                                    closing: false,
                                },
                        },
                    ) => {
                        assert_eq!(suite_after, suite);
                        assert_native_input(
                            native,
                            wire.len(),
                            [FIRST_LEN as u32, FLIGHT.len() as u32, 0, 0],
                        );
                        assert_eq!(record.consumed, FIRST_LEN);
                        assert_eq!(record.output, FLIGHT.len());
                        assert_eq!(record.app, 0);
                        assert_eq!(record.disposition, tls_input::Disposition::Continue);
                        assert_eq!(*queued, FLIGHT.len());
                        assert_eq!(pending_wire, &wire[FIRST_LEN..]);
                        assert_eq!(output, &FLIGHT);
                    }
                    (
                        2,
                        DriveObservation::WriteTls {
                            write:
                                WriteObservation {
                                    offered,
                                    remaining,
                                    transfer: TransferObservation::Transferred(bytes),
                                },
                            ..
                        },
                    ) => {
                        assert_eq!(offered, &FLIGHT);
                        assert_eq!(bytes, &FLIGHT[..first_write]);
                        assert_eq!(remaining, &FLIGHT[first_write..]);
                    }
                    (
                        3,
                        DriveObservation::WriteTls {
                            write:
                                WriteObservation {
                                    offered,
                                    remaining,
                                    transfer: TransferObservation::Retry,
                                },
                            ..
                        },
                    ) => {
                        assert_eq!(offered, &FLIGHT[first_write..]);
                        assert_eq!(remaining, offered);
                    }
                    (position, other) => panic!("unexpected observation {position}: {other:?}"),
                }
                count += 1;
            })
        },
        |_, interest| {
            assert_eq!(interest, Interest::Write);
            Ok(())
        },
    );
    assert_eq!(
        completion,
        DispatchOutcome::InterestChanged(Interest::Write)
    );
    connection.interest = Interest::Write;
    assert_eq!(count, 4);
    assert_eq!(iterations, 3);
    assert_eq!(credentials.inputs.get(), 3);
    assert_eq!(connection.socket.reads, 3);
    assert_eq!(connection.socket.writes, 2);

    let stale = dispatch_socket_event(
        &mut connection,
        Interest::Write,
        read_ready,
        |conn, readable| conn.drive(readable, &site::Site, &mut scratch),
        |_, _| unreachable!("write interest is unchanged"),
    );
    assert_eq!(stale, DispatchOutcome::Ignored);
    assert_eq!(credentials.inputs.get(), 3);
    assert_eq!(connection.socket.reads, 3);
    assert_eq!(connection.socket.writes, 2);

    let before_writable_wake = connection.activity().0;
    let mut count = 0;
    let mut iterations = 0;
    let drained = dispatch_socket_event(
        &mut connection,
        Interest::Write,
        SocketReady {
            readable: true,
            writable: true,
            hung_up: false,
        },
        |conn, readable| {
            conn.drive_observed(readable, &site::Site, &mut scratch, |event| {
                match (count, event) {
                    (
                        position,
                        DriveObservation::Iteration {
                            snapshot,
                            action,
                            tls,
                        },
                    ) => {
                        check_tls_iteration(snapshot, action, &tls);
                        assert_eq!(tls.aes_enabled, aes_enabled);
                        let expected_suite = if tls.native_phase == 0 { None } else { suite };
                        assert_eq!(tls.suite, expected_suite);
                        let (phase, pending, queued, expected_action) = match position {
                            1 => (
                                1,
                                &wire[FIRST_LEN..],
                                &FLIGHT[first_write..],
                                DriveAction::WriteTls,
                            ),
                            2 => (1, &wire[FIRST_LEN..], &[][..], DriveAction::ReceiveTls),
                            3 => (1, &wire[WIRE.len()..], &[][..], DriveAction::ReceiveTls),
                            4 if coalesced_finished => {
                                (2, &wire[FINISHED_END..], &[][..], DriveAction::ReceiveTls)
                            }
                            _ => panic!("unexpected resumed iteration at {position}"),
                        };
                        assert_eq!(tls.native_phase, phase);
                        assert_eq!(tls.registered, Interest::Write);
                        assert_eq!(tls.wire, Some(pending));
                        assert_eq!(tls.queued, queued);
                        assert_eq!(action, expected_action);
                        iterations += 1;
                        return;
                    }
                    (
                        0,
                        DriveObservation::Read {
                            target: ReadTarget::Wire,
                            read:
                                ReadObservation {
                                    capacity: tls_input::RECORD_INPUT_CAP,
                                    pending: Some(pending),
                                    transfer: TransferObservation::Skipped,
                                },
                            last_activity,
                        },
                    ) => {
                        assert_eq!(pending, &wire[FIRST_LEN..]);
                        assert_eq!(last_activity, before_writable_wake);
                    }
                    (
                        1,
                        DriveObservation::WriteTls {
                            write:
                                WriteObservation {
                                    offered,
                                    remaining,
                                    transfer: TransferObservation::Transferred(bytes),
                                },
                            ..
                        },
                    ) => {
                        assert_eq!(offered, &FLIGHT[first_write..]);
                        assert_eq!(bytes, offered);
                        assert!(remaining.is_empty());
                    }
                    (
                        2,
                        DriveObservation::ReceiveTls {
                            phase_before: 1,
                            phase_after: 1,
                            suite_before,
                            suite_after,
                            gate_open_before: true,
                            gate_open_after: true,
                            native,
                            fallback_close_word: None,
                            result: Ok(ReceiveStep::Progress { record, queued: 0 }),
                            spans:
                                ReceiveSpans {
                                    pending_wire,
                                    application: [],
                                    output: [],
                                    pending_request: [],
                                    closing: false,
                                },
                        },
                    ) => {
                        assert_eq!((suite_before, suite_after), (suite, suite));
                        assert_native_input(
                            native,
                            wire.len() - FIRST_LEN,
                            [(WIRE.len() - FIRST_LEN) as u32, 0, 0, 0],
                        );
                        assert_eq!(record.consumed, WIRE.len() - FIRST_LEN);
                        assert_eq!((record.output, record.app), (0, 0));
                        assert_eq!(record.disposition, tls_input::Disposition::Continue);
                        assert_eq!(pending_wire, &wire[WIRE.len()..]);
                    }
                    (
                        3,
                        DriveObservation::ReceiveTls {
                            phase_before: 1,
                            phase_after: 1,
                            suite_before,
                            suite_after,
                            gate_open_before: true,
                            gate_open_after: true,
                            native: None,
                            fallback_close_word: None,
                            result: Ok(ReceiveStep::EmptyInput),
                            spans:
                                ReceiveSpans {
                                    pending_wire: [],
                                    application: [],
                                    output: [],
                                    pending_request: [],
                                    closing: false,
                                },
                        },
                    ) if !coalesced_finished => {
                        assert_eq!((suite_before, suite_after), (suite, suite));
                    }
                    (
                        3,
                        DriveObservation::ReceiveTls {
                            phase_before: 1,
                            phase_after: 2,
                            suite_before,
                            suite_after,
                            gate_open_before: true,
                            gate_open_after: true,
                            native,
                            fallback_close_word: None,
                            result: Ok(ReceiveStep::Progress { record, queued: 0 }),
                            spans:
                                ReceiveSpans {
                                    pending_wire,
                                    application: [],
                                    output: [],
                                    pending_request: [],
                                    closing: false,
                                },
                        },
                    ) if coalesced_finished => {
                        assert_eq!((suite_before, suite_after), (suite, suite));
                        assert_native_input(
                            native,
                            wire.len() - WIRE.len(),
                            [FINISHED_LEN as u32, 0, 0, 0],
                        );
                        assert_eq!(record.consumed, FINISHED_LEN);
                        assert_eq!((record.output, record.app), (0, 0));
                        assert_eq!(record.disposition, tls_input::Disposition::Continue);
                        assert_eq!(pending_wire, APPLICATION_PREFIX);
                    }
                    (
                        4,
                        DriveObservation::ReceiveTls {
                            phase_before: 2,
                            phase_after: 2,
                            suite_before,
                            suite_after,
                            gate_open_before: true,
                            gate_open_after: true,
                            native,
                            fallback_close_word: None,
                            result: Ok(ReceiveStep::NeedMore),
                            spans:
                                ReceiveSpans {
                                    pending_wire,
                                    application: [],
                                    output: [],
                                    pending_request: [],
                                    closing: false,
                                },
                        },
                    ) if coalesced_finished => {
                        assert_eq!((suite_before, suite_after), (suite, suite));
                        assert_native_input(native, APPLICATION_PREFIX.len(), [0; 4]);
                        assert_eq!(pending_wire, APPLICATION_PREFIX);
                    }
                    (position, other) => panic!("unexpected observation {position}: {other:?}"),
                }
                count += 1;
            })
        },
        |_, interest| {
            assert_eq!(interest, Interest::Read);
            Ok(())
        },
    );
    assert_eq!(drained, DispatchOutcome::InterestChanged(Interest::Read));
    assert_eq!(count, if coalesced_finished { 5 } else { 4 });
    assert_eq!(iterations, if coalesced_finished { 4 } else { 3 });
    assert_eq!(
        credentials.inputs.get(),
        if coalesced_finished { 6 } else { 4 }
    );
    assert_eq!(connection.socket.reads, 3);
    assert_eq!(connection.socket.writes, 3);
}

#[test]
fn driver_preserves_fragmented_and_coalesced_input_through_write_backpressure() {
    for split in 1..FIRST_LEN {
        for first_write in 1..FLIGHT.len() {
            for (aes_enabled, suite) in [(false, 3), (true, 1), (true, 3)] {
                check_fragmented_input(split, first_write, false, aes_enabled, suite);
            }
        }
    }
}

#[test]
fn finished_passes_the_coalesced_application_prefix_to_the_same_wake() {
    for (aes_enabled, suite) in [(false, 3), (true, 1), (true, 3)] {
        check_fragmented_input(4, 3, true, aes_enabled, suite);
    }
}

#[derive(Default)]
struct ClosingSocket {
    emits_alert: bool,
    alert_only: bool,
    reads: u8,
    writes: u8,
    write_fails: bool,
    half_closed: Cell<bool>,
    shutdown_fails: bool,
    shutdown_attempted: Cell<bool>,
}

impl Read for ClosingSocket {
    fn read(&mut self, free: &mut [u8]) -> io::Result<usize> {
        let bytes = if self.reads == 0 {
            CLOSING_INPUT
        } else {
            assert!(self.half_closed.get());
            assert_eq!(free.len(), 1024);
            b"discard"
        };
        self.reads += 1;
        free[..bytes.len()].copy_from_slice(bytes);
        Ok(bytes.len())
    }
}

impl Write for ClosingSocket {
    fn write(&mut self, pending: &[u8]) -> io::Result<usize> {
        assert!(!self.half_closed.get());
        let call = self.writes;
        self.writes += 1;
        let (bytes, step): (&[u8], u8) = if self.alert_only {
            (&CLOSE_ALERT, call)
        } else if call < 3 {
            (&SEALED_RESPONSE, call)
        } else {
            assert!(self.emits_alert);
            (&CLOSE_ALERT, call - 3)
        };
        match step {
            0 => {
                assert_eq!(pending, bytes);
                Ok(3)
            }
            1 => {
                assert_eq!(pending, &bytes[3..]);
                if self.write_fails {
                    Err(io::ErrorKind::BrokenPipe.into())
                } else {
                    Err(io::ErrorKind::WouldBlock.into())
                }
            }
            2 => {
                assert_eq!(pending, &bytes[3..]);
                Ok(pending.len())
            }
            _ => unreachable!(),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        unreachable!()
    }
}

impl ConnectionSocket for ClosingSocket {
    fn half_close(&self) -> io::Result<()> {
        let expected_writes = if self.emits_alert && !self.alert_only {
            6
        } else {
            3
        };
        assert_eq!(self.writes, expected_writes);
        assert!(!self.shutdown_attempted.replace(true));
        if self.shutdown_fails {
            return Err(io::ErrorKind::NotConnected.into());
        }
        assert!(!self.half_closed.replace(true));
        Ok(())
    }
}

fn check_guard_operation(guard: &mut Option<DriveAction>, event: &DriveObservation<'_>) {
    let action = match event {
        DriveObservation::Iteration { action, .. } => {
            assert!(guard.replace(*action).is_none());
            return;
        }
        DriveObservation::Read { .. } => {
            assert!(guard.is_none());
            return;
        }
        DriveObservation::WriteTls { .. } => DriveAction::WriteTls,
        DriveObservation::ReceiveTls { .. } => DriveAction::ReceiveTls,
        DriveObservation::ParseRequest { .. } => DriveAction::ParseRequest,
        DriveObservation::SealReply { .. } | DriveObservation::RetireReply { .. } => {
            DriveAction::Respond
        }
        DriveObservation::HalfClose { .. } => DriveAction::Linger,
    };
    assert_eq!(guard.take(), Some(action));
}

#[test]
fn driver_half_closes_after_the_response_and_any_close_alert_drain() {
    for emits_alert in [true, false] {
        let credentials = core::Credentials {
            aes_enabled: false,
            negotiated_suite: 3,
            split: 0,
            inputs: Cell::new(0),
            close_behavior: Some(if emits_alert {
                CloseBehavior::Alert
            } else {
                CloseBehavior::Empty
            }),
            close_calls: Cell::new(0),
            coalesced_finished: false,
        };
        let socket = ClosingSocket {
            emits_alert,
            ..Default::default()
        };
        let mut connection = Connection::new(socket, Some(&credentials));
        let mut scratch = [0; core::MAX_PLAINTEXT];

        let mut observations = 0;
        let mut iterations = 0;
        let mut guard = None;
        assert!(matches!(
            connection.drive_observed(true, &site::Site, &mut scratch, |observation| {
                check_guard_operation(&mut guard, &observation);
                match (observations, observation) {
                    (
                        position,
                        DriveObservation::Iteration {
                            snapshot,
                            action,
                            tls,
                        },
                    ) => {
                        check_tls_iteration(snapshot, action, &tls);
                        assert_eq!(tls.native_phase, 2);
                        assert_eq!(tls.registered, Interest::Read);
                        let (wire, request, queued, expected_action) = match position {
                            1 => (CLOSING_INPUT, &[][..], &[][..], DriveAction::ReceiveTls),
                            2 => (
                                &CLOSING_INPUT[CLOSING_RECORD_LEN..],
                                REQUESTS,
                                &[][..],
                                DriveAction::ParseRequest,
                            ),
                            3 => (
                                &CLOSING_INPUT[CLOSING_RECORD_LEN..],
                                REQUESTS,
                                &[][..],
                                DriveAction::Respond,
                            ),
                            4 => (
                                &CLOSING_INPUT[CLOSING_RECORD_LEN..],
                                REQUESTS,
                                &SEALED_RESPONSE[..],
                                DriveAction::WriteTls,
                            ),
                            5 => (
                                &CLOSING_INPUT[CLOSING_RECORD_LEN..],
                                REQUESTS,
                                &SEALED_RESPONSE[3..],
                                DriveAction::WriteTls,
                            ),
                            _ => panic!("unexpected response iteration at {position}"),
                        };
                        assert_eq!(tls.wire, Some(wire));
                        assert_eq!(tls.request, Some(request));
                        assert_eq!(tls.queued, queued);
                        assert_eq!(action, expected_action);
                        if matches!(action, DriveAction::Respond | DriveAction::WriteTls) {
                            assert_eq!(tls.response, Some((RESPONSE_HEADER, RESPONSE_BODY)));
                            let reply = tls.reply.expect("the native parser selected a reply");
                            assert_eq!(reply.consumed, CLOSING_HEAD.len());
                            assert!(reply.close);
                            let expected_cursor = if action == DriveAction::WriteTls {
                                RESPONSE_HEADER.len() + RESPONSE_BODY.len()
                            } else {
                                0
                            };
                            assert_eq!(tls.sent, expected_cursor);
                        }
                        iterations += 1;
                        return;
                    }
                    (
                        0,
                        DriveObservation::Read {
                            target: ReadTarget::Wire,
                            read:
                                ReadObservation {
                                    transfer: TransferObservation::Transferred(CLOSING_INPUT),
                                    ..
                                },
                            ..
                        },
                    ) => {}
                    (
                        1,
                        DriveObservation::ReceiveTls {
                            phase_before: 2,
                            phase_after: 2,
                            suite_before: Some(3),
                            suite_after: Some(3),
                            gate_open_before: true,
                            gate_open_after: true,
                            native,
                            fallback_close_word: None,
                            result: Ok(ReceiveStep::Progress { record, queued: 0 }),
                            spans:
                                ReceiveSpans {
                                    pending_wire,
                                    application: REQUESTS,
                                    output: [],
                                    pending_request: REQUESTS,
                                    closing: false,
                                },
                        },
                    ) => {
                        assert_native_input(
                            native,
                            CLOSING_INPUT.len(),
                            [CLOSING_RECORD_LEN as u32, 0, REQUESTS.len() as u32, 0],
                        );
                        assert_eq!(record.consumed, CLOSING_RECORD_LEN);
                        assert_eq!((record.output, record.app), (0, REQUESTS.len()));
                        assert_eq!(record.disposition, tls_input::Disposition::Continue);
                        assert_eq!(pending_wire, &CLOSING_INPUT[CLOSING_RECORD_LEN..]);
                    }
                    (
                        2,
                        DriveObservation::ParseRequest {
                            request: Some(REQUESTS),
                            native: Some(report),
                            result: Ok(Some(reply)),
                            selected: Some((RESPONSE_HEADER, RESPONSE_BODY)),
                        },
                    ) => {
                        assert_eq!(report.request_len as usize, REQUESTS.len());
                        assert_eq!(report.entry_count, 0);
                        assert_eq!(report.blob_len as usize, RESPONSE_BODY.len());
                        assert_eq!(
                            report.words,
                            [
                                1, CLOSING_HEAD.len() as u32, RESPONSE_HEADER.len() as u32,
                                0, RESPONSE_BODY.len() as u32, 1, 0, 0, 0, 0,
                            ]
                        );
                        assert_eq!(reply.consumed, CLOSING_HEAD.len());
                        assert_eq!(reply.header_len, RESPONSE_HEADER.len());
                        assert_eq!(reply.body, 0..RESPONSE_BODY.len());
                        assert!(reply.close);
                    }
                    (
                        3,
                        DriveObservation::SealReply {
                            plaintext: Some(plaintext),
                            native_word,
                            result: Ok(()),
                            sent_before: 0,
                            sent_after,
                            output,
                        },
                    ) => {
                        assert_eq!(
                            plaintext.split_at(RESPONSE_HEADER.len()),
                            (RESPONSE_HEADER, RESPONSE_BODY)
                        );
                        assert_eq!(sent_after, plaintext.len());
                        assert_eq!(native_word, Some(SEALED_RESPONSE.len() as u32));
                        assert_eq!(output, SEALED_RESPONSE);
                    }
                    (
                        4,
                        DriveObservation::WriteTls {
                            write:
                                WriteObservation {
                                    offered,
                                    remaining,
                                    transfer: TransferObservation::Transferred(sent),
                                },
                            ..
                        },
                    ) => {
                        assert_eq!(offered, SEALED_RESPONSE);
                        assert_eq!(sent, &SEALED_RESPONSE[..3]);
                        assert_eq!(remaining, &SEALED_RESPONSE[3..]);
                    }
                    (
                        5,
                        DriveObservation::WriteTls {
                            write:
                                WriteObservation {
                                    offered,
                                    remaining,
                                    transfer: TransferObservation::Retry,
                                },
                            ..
                        },
                    ) => {
                        assert_eq!(offered, &SEALED_RESPONSE[3..]);
                        assert_eq!(remaining, offered);
                    }
                    (index, other) => panic!("unexpected response observation {index}: {other:?}"),
                }
                observations += 1;
            }),
            Ok(Interest::Write)
        ));
        assert!(guard.is_none());
        assert_eq!(observations, 6);
        assert_eq!(iterations, 5);
        assert_eq!(connection.socket.writes, 2);
        assert_eq!(credentials.close_calls.get(), 0);
        assert!(!connection.socket.half_closed.get());

        connection.interest = Interest::Write;
        let mut terminal_observations = 0;
        let mut writable_wake = |conn: &mut Connection<'_, ClosingSocket>| {
            dispatch_socket_event(
                conn,
                Interest::Write,
                SocketReady {
                    readable: true,
                    writable: true,
                    hung_up: false,
                },
                |conn, readable| {
                    let mut guard = None;
                    let result =
                        conn.drive_observed(readable, &site::Site, &mut scratch, |observation| {
                            check_guard_operation(&mut guard, &observation);
                            match (terminal_observations, observation) {
                                (
                                    _,
                                    DriveObservation::Iteration {
                                        snapshot,
                                        action,
                                        tls,
                                    },
                                ) => {
                                    check_tls_iteration(snapshot, action, &tls);
                                    assert_eq!(tls.registered, Interest::Write);
                                    if terminal_observations == 0 && action == DriveAction::WriteTls
                                    {
                                        assert_eq!(
                                            tls.wire,
                                            Some(&CLOSING_INPUT[CLOSING_RECORD_LEN..])
                                        );
                                        assert_eq!(tls.request, Some(REQUESTS));
                                        assert_eq!(tls.queued, &SEALED_RESPONSE[3..]);
                                        assert_eq!(
                                            tls.response,
                                            Some((RESPONSE_HEADER, RESPONSE_BODY))
                                        );
                                        assert_eq!(
                                            tls.sent,
                                            RESPONSE_HEADER.len() + RESPONSE_BODY.len()
                                        );
                                    }
                                    if action == DriveAction::Linger {
                                        assert!(tls.closing && tls.queued.is_empty());
                                        assert_eq!(tls.request, Some(REQUESTS));
                                        assert!(tls.reply.is_none());
                                    }
                                    return;
                                }
                                (
                                    _,
                                    DriveObservation::Read {
                                        target: ReadTarget::Wire,
                                        read:
                                            ReadObservation {
                                                transfer: TransferObservation::Skipped,
                                                ..
                                            },
                                        ..
                                    }
                                    | DriveObservation::WriteTls { .. },
                                ) => return,
                                (
                                    0,
                                    DriveObservation::RetireReply {
                                        consumed,
                                        result: Ok(Retirement::Close),
                                        pending_request: REQUESTS,
                                        sent_after: 0,
                                        reply_active: false,
                                        close:
                                            Some(CloseObservation {
                                                result: Ok(length),
                                                native_word,
                                                output,
                                            }),
                                    },
                                ) => {
                                    assert_eq!(consumed, CLOSING_HEAD.len());
                                    let expected = if emits_alert { &CLOSE_ALERT[..] } else { &[] };
                                    assert_eq!(*length, expected.len());
                                    assert_eq!(native_word, Some(expected.len() as u32));
                                    assert_eq!(output, expected);
                                }
                                (
                                    1,
                                    DriveObservation::HalfClose {
                                        result: Ok(Interest::Read),
                                        lingering: true,
                                        ..
                                    },
                                ) => {}
                                (index, other) => {
                                    panic!("unexpected shutdown observation {index}: {other:?}")
                                }
                            }
                            terminal_observations += 1;
                        });
                    assert!(guard.is_none());
                    result
                },
                |_, interest| {
                    assert_eq!(interest, Interest::Read);
                    Ok(())
                },
            )
        };
        let after_response = writable_wake(&mut connection);
        assert_eq!(credentials.close_calls.get(), 1);
        if emits_alert {
            assert_eq!(after_response, DispatchOutcome::InterestUnchanged);
            assert_eq!(connection.socket.writes, 5);
            assert!(!connection.socket.half_closed.get());
            assert_eq!(
                writable_wake(&mut connection),
                DispatchOutcome::InterestChanged(Interest::Read)
            );
        } else {
            assert_eq!(
                after_response,
                DispatchOutcome::InterestChanged(Interest::Read)
            );
            assert_eq!(connection.socket.writes, 3);
        }
        assert_eq!(terminal_observations, 2);
        assert!(connection.socket.half_closed.get());
        assert_eq!(connection.socket.reads, 1);
        connection.interest = Interest::Read;
        let linger_activity = connection.activity().0;
        let mut observations = 0;
        for (event, expected) in [
            (
                SocketReady {
                    readable: false,
                    writable: true,
                    hung_up: false,
                },
                DispatchOutcome::Ignored,
            ),
            (
                SocketReady {
                    readable: true,
                    writable: true,
                    hung_up: false,
                },
                DispatchOutcome::InterestUnchanged,
            ),
            (
                SocketReady {
                    readable: true,
                    writable: true,
                    hung_up: true,
                },
                DispatchOutcome::Hangup,
            ),
        ] {
            let outcome = dispatch_socket_event(
                &mut connection,
                Interest::Read,
                event,
                |conn, readable| {
                    assert_eq!(expected, DispatchOutcome::InterestUnchanged);
                    assert!(readable);
                    conn.drive_observed(readable, &site::Site, &mut scratch, |observation| {
                        let DriveObservation::Read {
                            target: ReadTarget::Linger,
                            read:
                                ReadObservation {
                                    capacity: socket_io::LINGER_READ_CAP,
                                    pending: Some(b"discard"),
                                    transfer: TransferObservation::Transferred(b"discard"),
                                },
                            last_activity,
                        } = observation
                        else {
                            panic!("unexpected linger observation: {observation:?}");
                        };
                        assert_eq!(last_activity, linger_activity);
                        observations += 1;
                    })
                },
                |_, _| unreachable!("linger keeps read interest"),
            );
            assert_eq!(outcome, expected);
            assert_eq!(
                outcome.retained_interest(Interest::Read),
                if event.hung_up {
                    None
                } else {
                    Some(Interest::Read)
                }
            );
        }
        assert_eq!(observations, 1);
        assert_eq!(connection.activity(), (linger_activity, true));
        assert_eq!(connection.socket.reads, 2);
        assert_eq!(credentials.inputs.get(), 1);
        assert_eq!(credentials.close_calls.get(), 1);
    }
}

#[test]
fn driver_distinguishes_shutdown_and_registration_failure() {
    for (emits_alert, shutdown_fails) in
        [(true, true), (true, false), (false, true), (false, false)]
    {
        let credentials = core::Credentials {
            aes_enabled: false,
            negotiated_suite: 3,
            split: 0,
            inputs: Cell::new(0),
            close_behavior: Some(if emits_alert {
                CloseBehavior::Alert
            } else {
                CloseBehavior::Empty
            }),
            close_calls: Cell::new(0),
            coalesced_finished: false,
        };
        let socket = ClosingSocket {
            emits_alert,
            shutdown_fails,
            ..Default::default()
        };
        let mut connection = Connection::new(socket, Some(&credentials));
        let mut scratch = [0; core::MAX_PLAINTEXT];
        let ready = SocketReady {
            readable: true,
            writable: true,
            hung_up: false,
        };
        assert_eq!(
            connection.dispatch(ready, &site::Site, &mut scratch, |_, interest| {
                assert_eq!(interest, Interest::Write);
                Ok(())
            }),
            DispatchOutcome::InterestChanged(Interest::Write)
        );

        let mut shutdown_observations = 0;
        let mut register_attempted = false;
        let mut writable_wake = |conn: &mut Connection<'_, ClosingSocket>| {
            let mut before_write = None;
            let mut before_shutdown = None;
            let mut expected_completion = None;
            let mut reported_completion = None;
            let outcome = conn.dispatch_observed(
                ready, &site::Site, &mut scratch,
                |socket, interest| {
                    assert!(socket.half_closed.get());
                    assert_eq!(interest, Interest::Read);
                    assert!(!register_attempted);
                    register_attempted = true;
                    Err(io::ErrorKind::InvalidInput.into())
                },
                |observation| {
                    assert!(reported_completion.is_none());
                    if expected_completion.is_some() {
                        assert!(matches!(observation, DispatchObservation::Complete { .. }));
                    }
                    match observation {
                        DispatchObservation::Drive(DriveObservation::Iteration {
                            action: DriveAction::WriteTls, tls, ..
                        }) => before_write = Some(tls.last_activity),
                        DispatchObservation::Drive(DriveObservation::Iteration {
                            action: DriveAction::Linger, tls, ..
                        }) => {
                            assert!(!tls.lingering);
                            before_shutdown = Some(tls.last_activity);
                        }
                        DispatchObservation::Drive(DriveObservation::WriteTls {
                            write,
                            last_activity,
                        }) => {
                            let previous = before_write.take().expect("the guard precedes the write");
                            match write.transfer {
                                TransferObservation::Retry => {
                                    assert_eq!(last_activity, previous);
                                    expected_completion = Some(DispatchOutcome::InterestUnchanged);
                                }
                                TransferObservation::Transferred(_) => {
                                    assert!(last_activity >= previous);
                                }
                                other => panic!("unexpected application write result {other:?}"),
                            }
                        }
                        DispatchObservation::Drive(DriveObservation::HalfClose {
                            result, lingering, last_activity,
                        }) => {
                            if shutdown_fails {
                                assert!(matches!(result, Err(error) if error.kind() == io::ErrorKind::NotConnected));
                                assert_eq!(Some(last_activity), before_shutdown);
                                expected_completion = Some(DispatchOutcome::DriveFailed);
                            } else {
                                assert!(matches!(result, Ok(Interest::Read)));
                                assert!(last_activity >= before_shutdown.unwrap());
                                expected_completion = Some(DispatchOutcome::RegistrationFailed(Interest::Read));
                            }
                            assert_eq!(lingering, !shutdown_fails);
                            shutdown_observations += 1;
                        }
                        DispatchObservation::Complete { outcome, retained } => {
                            assert_eq!(Some(outcome), expected_completion);
                            assert_eq!(retained.is_some(), outcome == DispatchOutcome::InterestUnchanged);
                            reported_completion = Some(outcome);
                        }
                        _ => {}
                    }
                },
            );
            assert_eq!(reported_completion, Some(outcome));
            outcome
        };
        if emits_alert {
            assert_eq!(
                writable_wake(&mut connection),
                DispatchOutcome::InterestUnchanged
            );
            assert!(!connection.socket.shutdown_attempted.get());
        }
        let outcome = writable_wake(&mut connection);
        let expected = if shutdown_fails {
            DispatchOutcome::DriveFailed
        } else {
            DispatchOutcome::RegistrationFailed(Interest::Read)
        };
        assert_eq!(outcome, expected);
        assert_eq!(shutdown_observations, 1);
        assert_eq!(outcome.retained_interest(Interest::Write), None);
        assert!(connection.socket.shutdown_attempted.get());
        assert_eq!(connection.socket.half_closed.get(), !shutdown_fails);
        assert_eq!(register_attempted, !shutdown_fails);
        assert_eq!(connection.socket.reads, 1);
        assert_eq!(credentials.inputs.get(), 1);
        assert_eq!(credentials.close_calls.get(), 1);
    }
}

#[test]
fn driver_drops_a_partial_reply_after_write_or_registration_failure() {
    for write_fails in [true, false] {
        let credentials = core::Credentials {
            aes_enabled: false,
            negotiated_suite: 3,
            split: 0,
            inputs: Cell::new(0),
            close_behavior: Some(CloseBehavior::Empty),
            close_calls: Cell::new(0),
            coalesced_finished: false,
        };
        let socket = ClosingSocket {
            write_fails,
            ..Default::default()
        };
        let mut connection = Connection::new(socket, Some(&credentials));
        let mut scratch = [0; core::MAX_PLAINTEXT];
        let mut saw_stop = false;
        let mut registration_attempts = 0;
        let mut captured_completion = None;
        let mut last_write = None;
        let outcome = connection.dispatch_observed(
            SocketReady {
                readable: true,
                writable: false,
                hung_up: false,
            },
            &site::Site,
            &mut scratch,
            |socket, requested| {
                assert_eq!(requested, Interest::Write);
                assert_eq!(socket.writes, 2);
                registration_attempts += 1;
                Err(io::ErrorKind::InvalidInput.into())
            },
            |observation| match observation {
                DispatchObservation::Drive(DriveObservation::WriteTls {
                    write:
                        WriteObservation {
                            offered,
                            remaining,
                            transfer,
                        },
                    last_activity,
                }) => {
                    assert!(!saw_stop);
                    match transfer {
                        TransferObservation::Transferred(bytes) => {
                            assert_eq!(offered, SEALED_RESPONSE);
                            assert_eq!(bytes, &SEALED_RESPONSE[..3]);
                            assert_eq!(remaining, &SEALED_RESPONSE[3..]);
                            last_write = Some(last_activity);
                        }
                        TransferObservation::Retry if !write_fails => {
                            assert_eq!(offered, &SEALED_RESPONSE[3..]);
                            assert_eq!(remaining, offered);
                            assert_eq!(Some(last_activity), last_write);
                            saw_stop = true;
                        }
                        TransferObservation::Failed(error) if write_fails => {
                            assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
                            assert_eq!(offered, &SEALED_RESPONSE[3..]);
                            assert_eq!(remaining, offered);
                            assert_eq!(Some(last_activity), last_write);
                            saw_stop = true;
                        }
                        other => panic!("unexpected write result {other:?}"),
                    }
                }
                DispatchObservation::Complete { outcome, retained } => {
                    assert!(saw_stop);
                    assert!(retained.is_none());
                    captured_completion = Some(outcome);
                }
                _ => {}
            },
        );
        assert!(saw_stop);
        assert_eq!(registration_attempts, usize::from(!write_fails));
        let expected = if write_fails {
            DispatchOutcome::DriveFailed
        } else {
            DispatchOutcome::RegistrationFailed(Interest::Write)
        };
        assert_eq!(outcome, expected);
        assert_eq!(captured_completion, Some(expected));
        assert_eq!(outcome.retained_interest(Interest::Read), None);
        assert_eq!(connection.socket.writes, 2);
        assert_eq!(credentials.close_calls.get(), 0);
        assert!(!connection.socket.shutdown_attempted.get());
    }
}

#[test]
fn driver_retires_the_reply_when_local_close_output_fails() {
    let credentials = core::Credentials {
        aes_enabled: false,
        negotiated_suite: 3,
        split: 0,
        inputs: Cell::new(0),
        close_behavior: Some(CloseBehavior::FailOnRetirement),
        close_calls: Cell::new(0),
        coalesced_finished: false,
    };
    let mut connection = Connection::new(ClosingSocket::default(), Some(&credentials));
    let mut scratch = [0; core::MAX_PLAINTEXT];
    assert!(matches!(
        connection.drive(true, &site::Site, &mut scratch),
        Ok(Interest::Write)
    ));
    connection.interest = Interest::Write;

    let mut terminal_observations = 0;
    let outcome = dispatch_socket_event(
        &mut connection,
        Interest::Write,
        SocketReady {
            readable: true,
            writable: true,
            hung_up: false,
        },
        |conn, readable| {
            assert!(!readable);
            conn.drive_observed(readable, &site::Site, &mut scratch, |observation| {
                match (terminal_observations, observation) {
                    (
                        0,
                        DriveObservation::Read {
                            target: ReadTarget::Wire,
                            read:
                                ReadObservation {
                                    transfer: TransferObservation::Skipped,
                                    ..
                                },
                            ..
                        },
                    ) => return,
                    (
                        0,
                        DriveObservation::Iteration {
                            snapshot,
                            action,
                            tls,
                        },
                    ) => {
                        check_tls_iteration(snapshot, action, &tls);
                        assert!(matches!(
                            action,
                            DriveAction::WriteTls | DriveAction::Respond
                        ));
                        assert_eq!(tls.request, Some(REQUESTS));
                        assert_eq!(tls.sent, RESPONSE_HEADER.len() + RESPONSE_BODY.len());
                        return;
                    }
                    (
                        0,
                        DriveObservation::WriteTls {
                            write:
                                WriteObservation {
                                    offered,
                                    remaining,
                                    transfer: TransferObservation::Transferred(bytes),
                                },
                            ..
                        },
                    ) => {
                        assert_eq!(offered, &SEALED_RESPONSE[3..]);
                        assert_eq!(bytes, offered);
                        assert!(remaining.is_empty());
                        return;
                    }
                    (
                        0,
                        DriveObservation::RetireReply {
                            consumed,
                            result: Ok(Retirement::Close),
                            pending_request: REQUESTS,
                            sent_after: 0,
                            reply_active: false,
                            close:
                                Some(CloseObservation {
                                    result: Err(error),
                                    native_word: Some(25),
                                    output: [],
                                }),
                        },
                    ) => {
                        assert_eq!(consumed, CLOSING_HEAD.len());
                        assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
                    }
                    (index, other) => {
                        panic!("unexpected local close observation {index}: {other:?}")
                    }
                }
                terminal_observations += 1;
            })
        },
        |_, _| unreachable!("failed close output stops before interest registration"),
    );
    assert_eq!(outcome, DispatchOutcome::DriveFailed);
    assert_eq!(outcome.retained_interest(Interest::Write), None);
    assert_eq!(terminal_observations, 1);
    assert_eq!(credentials.close_calls.get(), 1);
    assert_eq!(connection.socket.reads, 1);
    assert_eq!(connection.socket.writes, 3);
    assert!(!connection.socket.shutdown_attempted.get());
}

#[test]
fn retained_dispatch_returns_the_view_used_by_the_next_wake() {
    let credentials = core::Credentials {
        aes_enabled: false,
        negotiated_suite: 3,
        split: 0,
        inputs: Cell::new(0),
        close_behavior: Some(CloseBehavior::Empty),
        close_calls: Cell::new(0),
        coalesced_finished: false,
    };
    let handshake_credentials = core::Credentials {
        aes_enabled: true,
        negotiated_suite: 3,
        split: 0,
        inputs: Cell::new(0),
        close_behavior: None,
        close_calls: Cell::new(0),
        coalesced_finished: false,
    };
    let mut connections = HashMap::new();
    let mut next = 17;
    let mut registered_at = None;
    let mut admitted_at = None;
    for (id, credentials) in [(17, &credentials), (18, &handshake_credentials)] {
        let mut offered = Some(ClosingSocket::default());
        let live = connections.len();
        let mut reports = 0;
        admit_ready(
            &mut connections,
            &mut next,
            || {
                Ok(offered
                    .take()
                    .map_or(AcceptedSocket::QueueDrained, AcceptedSocket::Socket))
            },
            |socket, token, interest| {
                assert_eq!(token, id);
                assert_eq!(interest, Interest::Read);
                assert_eq!(socket.reads, 0);
                if id == 18 {
                    registered_at = Some(clock_now());
                }
                Ok(())
            },
            |socket| Connection::new(socket, Some(credentials)),
            |report| {
                match report.change {
                    AdmissionChange::Registered {
                        id: token,
                        connection,
                    } => {
                        assert_eq!(reports, 0);
                        assert_eq!(token, id);
                        assert_eq!((report.live_before, report.live_after), (live, live + 1));
                        assert_eq!((report.next_before, report.next_after), (id, id + 1));
                        let view = connection.tls_boundary(&site::Site).unwrap();
                        let fixture_phase = if id == 17 { 2 } else { 0 };
                        assert_eq!(
                            (view.native_phase, view.registered),
                            (fixture_phase, Interest::Read)
                        );
                        assert!(view.gate_open && !view.lingering);
                        assert_eq!(view.wire, Some([].as_slice()));
                        assert_eq!(view.request, Some([].as_slice()));
                        assert!(view.queued.is_empty());
                        assert!(!view.closing && !view.parse_pending);
                        assert_eq!(view.sent, 0);
                        assert!(view.reply.is_none() && view.response.is_none());
                        if id == 18 {
                            assert!(view.aes_enabled);
                            assert_eq!(view.suite, None);
                            admitted_at = Some(view.last_activity);
                        }
                    }
                    AdmissionChange::QueueDrained => {
                        assert_eq!(reports, 1);
                        assert_eq!(
                            (report.live_before, report.live_after),
                            (live + 1, live + 1)
                        );
                        assert_eq!((report.next_before, report.next_after), (id + 1, id + 1));
                    }
                    _ => panic!("unexpected admission report"),
                }
                reports += 1;
            },
        )
        .unwrap();
        assert_eq!(reports, 2);
        assert!(connections.contains_key(&id));
    }
    let both = SocketReady {
        readable: true,
        writable: true,
        hung_up: false,
    };
    let mut scratch = [0; core::MAX_PLAINTEXT];
    let mut first_boundary = false;
    let check_initial_view = |view: TlsIteration<'_>| {
        assert_eq!(Some(view.last_activity), admitted_at);
        assert!(view.last_activity >= registered_at.unwrap());
        assert_eq!(view.registered, Interest::Read);
        assert_eq!(view.native_phase, 0);
        assert!(view.aes_enabled);
        assert_eq!(view.suite, None);
        assert_eq!(view.wire, Some(&[][..]));
        assert_eq!(view.request, Some(&[][..]));
        assert!(view.queued.is_empty());
        assert!(view.gate_open && !view.closing && !view.parse_pending && !view.lingering);
        assert!(view.reply.is_none() && view.response.is_none());
        assert_eq!(view.sent, 0);
    };
    let drive = |connection: &mut Connection<'_, ClosingSocket>, ready| {
        connection.dispatch_observed(
            ready,
            &site::Site,
            &mut scratch,
            |_, _| unreachable!("read registration is already installed"),
            |event| match event {
                DispatchObservation::Begin {
                    tls: Some(view), ..
                } => {
                    check_initial_view(view);
                    first_boundary = true;
                }
                DispatchObservation::Complete {
                    outcome: DispatchOutcome::Ignored,
                    retained: Some(view),
                } => {
                    assert!(first_boundary);
                    check_initial_view(view);
                }
                other => panic!("unexpected initial observation {other:?}"),
            },
        )
    };
    let ignored = dispatch_live_socket(
        &mut connections,
        18,
        EPOLL_WRITE,
        |conn| conn.interest,
        drive,
    );
    assert_eq!(ignored.outcome, Some(DispatchOutcome::Ignored));
    assert_eq!(
        (ignored.retained, ignored.live_before, ignored.live_after),
        (Some(Interest::Read), 2, 2)
    );
    let mut suspended_at = None;
    let mut lingered_at = None;
    assert_eq!(
        dispatch_live_socket(
            &mut connections,
            33,
            EPOLL_READ,
            |_| panic!("stale token has no watch"),
            |_, _| panic!("stale token dispatched")
        ),
        SocketDispatchReport {
            id: 33,
            mask: EPOLL_READ,
            live_before: 2,
            live_after: 2,
            outcome: None,
            retained: None
        }
    );
    for (from, to) in [
        (Interest::Read, Interest::Write),
        (Interest::Write, Interest::Read),
    ] {
        let expected = DispatchOutcome::InterestChanged(to);
        let mut boundaries = 0;
        let mut last_write = None;
        let drive = |connection: &mut Connection<'_, ClosingSocket>, ready| {
            connection.dispatch_observed(
                ready,
                &site::Site,
                &mut scratch,
                |socket, watch| {
                    assert_eq!(watch, to);
                    assert_eq!(socket.half_closed.get(), to == Interest::Read);
                    Ok(())
                },
                |event| match event {
                    DispatchObservation::Begin {
                        ready,
                        tls: Some(view),
                    } => {
                        assert_eq!(ready, both);
                        assert_eq!(view.registered, from);
                        assert!(!view.aes_enabled);
                        assert_eq!(view.suite, Some(3));
                        assert!(!view.lingering && !view.parse_pending);
                        if from == Interest::Write {
                            assert_eq!(Some(view.last_activity), suspended_at);
                            assert_eq!(view.wire, Some(&CLOSING_INPUT[CLOSING_RECORD_LEN..]));
                            assert_eq!(view.request, Some(REQUESTS));
                            assert_eq!(view.queued, &SEALED_RESPONSE[3..]);
                            assert_eq!(view.response, Some((RESPONSE_HEADER, RESPONSE_BODY)));
                            assert_eq!(view.sent, RESPONSE_HEADER.len() + RESPONSE_BODY.len());
                        }
                        boundaries += 1;
                    }
                    DispatchObservation::Drive(DriveObservation::Iteration { tls, .. }) => {
                        assert_eq!(tls.registered, from);
                    }
                    DispatchObservation::Drive(DriveObservation::Read {
                        read,
                        last_activity,
                        ..
                    }) if from == Interest::Write => {
                        assert!(matches!(read.transfer, TransferObservation::Skipped));
                        assert_eq!(Some(last_activity), suspended_at);
                        assert_eq!(read.pending, Some(&CLOSING_INPUT[CLOSING_RECORD_LEN..]));
                    }
                    DispatchObservation::Drive(DriveObservation::WriteTls {
                        write,
                        last_activity,
                    }) => match write.transfer {
                        TransferObservation::Transferred(_) => last_write = Some(last_activity),
                        TransferObservation::Retry => {
                            assert_eq!(Some(last_activity), last_write);
                            assert_eq!(write.remaining, write.offered);
                        }
                        other => panic!("unexpected write transfer {other:?}"),
                    },
                    DispatchObservation::Complete {
                        outcome,
                        retained: Some(view),
                    } => {
                        assert_eq!(outcome, expected);
                        assert_eq!(view.registered, to);
                        assert!(!view.aes_enabled);
                        assert_eq!(view.suite, Some(3));
                        assert_eq!(view.wire, Some(&CLOSING_INPUT[CLOSING_RECORD_LEN..]));
                        assert_eq!(view.request, Some(REQUESTS));
                        assert_eq!(view.lingering, to == Interest::Read);
                        assert!(view.gate_open && !view.parse_pending);
                        if to == Interest::Write {
                            assert_eq!(Some(view.last_activity), last_write);
                            assert_eq!(view.queued, &SEALED_RESPONSE[3..]);
                            assert_eq!(view.response, Some((RESPONSE_HEADER, RESPONSE_BODY)));
                            assert_eq!(view.sent, RESPONSE_HEADER.len() + RESPONSE_BODY.len());
                            suspended_at = Some(view.last_activity);
                        } else {
                            assert!(view.queued.is_empty());
                            assert!(view.reply.is_none() && view.response.is_none());
                            assert_eq!(view.sent, 0);
                            assert!(Some(view.last_activity) >= suspended_at);
                            lingered_at = Some(view.last_activity);
                        }
                        boundaries += 1;
                    }
                    DispatchObservation::Drive(_) => {}
                    other => panic!("unexpected socket observation {other:?}"),
                },
            )
        };
        let completed = dispatch_live_socket(
            &mut connections,
            17,
            EPOLL_READ | EPOLL_WRITE,
            |conn| conn.interest,
            drive,
        );
        assert_eq!(completed.outcome, Some(expected));
        assert_eq!(
            (completed.id, completed.mask),
            (17, EPOLL_READ | EPOLL_WRITE)
        );
        assert_eq!(
            (
                completed.retained,
                completed.live_before,
                completed.live_after
            ),
            (Some(to), 2, 2)
        );
        assert_eq!(boundaries, 2);
    }

    let mut observed_removal = false;
    let drive = |connection: &mut Connection<'_, ClosingSocket>, ready| {
        connection.dispatch_observed(
            ready,
            &site::Site,
            &mut scratch,
            |_, _| unreachable!("hangup skips registration"),
            |event| match event {
                DispatchObservation::Begin {
                    tls: Some(view), ..
                } => {
                    assert!(view.lingering && !view.parse_pending);
                    assert_eq!(Some(view.last_activity), lingered_at);
                    assert_eq!(view.wire, Some(&CLOSING_INPUT[CLOSING_RECORD_LEN..]));
                    assert_eq!(view.request, Some(REQUESTS));
                    assert!(
                        view.queued.is_empty() && view.reply.is_none() && view.response.is_none()
                    );
                    assert_eq!(view.sent, 0);
                }
                DispatchObservation::Complete {
                    outcome: DispatchOutcome::Hangup,
                    retained: None,
                } => observed_removal = true,
                other => panic!("unexpected hangup observation {other:?}"),
            },
        )
    };
    let removed = dispatch_live_socket(
        &mut connections,
        17,
        EPOLL_READ | EPOLL_WRITE | EPOLL_HANGUP,
        |conn| conn.interest,
        drive,
    );
    assert_eq!(removed.outcome, Some(DispatchOutcome::Hangup));
    assert_eq!(
        (removed.retained, removed.live_before, removed.live_after),
        (None, 2, 1)
    );
    assert!(observed_removal);
    assert!(!connections.contains_key(&17));
    let stale = dispatch_live_socket(
        &mut connections,
        17,
        EPOLL_WRITE,
        |_| unreachable!("removed socket has no watch"),
        |_, _| unreachable!("removed socket cannot be driven"),
    );
    assert_eq!((stale.live_before, stale.live_after), (1, 1));
    assert_eq!((stale.outcome, stale.retained), (None, None));
    assert_eq!(connections[&18].socket.reads, 0);
    assert_eq!(connections[&18].interest, Interest::Read);
}

#[test]
fn listener_reports_registration_failure_before_leaving_the_batch() {
    let mut connections = HashMap::new();
    let mut next = 1;
    let mut accepts = 0;
    let mut reports = Vec::new();
    let mut listener = |target| {
        assert_eq!(target, PollTarget::Listener);
        admit_ready(
            &mut connections,
            &mut next,
            || {
                accepts += 1;
                assert!(accepts <= 2);
                Ok(AcceptedSocket::Socket(accepts))
            },
            |socket, id, interest| {
                assert_eq!((*socket, interest), (id, Interest::Read));
                if id == 2 {
                    Err(io::ErrorKind::PermissionDenied.into())
                } else {
                    Ok(())
                }
            },
            |socket| socket,
            |report| {
                let (id, admitted) = match report.change {
                    AdmissionChange::Registered { id, connection } => {
                        assert_eq!(*connection, id);
                        (id, true)
                    }
                    AdmissionChange::RegistrationFailed { id } => (id, false),
                    _ => panic!("unexpected admission change"),
                };
                reports.push((
                    id,
                    admitted,
                    report.live_before,
                    report.live_after,
                    report.next_before,
                    report.next_after,
                ));
            },
        )
    };
    let error =
        run_poll_batch([(LISTENER, EPOLL_READ), (1, EPOLL_READ)], &mut listener).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    assert_eq!(reports, [(1, true, 0, 1, 1, 2), (2, false, 1, 1, 2, 3)]);
    assert_eq!(next, 3);
    assert_eq!(connections, HashMap::from([(1, 1)]));
}

#[test]
fn listener_batches_reserve_the_last_tokens_before_exhaustion() {
    let first_token = u64::MAX - ACCEPT_BATCH_CAP as u64;
    let mut next = first_token;
    let mut connections = HashMap::new();
    let mut admissions = 0;
    let mut attempts = 0;
    let mut notifications = 0;
    let mut exhausted = false;
    let error = run_poll_batch(
        [
            (LISTENER, EPOLL_READ),
            (LISTENER, EPOLL_READ),
            (first_token, EPOLL_READ),
        ],
        |target| {
            assert_eq!(target, PollTarget::Listener);
            notifications += 1;
            admit_ready(
                &mut connections,
                &mut next,
                || {
                    attempts += 1;
                    Ok(AcceptedSocket::Socket(attempts))
                },
                |socket, id, interest| {
                    assert_eq!(id, first_token + u64::try_from(*socket - 1).unwrap());
                    assert_eq!(interest, Interest::Read);
                    Ok(())
                },
                |socket| socket,
                |report| match report.change {
                    AdmissionChange::Registered { id, connection } => {
                        assert_eq!(notifications, 1);
                        assert_eq!(
                            (*connection, id),
                            (admissions + 1, first_token + admissions as u64)
                        );
                        assert_eq!(
                            (report.live_before, report.live_after),
                            (admissions, admissions + 1)
                        );
                        assert_eq!((report.next_before, report.next_after), (id, id + 1));
                        admissions += 1;
                    }
                    AdmissionChange::IdsExhausted => {
                        assert_eq!(notifications, 2);
                        assert_eq!(
                            (report.live_before, report.live_after),
                            (ACCEPT_BATCH_CAP, ACCEPT_BATCH_CAP)
                        );
                        assert_eq!(
                            (report.next_before, report.next_after),
                            (u64::MAX, u64::MAX)
                        );
                        exhausted = true;
                    }
                    _ => panic!("unexpected admission report"),
                },
            )
        },
    )
    .unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::Other);
    assert!(exhausted);
    assert_eq!(notifications, 2);
    assert_eq!(admissions, ACCEPT_BATCH_CAP);
    assert_eq!(attempts, ACCEPT_BATCH_CAP + 1);
    assert_eq!(next, u64::MAX);
    assert_eq!(connections.len(), ACCEPT_BATCH_CAP);
    assert_eq!(connections[&(u64::MAX - 1)], ACCEPT_BATCH_CAP);
}

#[test]
fn poll_observations_share_the_token_mask_and_terminal_outcome() {
    let token = (1u64 << 63) | 5;
    let extra_mask = 1u32 << 31;
    let credentials = core::Credentials {
        aes_enabled: false,
        negotiated_suite: 3,
        split: 0,
        inputs: Cell::new(0),
        close_behavior: None,
        close_calls: Cell::new(0),
        coalesced_finished: false,
    };
    let mut connections = HashMap::from([(
        token,
        Box::new(Connection::new(
            ClosingSocket::default(),
            Some(&credentials),
        )),
    )]);
    connections.get_mut(&token).unwrap().interest = Interest::Write;
    let mut scratch = [0; core::MAX_PLAINTEXT];
    let cases = [
        (
            EPOLL_WRITE,
            Some(DispatchOutcome::InterestChanged(Interest::Read)),
            true,
            5,
        ),
        (EPOLL_WRITE, Some(DispatchOutcome::Ignored), true, 2),
        (EPOLL_HANGUP, Some(DispatchOutcome::Hangup), false, 2),
        (EPOLL_READ, None, false, 0),
    ];
    let mut expected = cases.into_iter();
    let dispatch = |target| {
        let (known_mask, outcome, kept, wake_reports) =
            expected.next().expect("one visit per ready event");
        let mask = known_mask | extra_mask;
        assert_eq!(target, PollTarget::Connection { id: token, mask });
        let drives_socket = wake_reports == 5;
        let before = connections.len();
        let mut observed = 0;
        let mut terminal = None;
        dispatch_observed_socket(
            &mut connections,
            token,
            mask,
            &site::Site,
            &mut scratch,
            |_, interest| {
                assert!(drives_socket);
                assert_eq!(interest, Interest::Read);
                Ok(())
            },
            |event| {
                match event {
                    SocketPollObservation::Wake {
                        id,
                        mask: raw,
                        observation,
                    } => {
                        assert_eq!((id, raw), (token, mask));
                        match observation {
                            DispatchObservation::Begin { ready, tls } => {
                                assert_eq!(observed, 0);
                                assert_eq!(
                                    ready,
                                    SocketReady {
                                        readable: false,
                                        writable: known_mask == EPOLL_WRITE,
                                        hung_up: known_mask == EPOLL_HANGUP,
                                    }
                                );
                                let view = tls.expect("the token selects the admitted TLS socket");
                                assert_eq!(
                                    (view.registered, view.native_phase),
                                    (
                                        if drives_socket {
                                            Interest::Write
                                        } else {
                                            Interest::Read
                                        },
                                        0
                                    )
                                );
                                assert_eq!(
                                    (view.wire, view.request, view.queued),
                                    (Some(&[][..]), Some(&[][..]), &[][..])
                                );
                                assert!(!view.lingering);
                            }
                            DispatchObservation::Drive(DriveObservation::Read {
                                target: ReadTarget::Wire,
                                read:
                                    ReadObservation {
                                        transfer: TransferObservation::Skipped,
                                        ..
                                    },
                                ..
                            }) => {
                                assert!(drives_socket);
                                assert_eq!(observed, 1);
                            }
                            DispatchObservation::Drive(DriveObservation::Iteration {
                                snapshot,
                                action: DriveAction::ReceiveTls,
                                tls,
                            }) => {
                                assert!(drives_socket);
                                assert_eq!(observed, 2);
                                check_tls_iteration(snapshot, DriveAction::ReceiveTls, &tls);
                            }
                            DispatchObservation::Drive(DriveObservation::ReceiveTls {
                                result: Ok(ReceiveStep::EmptyInput),
                                ..
                            }) => {
                                assert!(drives_socket);
                                assert_eq!(observed, 3);
                            }
                            DispatchObservation::Complete { outcome, retained } => {
                                assert_eq!(observed + 1, wake_reports);
                                terminal = Some((outcome, retained.map(|view| view.registered)));
                            }
                            other => panic!("unexpected dispatch observation {other:?}"),
                        }
                    }
                    SocketPollObservation::Table(report) => {
                        assert_eq!(observed, wake_reports);
                        assert_eq!((report.id, report.mask), (token, mask));
                        assert_eq!(
                            (report.live_before, report.live_after),
                            (before, usize::from(kept))
                        );
                        assert_eq!(report.outcome, outcome);
                        assert_eq!(report.retained, kept.then_some(Interest::Read));
                        assert_eq!(terminal, report.outcome.map(|end| (end, report.retained)));
                    }
                }
                observed += 1;
            },
        );
        assert_eq!(observed, wake_reports + 1);
        assert_eq!(connections.len(), usize::from(kept));
        Ok(())
    };
    run_poll_batch(
        cases.map(|(known_mask, _, _, _)| (token, known_mask | extra_mask)),
        dispatch,
    )
    .unwrap();
    assert!(expected.next().is_none());
}

#[test]
fn server_loop_reports_waits_and_shutdown_in_execution_order() {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum End {
        Stop,
        WaitError,
        RegisterError,
        InvalidCount,
    }

    struct LoopSocket<'a> {
        dropped: &'a Cell<usize>,
        read_prefix: bool,
    }

    impl Drop for LoopSocket<'_> {
        fn drop(&mut self) {
            self.dropped.set(self.dropped.get() + 1);
        }
    }

    impl Read for LoopSocket<'_> {
        fn read(&mut self, output: &mut [u8]) -> io::Result<usize> {
            if self.read_prefix {
                return Err(io::ErrorKind::WouldBlock.into());
            }
            self.read_prefix = true;
            output[0] = WIRE[0];
            Ok(1)
        }
    }

    impl Write for LoopSocket<'_> {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            unreachable!("there is no queued response")
        }

        fn flush(&mut self) -> io::Result<()> {
            unreachable!("the driver does not flush")
        }
    }

    impl ConnectionSocket for LoopSocket<'_> {
        fn half_close(&self) -> io::Result<()> {
            unreachable!("the loop drops each socket at shutdown")
        }
    }

    struct LoopIo<'a> {
        end: End,
        waits: Cell<usize>,
        accepts: Cell<usize>,
        samples: Cell<usize>,
        dropped: &'a Cell<usize>,
        origin: u128,
    }

    const READY: [(u64, u32); 5] = [
        (LISTENER, EPOLL_READ),
        (1, 0),
        (u64::MAX, EPOLL_READ),
        (1, EPOLL_READ),
        (1, EPOLL_READ),
    ];

    impl<'a> ServerIo for LoopIo<'a> {
        type Socket = LoopSocket<'a>;
        type Event = (u64, u32);

        fn stopping(&self) -> bool {
            self.end == End::Stop && self.waits.get() == 2
        }

        fn wait(&self, storage: &mut [Self::Event; POLL_BATCH_CAP]) -> io::Result<usize> {
            let waited = self.waits.replace(self.waits.get() + 1);
            match (waited, self.end) {
                (0, End::InvalidCount) => Ok(POLL_BATCH_CAP + 1),
                (0, _) => {
                    storage[..READY.len()].copy_from_slice(&READY);
                    Ok(READY.len())
                }
                (1, End::Stop) => Ok(0),
                (1, End::WaitError) => Err(io::ErrorKind::BrokenPipe.into()),
                _ => unreachable!("the loop should have stopped"),
            }
        }

        fn notice(event: &Self::Event) -> (u64, u32) {
            *event
        }

        fn accept(&self) -> io::Result<AcceptedSocket<Self::Socket>> {
            let accepted = self.accepts.replace(self.accepts.get() + 1);
            let limit = if self.end == End::RegisterError { 2 } else { 1 };
            Ok(if accepted < limit {
                AcceptedSocket::Socket(LoopSocket {
                    dropped: self.dropped,
                    read_prefix: false,
                })
            } else {
                AcceptedSocket::QueueDrained
            })
        }

        fn register(&self, _: &Self::Socket, id: u64, interest: Interest) -> io::Result<()> {
            assert_eq!(interest, Interest::Read);
            if id == 1 {
                Ok(())
            } else {
                assert!(id == 2 && self.end == End::RegisterError);
                Err(io::ErrorKind::ConnectionRefused.into())
            }
        }

        fn modify(&self, _: &Self::Socket, _: u64, _: Interest) -> io::Result<()> {
            unreachable!("ignored and stale events leave the watch alone")
        }

        fn now(&self) -> u128 {
            let sample = self.samples.replace(self.samples.get() + 1) as u128;
            self.origin + sample * Duration::from_secs(1).as_nanos()
        }
    }

    let credentials = core::Credentials {
        aes_enabled: true,
        negotiated_suite: 1,
        split: 1,
        inputs: Cell::new(0),
        close_behavior: None,
        close_calls: Cell::new(0),
        coalesced_finished: false,
    };
    for (end, error) in [
        (End::Stop, None),
        (End::WaitError, Some(io::ErrorKind::BrokenPipe)),
        (End::RegisterError, Some(io::ErrorKind::ConnectionRefused)),
        (End::InvalidCount, Some(io::ErrorKind::InvalidData)),
    ] {
        credentials.inputs.set(0);
        let dropped = Cell::new(0);
        let io = LoopIo {
            end,
            waits: Cell::new(0),
            accepts: Cell::new(0),
            samples: Cell::new(0),
            dropped: &dropped,
            origin: clock_now(),
        };
        let site = site::Site;
        let mut storage = [(u64::MAX, EPOLL_HANGUP); POLL_BATCH_CAP];
        let mut scratch = [0; core::MAX_PLAINTEXT];
        let mut trace = Vec::new();
        let mut shutdown_at = None;
        let outcome = ServerLoop::new().run(
            &io,
            &site,
            Some(&credentials),
            &mut storage,
            &mut scratch,
            |position, event| {
                assert_eq!(position, Some(trace.len() as u128));
                let observed = PositionedServerObservation { position, event };
                let receipt = observed.native_call();
                let label = match observed.event {
                    ServerObservation::Started {
                        entries,
                        blob,
                        tls_aes,
                        sampled_at,
                    } => {
                        assert!(std::ptr::eq(entries, site.as_parts().0));
                        assert!(std::ptr::eq(blob, site.as_parts().1));
                        assert_eq!((tls_aes, sampled_at), (Some(true), io.origin));
                        "start"
                    }
                    ServerObservation::WaitReady { storage, count } => {
                        if end == End::InvalidCount {
                            assert_eq!(count, POLL_BATCH_CAP + 1);
                        } else {
                            assert_eq!(storage[..READY.len()], READY);
                            assert!(count == READY.len() || count == 0);
                        }
                        if count == 0 {
                            "empty"
                        } else {
                            "ready"
                        }
                    }
                    ServerObservation::Admission(report) => match report.change {
                        AdmissionChange::Registered {
                            id: 1,
                            connection: Some(view),
                        } => {
                            assert_eq!((report.live_before, report.live_after), (0, 1));
                            assert_eq!((report.next_before, report.next_after), (1, 2));
                            assert!(view.aes_enabled && view.gate_open);
                            assert_eq!((view.native_phase, view.registered), (0, Interest::Read));
                            "accept"
                        }
                        AdmissionChange::QueueDrained => "drained",
                        AdmissionChange::RegistrationFailed { id: 2 } => {
                            assert_eq!((report.live_before, report.live_after), (1, 1));
                            assert_eq!((report.next_before, report.next_after), (2, 3));
                            "bad register"
                        }
                        other => panic!("unexpected admission: {other:?}"),
                    },
                    ServerObservation::Socket(SocketPollObservation::Wake {
                        id: 1,
                        mask: 0,
                        observation: DispatchObservation::Begin { .. },
                    }) => "begin",
                    ServerObservation::Socket(SocketPollObservation::Wake {
                        id: 1,
                        mask: 0,
                        observation:
                            DispatchObservation::Complete {
                                outcome: DispatchOutcome::Ignored,
                                ..
                            },
                    }) => "complete",
                    ServerObservation::Socket(SocketPollObservation::Wake {
                        id: 1,
                        mask: EPOLL_READ,
                        observation,
                    }) => match observation {
                        DispatchObservation::Begin { .. } => "read begin",
                        DispatchObservation::Drive(DriveObservation::Read { read, .. }) => {
                            assert_eq!(read.pending, Some(&WIRE[..1]));
                            "read"
                        }
                        DispatchObservation::Drive(DriveObservation::Iteration {
                            action: DriveAction::ReceiveTls, ..
                        }) => "receive guard",
                        DispatchObservation::Drive(DriveObservation::ReceiveTls {
                            native,
                            result: Ok(ReceiveStep::NeedMore),
                            ..
                        }) => {
                            assert_native_input(native, 1, [0; 4]);
                            assert_eq!(trace.last(), Some(&"receive guard"));
                            assert_eq!(
                                receipt,
                                Some(PositionedNativeCall {
                                    position,
                                    id: 1,
                                    mask: EPOLL_READ,
                                    call: NativeCall::Receive {
                                        input: native.unwrap(),
                                        fallback_close_word: None,
                                    },
                                })
                            );
                            "native receive"
                        }
                        DispatchObservation::Complete {
                            outcome: DispatchOutcome::InterestUnchanged, ..
                        } => "read complete",
                        other => panic!("unexpected readable wake: {other:?}"),
                    },
                    ServerObservation::Socket(SocketPollObservation::Table(report)) => {
                        assert_eq!((report.live_before, report.live_after), (1, 1));
                        match report.id {
                            1 if report.mask == 0 => {
                                assert_eq!(report.outcome, Some(DispatchOutcome::Ignored));
                                "live table"
                            }
                            1 => {
                                assert_eq!(report.mask, EPOLL_READ);
                                assert_eq!(report.outcome, Some(DispatchOutcome::InterestUnchanged));
                                "read table"
                            }
                            u64::MAX => {
                                assert_eq!(report.outcome, None);
                                "stale table"
                            }
                            id => panic!("unexpected table token {id}"),
                        }
                    }
                    ServerObservation::Timer(sampled_at) => {
                        assert_eq!(
                            sampled_at,
                            io.origin + (io.samples.get() - 1) as u128 * 1_000_000_000
                        );
                        "timer"
                    }
                    ServerObservation::Idle(report) => {
                        assert_eq!(report.id, 1);
                        assert!(report.retained && !report.lingering);
                        "idle"
                    }
                    ServerObservation::WaitFailed(error) => {
                        assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
                        "bad wait"
                    }
                    ServerObservation::StopRequested => "stop",
                    ServerObservation::Shutdown {
                        success,
                        sampled_at,
                    } => {
                        assert_eq!(success, error.is_none());
                        assert!(shutdown_at.replace(sampled_at).is_none());
                        "shutdown"
                    }
                    ServerObservation::Dropped(report) => {
                        assert_eq!((report.id, Some(report.sampled_at)), (1, shutdown_at));
                        assert_eq!(dropped.get(), if end == End::RegisterError { 2 } else { 1 });
                        "drop"
                    }
                    other => panic!("unexpected server observation: {other:?}"),
                };
                assert_eq!(receipt.is_some(), label == "native receive");
                trace.push(label);
            },
        );
        assert_eq!(outcome.err().map(|err| err.kind()), error);
        let normal_prefix = [
            "start", "ready", "accept", "drained", "begin", "complete", "live table", "stale table",
            "read begin", "read", "receive guard", "native receive", "read complete", "read table",
            "read begin", "read", "receive guard", "native receive", "read complete", "read table",
        ];
        let suffix = if matches!(end, End::Stop | End::WaitError) {
            assert_eq!(&trace[..normal_prefix.len()], normal_prefix);
            assert_eq!(credentials.inputs.get(), 2);
            &trace[normal_prefix.len()..]
        } else {
            assert_eq!(credentials.inputs.get(), 0);
            &trace[..]
        };
        let expected: &[&str] = match end {
            End::Stop => &[
                "timer",
                "idle",
                "empty",
                "timer",
                "idle",
                "stop",
                "shutdown",
                "drop",
            ],
            End::WaitError => &[
                "timer",
                "idle",
                "bad wait",
                "shutdown",
                "drop",
            ],
            End::RegisterError => &[
                "start",
                "ready",
                "accept",
                "bad register",
                "shutdown",
                "drop",
            ],
            End::InvalidCount => &["start", "ready", "shutdown"],
        };
        assert_eq!(suffix, expected);
    }
}

#[test]
fn sweep_reports_each_socket_and_keeps_only_active_deadlines() {
    let origin = clock_now();
    let sampled_at = origin + Duration::from_secs(16).as_nanos();
    let cases = [
        ((1u64 << 63) | 1, Duration::from_secs(15), false, true),
        (
            2,
            Duration::from_secs(15) + Duration::from_nanos(1),
            false,
            false,
        ),
        (u64::MAX - 1, Duration::from_secs(2), true, true),
        (
            4,
            Duration::from_secs(2) + Duration::from_nanos(1),
            true,
            false,
        ),
    ];
    let mut connections = cases
        .iter()
        .map(|&(id, elapsed, lingering, _)| (id, (sampled_at - elapsed.as_nanos(), lingering)))
        .collect::<HashMap<_, _>>();
    let mut visited = Vec::new();
    sweep_idle(
        &mut connections,
        sampled_at,
        |entry| *entry,
        |report| {
            assert!(!visited.contains(&report.id));
            visited.push(report.id);
            let (_, elapsed, lingering, retained) =
                cases.iter().find(|case| case.0 == report.id).unwrap();
            assert_eq!(report.sampled_at, sampled_at);
            assert_eq!(report.last_activity, sampled_at - elapsed.as_nanos());
            assert_eq!((report.lingering, report.retained), (*lingering, *retained));
        },
    );
    assert_eq!(visited.len(), cases.len());
    for (id, _, _, retained) in cases {
        assert_eq!(connections.contains_key(&id), retained);
    }

    let later = sampled_at + Duration::from_secs(1).as_nanos();
    visited.clear();
    sweep_idle(
        &mut connections,
        later,
        |entry| *entry,
        |report| {
            assert!(!visited.contains(&report.id));
            visited.push(report.id);
            let (_, elapsed, lingering, previously_retained) =
                cases.iter().find(|case| case.0 == report.id).unwrap();
            assert!(previously_retained);
            assert_eq!(report.sampled_at, later);
            assert_eq!(report.last_activity, sampled_at - elapsed.as_nanos());
            assert_eq!(report.lingering, *lingering);
            assert!(!report.retained);
        },
    );
    assert_eq!(visited.len(), cases.iter().filter(|case| case.3).count());
    assert!(connections.is_empty());
}

#[test]
fn shutdown_reports_the_live_tokens_after_dropping_their_connections() {
    struct ConnectionDrop<'a>(&'a Cell<bool>);

    impl Drop for ConnectionDrop<'_> {
        fn drop(&mut self) {
            assert!(!self.0.replace(true));
        }
    }

    let tokens = [1, (1u64 << 63) | 5, u64::MAX - 1];
    let dropped = [Cell::new(false), Cell::new(false), Cell::new(false)];
    let mut connections = tokens
        .into_iter()
        .zip(dropped.iter().map(ConnectionDrop))
        .collect::<HashMap<_, _>>();
    let now = clock_now();
    let mut reported = [false; 3];
    shutdown_live(&mut connections, now, |report| {
        let index = tokens.iter().position(|id| *id == report.id).unwrap();
        assert!(dropped[index].get());
        assert!(!reported[index]);
        assert_eq!(report.sampled_at, now);
        reported[index] = true;
    });
    assert_eq!(reported, [true; 3]);
    assert!(connections.is_empty());
    shutdown_live(&mut connections, now, |_| {
        unreachable!("the drained table has no live sockets")
    });
}

#[test]
fn received_close_alert_is_drained_before_half_close() {
    let credentials = core::Credentials {
        aes_enabled: false,
        negotiated_suite: 3,
        split: 0,
        inputs: Cell::new(0),
        close_behavior: Some(CloseBehavior::AlertOnReceive),
        close_calls: Cell::new(0),
        coalesced_finished: false,
    };
    let socket = ClosingSocket {
        alert_only: true,
        ..Default::default()
    };
    let mut connection = Connection::new(socket, Some(&credentials));
    let mut scratch = [0; core::MAX_PLAINTEXT];
    let ready = SocketReady {
        readable: true,
        writable: true,
        hung_up: false,
    };
    let mut received = false;
    let mut first_actions = Vec::new();
    let outcome = connection.dispatch_observed(
        ready,
        &site::Site,
        &mut scratch,
        |_, interest| {
            assert_eq!(interest, Interest::Write);
            Ok(())
        },
        |event| match event {
            DispatchObservation::Drive(DriveObservation::ReceiveTls {
                phase_before: 2,
                phase_after: 2,
                suite_before: Some(3),
                suite_after: Some(3),
                gate_open_before: true,
                gate_open_after: false,
                native,
                fallback_close_word: Some(24),
                result: Ok(ReceiveStep::Progress { record, queued }),
                spans,
            }) => {
                assert_native_input(
                    native,
                    CLOSING_INPUT.len(),
                    [CLOSING_RECORD_LEN as u32, 0, 0, 2],
                );
                assert_eq!(record.disposition, tls_input::Disposition::Shutdown);
                assert_eq!(record.consumed, CLOSING_RECORD_LEN);
                assert_eq!((record.output, record.app), (0, 0));
                assert_eq!(*queued, CLOSE_ALERT.len());
                assert_eq!(spans.pending_wire, &CLOSING_INPUT[CLOSING_RECORD_LEN..]);
                assert!(spans.application.is_empty() && spans.pending_request.is_empty());
                assert_eq!(spans.output, CLOSE_ALERT);
                assert!(spans.closing);
                received = true;
            }
            DispatchObservation::Drive(DriveObservation::Iteration { action, tls, .. }) => {
                if action == DriveAction::WriteTls {
                    assert!(received && tls.closing && !tls.gate_open);
                }
                first_actions.push(action);
            }
            DispatchObservation::Complete {
                retained: Some(view),
                ..
            } => {
                assert_eq!(view.queued, &CLOSE_ALERT[3..]);
                assert_eq!(view.suite, Some(3));
                assert!(view.closing && !view.lingering && !view.gate_open);
            }
            _ => {}
        },
    );
    assert_eq!(outcome, DispatchOutcome::InterestChanged(Interest::Write));
    assert_eq!(
        first_actions,
        [
            DriveAction::ReceiveTls,
            DriveAction::WriteTls,
            DriveAction::WriteTls
        ]
    );
    assert!(!connection.socket.shutdown_attempted.get());

    let mut final_actions = Vec::new();
    let mut shutdown_at = None;
    let outcome = connection.dispatch_observed(
        ready, &site::Site, &mut scratch,
        |_, interest| { assert_eq!(interest, Interest::Read); Ok(()) },
        |event| match event {
            DispatchObservation::Begin { tls: Some(view), .. } => {
                assert!(!view.gate_open);
                assert_eq!(view.suite, Some(3));
            }
            DispatchObservation::Drive(DriveObservation::Iteration { action, tls, .. }) => {
                assert!(!tls.gate_open);
                final_actions.push(action);
            }
            DispatchObservation::Drive(DriveObservation::WriteTls { write, .. }) => {
                assert!(matches!(write.transfer, TransferObservation::Transferred(bytes) if bytes == &CLOSE_ALERT[3..]));
                assert!(write.remaining.is_empty());
            }
            DispatchObservation::Drive(DriveObservation::HalfClose {
                result: Ok(Interest::Read), lingering: true, last_activity,
            }) => shutdown_at = Some(last_activity),
            DispatchObservation::Complete { retained: Some(view), .. } => {
                assert!(view.lingering && !view.gate_open);
                assert_eq!(Some(view.last_activity), shutdown_at);
            }
            _ => {}
        },
    );
    assert_eq!(outcome, DispatchOutcome::InterestChanged(Interest::Read));
    assert!(shutdown_at.is_some());
    assert_eq!(final_actions, [DriveAction::WriteTls, DriveAction::Linger]);
    assert!(connection.socket.half_closed.get());
    assert_eq!(connection.socket.reads, 1);
    assert_eq!(credentials.inputs.get(), 1);
    assert_eq!(credentials.close_calls.get(), 1);
}

#[test]
fn rejected_seal_leaves_the_reply_cursor_and_queue_unchanged() {
    let credentials = core::Credentials {
        aes_enabled: false,
        negotiated_suite: 3,
        split: 0,
        inputs: Cell::new(0),
        close_behavior: Some(CloseBehavior::FailOnSeal),
        close_calls: Cell::new(0),
        coalesced_finished: false,
    };
    let mut connection = Connection::new(ClosingSocket::default(), Some(&credentials));
    let mut scratch = [0; core::MAX_PLAINTEXT];
    let mut actions = Vec::new();
    let mut selected = false;
    let mut rejected = false;
    let outcome = connection.dispatch_observed(
        SocketReady {
            readable: true,
            writable: false,
            hung_up: false,
        },
        &site::Site,
        &mut scratch,
        |_, _| unreachable!("failed seal aborts before registering interest"),
        |event| match event {
            DispatchObservation::Drive(DriveObservation::Iteration { action, .. }) => {
                actions.push(action)
            }
            DispatchObservation::Drive(DriveObservation::ParseRequest {
                request: Some(REQUESTS),
                result: Ok(Some(reply)),
                selected: Some((RESPONSE_HEADER, RESPONSE_BODY)),
                ..
            }) => {
                assert_eq!(reply.consumed, CLOSING_HEAD.len());
                selected = true;
            }
            DispatchObservation::Drive(DriveObservation::SealReply {
                plaintext: Some(plaintext),
                native_word: Some(0),
                result: Err(error),
                sent_before: 0,
                sent_after: 0,
                output: [],
            }) => {
                assert!(selected);
                assert_eq!(
                    plaintext.split_at(RESPONSE_HEADER.len()),
                    (RESPONSE_HEADER, RESPONSE_BODY)
                );
                assert_eq!(error.kind(), io::ErrorKind::ConnectionAborted);
                rejected = true;
            }
            DispatchObservation::Complete {
                outcome: DispatchOutcome::DriveFailed,
                retained: None,
            } => {
                assert!(rejected);
            }
            _ => {}
        },
    );
    assert_eq!(outcome, DispatchOutcome::DriveFailed);
    assert!(rejected);
    assert_eq!(
        actions,
        [
            DriveAction::ReceiveTls,
            DriveAction::ParseRequest,
            DriveAction::Respond
        ]
    );
    assert_eq!(connection.socket.writes, 0);
    assert!(!connection.socket.shutdown_attempted.get());
    assert_eq!(credentials.close_calls.get(), 0);
}

#[test]
fn driver_retains_committed_receive_when_close_output_fails() {
    let credentials = core::Credentials {
        aes_enabled: false,
        negotiated_suite: 3,
        split: 0,
        inputs: Cell::new(0),
        close_behavior: Some(CloseBehavior::FailOnReceive),
        close_calls: Cell::new(0),
        coalesced_finished: false,
    };
    let mut connection = Connection::new(ClosingSocket::default(), Some(&credentials));
    let mut scratch = [0; core::MAX_PLAINTEXT];
    let mut observations = 0;
    let outcome = dispatch_socket_event(
        &mut connection,
        Interest::Read,
        SocketReady {
            readable: true,
            writable: false,
            hung_up: false,
        },
        |conn, readable| {
            conn.drive_observed(readable, &site::Site, &mut scratch, |observation| {
                match (observations, observation) {
                    (
                        0,
                        DriveObservation::Read {
                            target: ReadTarget::Wire,
                            read:
                                ReadObservation {
                                    transfer: TransferObservation::Transferred(CLOSING_INPUT),
                                    ..
                                },
                            ..
                        },
                    ) => {}
                    (
                        1,
                        DriveObservation::Iteration {
                            action: DriveAction::ReceiveTls,
                            snapshot,
                            tls,
                        },
                    ) => {
                        check_tls_iteration(snapshot, DriveAction::ReceiveTls, &tls);
                        assert_eq!(tls.wire, Some(CLOSING_INPUT));
                    }
                    (
                        2,
                        DriveObservation::ReceiveTls {
                            phase_before: 2,
                            phase_after: 2,
                            suite_before: Some(3),
                            suite_after: Some(3),
                            gate_open_before: true,
                            gate_open_after: false,
                            native,
                            fallback_close_word: Some(25),
                            result: Err(failure),
                            spans:
                                ReceiveSpans {
                                    pending_wire,
                                    application: [],
                                    output: [],
                                    pending_request: [],
                                    closing: false,
                                },
                        },
                    ) => {
                        assert_native_input(
                            native,
                            CLOSING_INPUT.len(),
                            [CLOSING_RECORD_LEN as u32, 0, 0, 2],
                        );
                        let record = failure
                            .committed
                            .expect("the input was committed before close");
                        assert_eq!(record.consumed, CLOSING_RECORD_LEN);
                        assert_eq!(record.disposition, tls_input::Disposition::Shutdown);
                        assert_eq!((record.output, record.app), (0, 0));
                        assert_eq!(pending_wire, &CLOSING_INPUT[CLOSING_RECORD_LEN..]);
                        assert_eq!(failure.error.kind(), io::ErrorKind::BrokenPipe);
                    }
                    (position, other) => {
                        panic!("unexpected receive observation {position}: {other:?}")
                    }
                }
                observations += 1;
            })
        },
        |_, _| unreachable!("a failed receive skips interest registration"),
    );
    assert_eq!(observations, 3);
    assert_eq!(outcome, DispatchOutcome::DriveFailed);
    assert_eq!(outcome.retained_interest(Interest::Read), None);
    assert_eq!(credentials.inputs.get(), 1);
    assert_eq!(credentials.close_calls.get(), 1);
    assert_eq!(connection.socket.writes, 0);
    assert!(!connection.socket.shutdown_attempted.get());
}
