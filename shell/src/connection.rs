use std::io::{self, Read, Write};
use std::ops::ControlFlow;
use std::time::Instant;

use crate::connection_events::{
    dispatch_registered_socket, drive_socket_read, drive_tls_write, live_after_idle, run_drive,
    start_linger, DispatchOutcome, DriveAction, DriveProgress, DriveSnapshot, Interest,
    SocketReady,
};
use crate::core::{self, Credentials, TlsState, HEADER_CAP, MAX_PLAINTEXT};
use crate::site::Site;
use crate::socket_io::{
    parse_request_step, process_tls_input, read_lingering, retire_reply, write_response_once,
    ParseFailure, ReadObservation, ReceiveFailure, ReceiveSpans, ReceiveStep, Reply, Retirement,
    TlsOutput, Transfer, WriteObservation, LINGER_READ_CAP,
};
use crate::tls_input::{RECORD_INPUT_CAP, RECORD_OUTPUT_CAP, REQUEST_CAP};

pub trait ConnectionSocket: Read + Write {
    fn half_close(&self) -> io::Result<()>;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReadTarget {
    Wire,
    Request,
    Linger,
}

#[derive(Debug)]
#[allow(dead_code)] // The verification caller inspects the borrowed state.
pub struct TlsIteration<'a> {
    pub native_phase: u8,
    pub aes_enabled: bool,
    pub suite: Option<u8>,
    pub gate_open: bool,
    pub registered: Interest,
    pub last_activity: Instant,
    pub lingering: bool,
    pub wire: Option<&'a [u8]>,
    pub request: Option<&'a [u8]>,
    pub queued: &'a [u8],
    pub closing: bool,
    pub parse_pending: bool,
    pub sent: usize,
    pub reply: Option<&'a Reply>,
    pub response: Option<(&'a [u8], &'a [u8])>,
}

#[derive(Debug)]
#[allow(dead_code)] // The verification caller consumes these observations.
pub enum DispatchObservation<'a> {
    Begin {
        ready: SocketReady,
        tls: Option<TlsIteration<'a>>,
    },
    Drive(DriveObservation<'a>),
    Complete {
        outcome: DispatchOutcome,
        retained: Option<TlsIteration<'a>>,
    },
}

#[derive(Debug)]
#[allow(dead_code)] // The verification caller inspects the payloads.
pub enum DriveObservation<'a> {
    Iteration {
        snapshot: DriveSnapshot,
        action: DriveAction,
        tls: TlsIteration<'a>,
    },
    Read {
        target: ReadTarget,
        read: ReadObservation<'a>,
        last_activity: Instant,
    },
    WriteTls {
        write: WriteObservation<'a>,
        last_activity: Instant,
    },
    ReceiveTls {
        phase_before: u8,
        phase_after: u8,
        suite_before: Option<u8>,
        suite_after: Option<u8>,
        gate_open_before: bool,
        gate_open_after: bool,
        result: &'a Result<ReceiveStep, ReceiveFailure>,
        spans: ReceiveSpans<'a>,
    },
    ParseRequest {
        request: Option<&'a [u8]>,
        result: &'a Result<Option<Reply>, ParseFailure>,
        selected: Option<(&'a [u8], &'a [u8])>,
    },
    SealReply {
        plaintext: Option<&'a [u8]>,
        result: &'a io::Result<()>,
        sent_before: usize,
        sent_after: usize,
        output: &'a [u8],
    },
    RetireReply {
        consumed: usize,
        result: &'a io::Result<Retirement>,
        pending_request: &'a [u8],
        sent_after: usize,
        reply_active: bool,
    },
    QueueClose {
        result: &'a io::Result<usize>,
        output: &'a [u8],
    },
    HalfClose {
        result: &'a io::Result<Interest>,
        lingering: bool,
        last_activity: Instant,
    },
}

struct TlsIo<'cred> {
    state: TlsState<'cred>,
    rx: Box<[u8; RECORD_INPUT_CAP]>,
    rx_len: usize,
    tx: Box<[u8; RECORD_OUTPUT_CAP]>,
    output: TlsOutput,
}

impl<'cred> TlsIo<'cred> {
    fn new(credentials: &'cred Credentials) -> Self {
        Self {
            state: TlsState::new(credentials),
            rx: Box::new([0; RECORD_INPUT_CAP]),
            rx_len: 0,
            tx: Box::new([0; RECORD_OUTPUT_CAP]),
            output: TlsOutput::default(),
        }
    }
}

pub struct Connection<'cred, S> {
    pub socket: S,
    last: Instant,
    request: [u8; REQUEST_CAP],
    request_len: usize,
    header: [u8; HEADER_CAP],
    reply: Option<Reply>,
    sent: usize,
    lingering: bool,
    tls: Option<TlsIo<'cred>>,
    pub interest: Interest,
}

impl<'cred, S: ConnectionSocket> Connection<'cred, S> {
    pub fn new(socket: S, credentials: Option<&'cred Credentials>) -> Self {
        Self {
            socket,
            last: Instant::now(),
            request: [0; REQUEST_CAP],
            request_len: 0,
            header: [0; HEADER_CAP],
            reply: None,
            sent: 0,
            lingering: false,
            tls: credentials.map(TlsIo::new),
            interest: Interest::Read,
        }
    }

    fn linger(&mut self, observe: &mut impl FnMut(DriveObservation<'_>)) -> io::Result<Interest> {
        let socket = &self.socket;
        let result = start_linger(&mut self.lingering, &mut self.last, Instant::now, || {
            socket.half_close()
        });
        observe(DriveObservation::HalfClose {
            result: &result,
            lingering: self.lingering,
            last_activity: self.last,
        });
        result
    }

    fn tls_view<'a>(&'a self, site: &'a Site, parse_pending: bool) -> Option<TlsIteration<'a>> {
        let tls = self.tls.as_ref()?;
        let reply = self.reply.as_ref();
        Some(TlsIteration {
            native_phase: tls.state.phase(),
            aes_enabled: tls.state.aes_enabled(),
            suite: tls.state.cipher_suite(),
            gate_open: tls.state.receive_gate_open(),
            registered: self.interest,
            last_activity: self.last,
            lingering: self.lingering,
            wire: tls.rx.get(..tls.rx_len),
            request: self.request.get(..self.request_len),
            queued: tls.output.pending_bytes(&tls.tx),
            closing: tls.output.is_closing(),
            parse_pending,
            sent: self.sent,
            reply,
            response: reply
                .and_then(|reply| reply.remaining(&self.header, site.as_parts().1, 0).ok()),
        })
    }

    pub fn dispatch(
        &mut self,
        ready: SocketReady,
        site: &Site,
        scratch: &mut [u8; MAX_PLAINTEXT],
        register: impl FnOnce(&S, Interest) -> io::Result<()>,
    ) -> DispatchOutcome {
        self.dispatch_observed(ready, site, scratch, register, |_| {})
    }

    pub fn dispatch_observed(
        &mut self,
        ready: SocketReady,
        site: &Site,
        scratch: &mut [u8; MAX_PLAINTEXT],
        register: impl FnOnce(&S, Interest) -> io::Result<()>,
        mut observe: impl FnMut(DispatchObservation<'_>),
    ) -> DispatchOutcome {
        observe(DispatchObservation::Begin {
            ready,
            tls: self.tls_view(site, false),
        });
        let outcome = dispatch_registered_socket(
            self,
            |connection| &mut connection.interest,
            ready,
            |connection, readable| {
                connection.drive_observed(readable, site, scratch, |event| {
                    observe(DispatchObservation::Drive(event));
                })
            },
            |connection, interest| register(&connection.socket, interest),
        );
        let retained = if outcome.removes_connection() {
            None
        } else {
            self.tls_view(site, false)
        };
        observe(DispatchObservation::Complete { outcome, retained });
        outcome
    }

    #[cfg(test)]
    pub fn drive(
        &mut self,
        readable: bool,
        site: &Site,
        scratch: &mut [u8; MAX_PLAINTEXT],
    ) -> io::Result<Interest> {
        self.drive_observed(readable, site, scratch, |_| {})
    }

    pub fn drive_observed(
        &mut self,
        readable: bool,
        site: &Site,
        scratch: &mut [u8; MAX_PLAINTEXT],
        mut observe: impl FnMut(DriveObservation<'_>),
    ) -> io::Result<Interest> {
        if self.lingering {
            let mut discarded = [0; LINGER_READ_CAP];
            let read = read_lingering(readable, &mut discarded, |free| self.socket.read(free));
            observe(DriveObservation::Read {
                target: ReadTarget::Linger,
                read: ReadObservation::from_linger(&discarded, read.as_ref().copied()),
                last_activity: self.last,
            });
            read?;
            return Ok(Interest::Read);
        }
        let socket = &mut self.socket;
        let read = drive_socket_read(
            readable,
            (&mut self.request, &mut self.request_len),
            self.tls
                .as_mut()
                .map(|tls| (&mut tls.rx[..], &mut tls.rx_len)),
            &mut self.last,
            Instant::now,
            |free| socket.read(free),
        );
        let (target, buffer, filled) = if let Some(tls) = &self.tls {
            (ReadTarget::Wire, &tls.rx[..], tls.rx_len)
        } else {
            (ReadTarget::Request, &self.request[..], self.request_len)
        };
        observe(DriveObservation::Read {
            target,
            read: ReadObservation::from_result(buffer, filled, read.as_ref().copied()),
            last_activity: self.last,
        });
        read?;

        let parse_pending = self.request_len != 0;
        run_drive(
            &mut (self, parse_pending),
            |(connection, parse_pending)| {
                let progress = DriveProgress::capture(
                    connection.request_len,
                    *parse_pending,
                    connection.reply.as_ref(),
                    connection.sent,
                    connection.tls.as_ref().map(|tls| (tls.rx_len, &tls.output)),
                )?;
                Ok(DriveSnapshot {
                    progress,
                    tls_enabled: connection.tls.is_some(),
                    reply_active: connection.reply.is_some(),
                })
            },
            |(connection, parse_pending), snapshot, action| {
                if let Some(tls) = connection.tls_view(site, *parse_pending) {
                    observe(DriveObservation::Iteration {
                        snapshot,
                        action,
                        tls,
                    });
                }
                connection.perform(action, site, scratch, parse_pending, &mut observe)
            },
        )
    }

    fn perform(
        &mut self,
        action: DriveAction,
        site: &Site,
        scratch: &mut [u8; MAX_PLAINTEXT],
        parse_pending: &mut bool,
        observe: &mut impl FnMut(DriveObservation<'_>),
    ) -> io::Result<ControlFlow<Interest>> {
        match action {
            DriveAction::WriteTls => {
                let tls = self.tls.as_mut().ok_or(io::ErrorKind::InvalidData)?;
                let socket = &mut self.socket;
                let offered = tls.output.pending_bytes(&tls.tx);
                let result = drive_tls_write(
                    &mut tls.output,
                    &tls.tx,
                    &mut self.last,
                    Instant::now,
                    |pending| socket.write(pending),
                );
                observe(DriveObservation::WriteTls {
                    write: WriteObservation::from_result(
                        offered,
                        tls.output.pending_bytes(&tls.tx),
                        result.as_ref().copied(),
                    ),
                    last_activity: self.last,
                });
                if result? == Transfer::Retry {
                    return Ok(ControlFlow::Break(Interest::Write));
                }
            }
            DriveAction::Linger => return self.linger(observe).map(ControlFlow::Break),
            DriveAction::Respond => {
                let reply = self.reply.as_ref().ok_or(io::ErrorKind::InvalidData)?;
                let (head, body) = reply.remaining(&self.header, site.as_parts().1, self.sent)?;
                if head.is_empty() && body.is_empty() {
                    let consumed = reply.consumed;
                    let output = self.tls.as_ref().map(|tls| &tls.output);
                    let result = retire_reply(
                        &mut self.reply,
                        &mut self.sent,
                        &mut self.request,
                        &mut self.request_len,
                        output,
                    );
                    observe(DriveObservation::RetireReply {
                        consumed,
                        result: &result,
                        pending_request: self.request.get(..self.request_len).unwrap_or_default(),
                        sent_after: self.sent,
                        reply_active: self.reply.is_some(),
                    });
                    match result? {
                        Retirement::Pending => return Err(io::ErrorKind::InvalidData.into()),
                        Retirement::KeepAlive => *parse_pending = self.request_len != 0,
                        Retirement::Close => {
                            *parse_pending = false;
                            if let Some(tls) = &mut self.tls {
                                let result = tls
                                    .output
                                    .stage_close(&mut tls.tx, |wire| tls.state.close(wire));
                                observe(DriveObservation::QueueClose {
                                    result: &result,
                                    output: tls.output.pending_bytes(&tls.tx),
                                });
                                result?;
                            } else {
                                return self.linger(observe).map(ControlFlow::Break);
                            }
                        }
                    }
                    return Ok(ControlFlow::Continue(()));
                }
                if let Some(tls) = &mut self.tls {
                    let state = &mut tls.state;
                    let sent_before = self.sent;
                    let mut sealed_len = None;
                    let result = tls.output.stage_application(
                        &mut tls.tx,
                        scratch,
                        head,
                        body,
                        &mut self.sent,
                        |plain, wire| {
                            sealed_len = Some(plain.len());
                            state.seal(plain, wire)
                        },
                    );
                    observe(DriveObservation::SealReply {
                        plaintext: sealed_len.map(|len| &scratch[..len]),
                        result: &result,
                        sent_before,
                        sent_after: self.sent,
                        output: tls.output.pending_bytes(&tls.tx),
                    });
                    result?;
                } else {
                    let socket = &mut self.socket;
                    if !write_response_once(head, body, &mut self.sent, |parts| {
                        socket.write_vectored(parts)
                    })? {
                        return Ok(ControlFlow::Break(Interest::Write));
                    }
                    self.last = Instant::now();
                }
            }
            DriveAction::ParseRequest => {
                let result =
                    parse_request_step(&self.request, self.request_len, parse_pending, |input| {
                        core::request(input, site, &mut self.header)
                    });
                let selected = result
                    .as_ref()
                    .ok()
                    .and_then(Option::as_ref)
                    .and_then(|reply| reply.remaining(&self.header, site.as_parts().1, 0).ok());
                observe(DriveObservation::ParseRequest {
                    request: self.request.get(..self.request_len),
                    result: &result,
                    selected,
                });
                self.reply = result?;
            }
            DriveAction::ReceiveTls => {
                let tls = self.tls.as_mut().ok_or(io::ErrorKind::InvalidData)?;
                let phase_before = tls.state.phase();
                let suite_before = tls.state.cipher_suite();
                let gate_open_before = tls.state.receive_gate_open();
                let request_before = self.request_len;
                let result = process_tls_input(
                    (&mut tls.rx[..], &mut tls.rx_len),
                    (&mut self.request, &mut self.request_len),
                    (&mut tls.tx, &mut tls.output),
                    &mut tls.state,
                    TlsState::input,
                    TlsState::close,
                );
                observe(DriveObservation::ReceiveTls {
                    phase_before,
                    phase_after: tls.state.phase(),
                    suite_before,
                    suite_after: tls.state.cipher_suite(),
                    gate_open_before,
                    gate_open_after: tls.state.receive_gate_open(),
                    result: &result,
                    spans: ReceiveSpans::capture(
                        (&tls.rx[..], tls.rx_len),
                        (&self.request, request_before, self.request_len),
                        (&tls.tx, &tls.output),
                    ),
                });
                match result? {
                    ReceiveStep::EmptyInput | ReceiveStep::NeedMore => {
                        return Ok(ControlFlow::Break(Interest::Read));
                    }
                    ReceiveStep::Progress { record, .. } => *parse_pending = record.app != 0,
                }
            }
            DriveAction::WaitRead => return Ok(ControlFlow::Break(Interest::Read)),
        }
        Ok(ControlFlow::Continue(()))
    }

    pub fn live_at(&self, now: Instant) -> bool {
        live_after_idle(self.lingering, now.duration_since(self.last))
    }
}
