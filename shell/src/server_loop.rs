use std::collections::{hash_map::RandomState, HashMap};
use std::hash::BuildHasher;
use std::io;

use crate::connection::{
    dispatch_observed_socket, Connection, ConnectionSocket, DispatchObservation, DriveObservation,
    SocketPollObservation, TlsIteration,
};
use crate::connection_events::{
    admit_ready, clock_now, poll_event_prefix, run_poll_batch, shutdown_live, sweep_due,
    sweep_idle, AcceptedSocket, AdmissionObservation, ClockTime, IdleObservation, Interest,
    PollTarget, ShutdownObservation, MAX_CONNECTIONS, POLL_BATCH_CAP,
};
use crate::core::{Credentials, MAX_PLAINTEXT};
use crate::site::Site;
use crate::socket_io::NativeHttpReport;
use crate::tls_input::NativeInputReport;

pub trait ServerIo {
    type Socket: ConnectionSocket;
    type Event;

    fn stopping(&self) -> bool;
    fn wait(&self, storage: &mut [Self::Event; POLL_BATCH_CAP]) -> io::Result<usize>;
    fn notice(event: &Self::Event) -> (u64, u32);
    fn accept(&self) -> io::Result<AcceptedSocket<Self::Socket>>;
    fn register(&self, socket: &Self::Socket, id: u64, interest: Interest) -> io::Result<()>;
    fn modify(&self, socket: &Self::Socket, id: u64, interest: Interest) -> io::Result<()>;

    fn now(&self) -> ClockTime {
        clock_now()
    }
}

#[derive(Debug)]
#[allow(dead_code)] // The verification caller inspects the full run.
pub enum ServerObservation<'a, E> {
    Started {
        entries: &'a [u32],
        blob: &'a [u8],
        tls_aes: Option<bool>,
        sampled_at: ClockTime,
    },
    StopRequested,
    WaitFailed(&'a io::Error),
    WaitReady {
        storage: &'a [E; POLL_BATCH_CAP],
        count: usize,
    },
    Admission(AdmissionObservation<Option<TlsIteration<'a>>>),
    Socket(SocketPollObservation<'a>),
    Timer(ClockTime),
    Idle(IdleObservation),
    Shutdown {
        success: bool,
        sampled_at: ClockTime,
    },
    Dropped(ShutdownObservation),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeCall {
    Receive {
        input: NativeInputReport,
        fallback_close_word: Option<u32>,
    },
    Http(NativeHttpReport),
    Seal(u32),
    Close(u32),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PositionedNativeCall {
    pub position: Option<u128>,
    pub id: u64,
    pub mask: u32,
    pub call: NativeCall,
}

#[derive(Debug)]
#[allow(dead_code)] // The run observer consumes this envelope.
pub struct PositionedServerObservation<'a, E> {
    pub position: Option<u128>,
    pub event: ServerObservation<'a, E>,
}

#[allow(dead_code)] // The run observer can collect these records for replay.
impl<E> PositionedServerObservation<'_, E> {
    pub fn native_call(&self) -> Option<PositionedNativeCall> {
        let ServerObservation::Socket(SocketPollObservation::Wake {
            id,
            mask,
            observation: DispatchObservation::Drive(operation),
        }) = &self.event
        else {
            return None;
        };
        let call = match operation {
            DriveObservation::ReceiveTls {
                native,
                fallback_close_word,
                ..
            } => NativeCall::Receive {
                input: (*native)?,
                fallback_close_word: *fallback_close_word,
            },
            DriveObservation::ParseRequest { native, .. } => NativeCall::Http((*native)?),
            DriveObservation::SealReply { native_word, .. } => NativeCall::Seal((*native_word)?),
            DriveObservation::RetireReply { close, .. } => {
                NativeCall::Close(close.as_ref()?.native_word?)
            }
            DriveObservation::Iteration { .. }
            | DriveObservation::Read { .. }
            | DriveObservation::WriteTls { .. }
            | DriveObservation::HalfClose { .. } => return None,
        };
        Some(PositionedNativeCall {
            position: self.position,
            id: *id,
            mask: *mask,
            call,
        })
    }
}

fn next_position(position: Option<u128>) -> Option<u128> {
    position.and_then(|value| value.checked_add(1))
}

#[cfg(kani)]
mod position_verification {
    include!("../verify/server_positions.rs");
}

pub struct ServerLoop<'cred, S, H = RandomState> {
    live: HashMap<u64, Box<Connection<'cred, S>>, H>,
}

impl<'cred, S: ConnectionSocket> ServerLoop<'cred, S> {
    pub fn new() -> Self {
        Self {
            live: HashMap::with_capacity(MAX_CONNECTIONS),
        }
    }
}

impl<'cred, S: ConnectionSocket, H: BuildHasher> ServerLoop<'cred, S, H> {
    pub fn run<I: ServerIo<Socket = S>>(
        mut self,
        io: &I,
        site: &Site,
        credentials: Option<&'cred Credentials>,
        storage: &mut [I::Event; POLL_BATCH_CAP],
        scratch: &mut [u8; MAX_PLAINTEXT],
        mut observe: impl FnMut(Option<u128>, ServerObservation<'_, I::Event>),
    ) -> io::Result<()> {
        // Observations after the last representable position carry None.
        let mut position = Some(0u128);
        let mut report = |observation: ServerObservation<'_, I::Event>| {
            let current = position;
            position = next_position(position);
            observe(current, observation);
        };
        let mut next = 1;
        let mut swept = io.now();
        let (entries, blob) = site.as_parts();
        report(ServerObservation::Started {
            entries,
            blob,
            tls_aes: credentials.map(Credentials::aes_ok),
            sampled_at: swept,
        });
        let result = (|| {
            while !io.stopping() {
                let count = match io.wait(storage) {
                    Ok(count) => count,
                    Err(error) => {
                        report(ServerObservation::WaitFailed(&error));
                        return Err(error);
                    }
                };
                report(ServerObservation::WaitReady { storage, count });
                let ready = poll_event_prefix(storage, count).ok_or(io::ErrorKind::InvalidData)?;
                run_poll_batch(ready.iter().map(I::notice), |target| match target {
                    PollTarget::Listener => admit_ready(
                        &mut self.live,
                        &mut next,
                        || io.accept(),
                        |socket, id, interest| io.register(socket, id, interest),
                        |socket| Box::new(Connection::new(socket, credentials)),
                        |admission| {
                            report(ServerObservation::Admission(
                                admission.map(|connection| connection.tls_boundary(site)),
                            ));
                        },
                    ),
                    PollTarget::Connection { id, mask } => {
                        dispatch_observed_socket(
                            &mut self.live,
                            id,
                            mask,
                            site,
                            scratch,
                            |socket, interest| io.modify(socket, id, interest),
                            |socket| report(ServerObservation::Socket(socket)),
                        );
                        Ok(())
                    }
                })?;
                let now = io.now();
                report(ServerObservation::Timer(now));
                if sweep_due(now, swept) {
                    swept = now;
                    sweep_idle(
                        &mut self.live,
                        now,
                        |conn| conn.activity(),
                        |idle| {
                            report(ServerObservation::Idle(idle));
                        },
                    );
                }
            }
            report(ServerObservation::StopRequested);
            Ok(())
        })();
        let sampled_at = io.now();
        report(ServerObservation::Shutdown {
            success: result.is_ok(),
            sampled_at,
        });
        shutdown_live(&mut self.live, sampled_at, |dropped| {
            report(ServerObservation::Dropped(dropped));
        });
        result
    }
}
