use std::collections::{hash_map::Entry, HashMap};
use std::hash::BuildHasher;
use std::io;
use std::ops::ControlFlow;
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use crate::socket_io::{read_once, Reply, TlsOutput, Transfer, WriteStep};
use crate::tls_input::RECORD_OUTPUT_CAP;

const IDLE: Duration = Duration::from_secs(15);
const LINGER: Duration = Duration::from_secs(2);
const SWEEP_INTERVAL: Duration = Duration::from_secs(1);
pub const MAX_CONNECTIONS: usize = 4096;
pub const POLL_BATCH_CAP: usize = 128;
pub const ACCEPT_BATCH_CAP: usize = 128;
pub const LISTENER: u64 = 0;

pub type ClockTime = u128;

pub fn clock_now() -> ClockTime {
    static ORIGIN: OnceLock<Instant> = OnceLock::new();
    ORIGIN.get_or_init(Instant::now).elapsed().as_nanos()
}

// These masks are checked against libc's Linux definitions at the syscall boundary.
pub const EPOLL_READ: u32 = 0x2001;
pub const EPOLL_WRITE: u32 = 0x0004;
pub const EPOLL_HANGUP: u32 = 0x0018;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Interest {
    Read,
    Write,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SocketReady {
    pub readable: bool,
    pub writable: bool,
    pub hung_up: bool,
}

pub fn socket_events(interest: Interest) -> u32 {
    match interest {
        Interest::Read => EPOLL_READ,
        Interest::Write => EPOLL_WRITE,
    }
}

pub fn socket_ready(events: u32) -> SocketReady {
    SocketReady {
        readable: events & EPOLL_READ != 0,
        writable: events & EPOLL_WRITE != 0,
        hung_up: events & EPOLL_HANGUP != 0,
    }
}

pub fn poll_event_prefix<T>(events: &[T; POLL_BATCH_CAP], count: usize) -> Option<&[T]> {
    events.get(..count)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PollTarget {
    Listener,
    Connection { id: u64, mask: u32 },
}

pub fn run_poll_batch(
    events: impl IntoIterator<Item = (u64, u32)>,
    mut visit: impl FnMut(PollTarget) -> io::Result<()>,
) -> io::Result<()> {
    for (id, mask) in events {
        let target = if id == LISTENER {
            PollTarget::Listener
        } else {
            PollTarget::Connection { id, mask }
        };
        visit(target)?;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum DrivePhase {
    Closing,
    Serving,
    NeedsParse,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DriveAction {
    WriteTls,
    Linger,
    Respond,
    ParseRequest,
    ReceiveTls,
    WaitRead,
}

// Field order matches the decreasing measure in Tls.DriverProgress.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct DriveProgress {
    pub wire_pending: usize,
    pub request_pending: usize,
    pub phase: DrivePhase,
    pub response_remaining: usize,
    pub output_pending: usize,
}

impl DriveProgress {
    pub fn capture(
        request_pending: usize,
        parse_pending: bool,
        reply: Option<&Reply>,
        sent: usize,
        tls: Option<(usize, &TlsOutput)>,
    ) -> io::Result<Self> {
        let (wire_pending, output_pending, closing) = tls
            .map_or((0, 0, false), |(pending, output)| {
                (pending, output.pending_len(), output.is_closing())
            });
        let phase = if closing {
            DrivePhase::Closing
        } else if parse_pending && reply.is_none() {
            DrivePhase::NeedsParse
        } else {
            DrivePhase::Serving
        };
        let response_remaining = if let Some(reply) = reply {
            reply
                .header_len
                .checked_add(reply.body.len())
                .and_then(|length| length.checked_sub(sent))
                .ok_or(io::ErrorKind::InvalidData)?
        } else {
            0
        };
        Ok(Self {
            wire_pending,
            request_pending,
            phase,
            response_remaining,
            output_pending,
        })
    }

    pub fn next_action(self, tls_enabled: bool, reply_active: bool) -> DriveAction {
        if tls_enabled && self.output_pending != 0 {
            DriveAction::WriteTls
        } else if tls_enabled && self.phase == DrivePhase::Closing {
            DriveAction::Linger
        } else if reply_active {
            DriveAction::Respond
        } else if self.phase == DrivePhase::NeedsParse {
            DriveAction::ParseRequest
        } else if tls_enabled {
            DriveAction::ReceiveTls
        } else {
            DriveAction::WaitRead
        }
    }
}

pub fn check_drive_progress(
    previous: &mut Option<DriveProgress>,
    current: DriveProgress,
) -> io::Result<()> {
    if previous.is_some_and(|old| current >= old) {
        return Err(io::ErrorKind::InvalidData.into());
    }
    *previous = Some(current);
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DriveSnapshot {
    pub progress: DriveProgress,
    pub tls_enabled: bool,
    pub reply_active: bool,
}

pub fn drive_iteration(
    previous: &mut Option<DriveProgress>,
    snapshot: DriveSnapshot,
    perform: impl FnOnce(DriveAction) -> io::Result<ControlFlow<Interest>>,
) -> io::Result<ControlFlow<Interest>> {
    let progress = snapshot.progress;
    check_drive_progress(previous, progress)?;
    perform(progress.next_action(snapshot.tls_enabled, snapshot.reply_active))
}

pub fn run_drive<S>(
    state: &mut S,
    capture: impl Fn(&S) -> io::Result<DriveSnapshot>,
    mut perform: impl FnMut(&mut S, DriveSnapshot, DriveAction) -> io::Result<ControlFlow<Interest>>,
) -> io::Result<Interest> {
    let mut previous = None;
    loop {
        let snapshot = capture(state)?;
        if let ControlFlow::Break(interest) = drive_iteration(&mut previous, snapshot, |action| {
            perform(state, snapshot, action)
        })? {
            return Ok(interest);
        }
    }
}

pub fn drive_tls_write<T>(
    output: &mut TlsOutput,
    buffer: &[u8; RECORD_OUTPUT_CAP],
    activity: &mut T,
    now: impl FnOnce() -> T,
    write: impl FnOnce(&[u8]) -> io::Result<usize>,
) -> io::Result<Transfer> {
    match output.write_once(buffer, write)? {
        WriteStep::Progress(count) => {
            *activity = now();
            Ok(Transfer::Transferred(count))
        }
        WriteStep::Blocked => Ok(Transfer::Retry),
        WriteStep::Drained | WriteStep::Shutdown => Err(io::ErrorKind::InvalidData.into()),
    }
}

pub fn drive_socket_read<T>(
    readable: bool,
    request: (&mut [u8], &mut usize),
    tls: Option<(&mut [u8], &mut usize)>,
    activity: &mut T,
    now: impl FnOnce() -> T,
    read: impl FnOnce(&mut [u8]) -> io::Result<usize>,
) -> io::Result<Option<Transfer>> {
    if readable {
        let (buffer, filled) = tls.unwrap_or(request);
        let result = read_once(buffer, filled, read)?;
        if matches!(result, Transfer::Transferred(_)) {
            *activity = now();
        }
        Ok(Some(result))
    } else {
        Ok(None)
    }
}

pub fn start_linger<T>(
    lingering: &mut bool,
    activity: &mut T,
    now: impl FnOnce() -> T,
    shutdown: impl FnOnce() -> io::Result<()>,
) -> io::Result<Interest> {
    shutdown()?;
    *lingering = true;
    *activity = now();
    Ok(Interest::Read)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DispatchOutcome {
    Ignored,
    Hangup,
    DriveFailed,
    InterestUnchanged,
    InterestChanged(Interest),
    RegistrationFailed(Interest),
}

impl DispatchOutcome {
    pub fn removes_connection(self) -> bool {
        matches!(
            self,
            Self::Hangup | Self::DriveFailed | Self::RegistrationFailed(_)
        )
    }

    pub fn retained_interest(self, registered: Interest) -> Option<Interest> {
        if self.removes_connection() {
            None
        } else if let Self::InterestChanged(requested) = self {
            Some(requested)
        } else {
            Some(registered)
        }
    }
}

pub fn dispatch_socket_event<C>(
    connection: &mut C,
    registered: Interest,
    event: SocketReady,
    drive: impl FnOnce(&mut C, bool) -> io::Result<Interest>,
    register: impl FnOnce(&C, Interest) -> io::Result<()>,
) -> DispatchOutcome {
    if event.hung_up {
        return DispatchOutcome::Hangup;
    }
    let readable = match registered {
        Interest::Read if event.readable => true,
        Interest::Write if event.writable => false,
        _ => return DispatchOutcome::Ignored,
    };
    let Ok(requested) = drive(connection, readable) else {
        return DispatchOutcome::DriveFailed;
    };
    if requested == registered {
        DispatchOutcome::InterestUnchanged
    } else if register(connection, requested).is_ok() {
        DispatchOutcome::InterestChanged(requested)
    } else {
        DispatchOutcome::RegistrationFailed(requested)
    }
}

pub fn dispatch_registered_socket<C>(
    connection: &mut C,
    interest: fn(&mut C) -> &mut Interest,
    event: SocketReady,
    drive: impl FnOnce(&mut C, bool) -> io::Result<Interest>,
    register: impl FnOnce(&C, Interest) -> io::Result<()>,
) -> DispatchOutcome {
    let registered = *interest(connection);
    let outcome = dispatch_socket_event(connection, registered, event, drive, register);
    if let Some(retained) = outcome.retained_interest(registered) {
        *interest(connection) = retained;
    }
    outcome
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SocketDispatchReport {
    pub id: u64,
    pub mask: u32,
    pub live_before: usize,
    pub live_after: usize,
    pub outcome: Option<DispatchOutcome>,
    pub retained: Option<Interest>,
}

pub fn dispatch_live_socket<C, H: BuildHasher>(
    connections: &mut HashMap<u64, C, H>,
    id: u64,
    mask: u32,
    watch: impl FnOnce(&C) -> Interest,
    dispatch: impl FnOnce(&mut C, SocketReady) -> DispatchOutcome,
) -> SocketDispatchReport {
    let live_before = connections.len();
    let (outcome, retained) = match connections.entry(id) {
        Entry::Vacant(_) => (None, None),
        Entry::Occupied(mut selected) => {
            let outcome = dispatch(selected.get_mut(), socket_ready(mask));
            let retained = if outcome.removes_connection() {
                selected.remove();
                None
            } else {
                Some(watch(selected.get()))
            };
            (Some(outcome), retained)
        }
    };
    SocketDispatchReport {
        id,
        mask,
        live_before,
        live_after: connections.len(),
        outcome,
        retained,
    }
}

pub fn sweep_due(now: ClockTime, previous: ClockTime) -> bool {
    now.saturating_sub(previous) >= SWEEP_INTERVAL.as_nanos()
}

pub fn live_after_idle(lingering: bool, now: ClockTime, last_activity: ClockTime) -> bool {
    let timeout = if lingering { LINGER } else { IDLE };
    now.saturating_sub(last_activity) <= timeout.as_nanos()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IdleObservation {
    pub id: u64,
    pub sampled_at: ClockTime,
    pub last_activity: ClockTime,
    pub lingering: bool,
    pub retained: bool,
}

pub fn sweep_idle<C, H: BuildHasher>(
    connections: &mut HashMap<u64, C, H>,
    now: ClockTime,
    mut activity: impl FnMut(&C) -> (ClockTime, bool),
    mut observe: impl FnMut(IdleObservation),
) {
    connections.retain(|&id, connection| {
        let (last_activity, lingering) = activity(connection);
        let retained = live_after_idle(lingering, now, last_activity);
        observe(IdleObservation {
            id,
            sampled_at: now,
            last_activity,
            lingering,
            retained,
        });
        retained
    });
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ShutdownObservation {
    pub id: u64,
    pub sampled_at: ClockTime,
}

pub fn shutdown_live<C, H: BuildHasher>(
    connections: &mut HashMap<u64, C, H>,
    now: ClockTime,
    mut observe: impl FnMut(ShutdownObservation),
) {
    for (id, connection) in connections.drain() {
        drop(connection);
        observe(ShutdownObservation {
            id,
            sampled_at: now,
        });
    }
}

pub enum AcceptedSocket<S> {
    Socket(S),
    QueueDrained,
    TransientError,
}

pub enum Admission<C> {
    AtCapacity,
    IdsExhausted,
    RegistrationFailed { id: u64, error: io::Error },
    Registered { id: u64, connection: C },
}

pub fn admit_socket<S, C>(
    socket: S,
    live: usize,
    next: &mut u64,
    register: impl FnOnce(&S, u64, Interest) -> io::Result<()>,
    construct: impl FnOnce(S) -> C,
) -> Admission<C> {
    if live >= MAX_CONNECTIONS {
        return Admission::AtCapacity;
    }
    let id = *next;
    let Some(next_id) = id.checked_add(1) else {
        return Admission::IdsExhausted;
    };
    *next = next_id;
    if let Err(error) = register(&socket, id, Interest::Read) {
        return Admission::RegistrationFailed { id, error };
    }
    Admission::Registered {
        id,
        connection: construct(socket),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AdmissionChange<C> {
    QueueDrained,
    TransientAcceptError,
    FatalAcceptError,
    AtCapacity,
    IdsExhausted,
    RegistrationFailed { id: u64 },
    Registered { id: u64, connection: C },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AdmissionObservation<C> {
    pub live_before: usize,
    pub live_after: usize,
    pub next_before: u64,
    pub next_after: u64,
    pub change: AdmissionChange<C>,
}

impl<C> AdmissionObservation<C> {
    pub fn map<T>(self, view: impl FnOnce(C) -> T) -> AdmissionObservation<T> {
        let change = match self.change {
            AdmissionChange::QueueDrained => AdmissionChange::QueueDrained,
            AdmissionChange::TransientAcceptError => AdmissionChange::TransientAcceptError,
            AdmissionChange::FatalAcceptError => AdmissionChange::FatalAcceptError,
            AdmissionChange::AtCapacity => AdmissionChange::AtCapacity,
            AdmissionChange::IdsExhausted => AdmissionChange::IdsExhausted,
            AdmissionChange::RegistrationFailed { id } => AdmissionChange::RegistrationFailed { id },
            AdmissionChange::Registered { id, connection } => AdmissionChange::Registered {
                id,
                connection: view(connection),
            },
        };
        AdmissionObservation {
            live_before: self.live_before,
            live_after: self.live_after,
            next_before: self.next_before,
            next_after: self.next_after,
            change,
        }
    }
}

pub fn admit_ready<S, C, H: BuildHasher>(
    connections: &mut HashMap<u64, C, H>,
    next: &mut u64,
    mut accept: impl FnMut() -> io::Result<AcceptedSocket<S>>,
    mut register: impl FnMut(&S, u64, Interest) -> io::Result<()>,
    mut construct: impl FnMut(S) -> C,
    mut observe: impl FnMut(AdmissionObservation<&C>),
) -> io::Result<()> {
    for _ in 0..ACCEPT_BATCH_CAP {
        let live_before = connections.len();
        let next_before = *next;
        let mut live_after = live_before;
        let (change, control) = match accept() {
            Ok(AcceptedSocket::QueueDrained) => {
                (AdmissionChange::QueueDrained, Ok(ControlFlow::Break(())))
            }
            Ok(AcceptedSocket::TransientError) => (
                AdmissionChange::TransientAcceptError,
                Ok(ControlFlow::Break(())),
            ),
            Err(error) => (AdmissionChange::FatalAcceptError, Err(error)),
            Ok(AcceptedSocket::Socket(socket)) => {
                match admit_socket(socket, live_before, next, &mut register, &mut construct) {
                    Admission::AtCapacity => {
                        (AdmissionChange::AtCapacity, Ok(ControlFlow::Continue(())))
                    }
                    Admission::IdsExhausted => (
                        AdmissionChange::IdsExhausted,
                        Err(io::Error::other("connection IDs exhausted")),
                    ),
                    Admission::RegistrationFailed { id, error } => {
                        (AdmissionChange::RegistrationFailed { id }, Err(error))
                    }
                    Admission::Registered { id, connection } => {
                        let entry = connections.entry(id);
                        if matches!(&entry, Entry::Vacant(_)) {
                            live_after += 1;
                        }
                        let connection = entry.insert_entry(connection).into_mut();
                        (
                            AdmissionChange::Registered {
                                id,
                                connection: &*connection,
                            },
                            Ok(ControlFlow::Continue(())),
                        )
                    }
                }
            }
        };
        observe(AdmissionObservation {
            live_before,
            live_after,
            next_before,
            next_after: *next,
            change,
        });
        if control?.is_break() {
            break;
        }
    }
    Ok(())
}
