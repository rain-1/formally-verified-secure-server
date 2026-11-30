use std::collections::HashMap;
use std::hash::BuildHasher;
use std::io;
use std::ops::ControlFlow;
use std::time::Duration;

use crate::socket_io::{read_once, Reply, TlsOutput, Transfer, WriteStep};
use crate::tls_input::RECORD_OUTPUT_CAP;

const IDLE: Duration = Duration::from_secs(15);
const LINGER: Duration = Duration::from_secs(2);
const SWEEP_INTERVAL: Duration = Duration::from_secs(1);
pub const MAX_CONNECTIONS: usize = 4096;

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

pub fn dispatch_live_socket<C, H: BuildHasher>(
    connections: &mut HashMap<u64, C, H>,
    id: u64,
    dispatch: impl FnOnce(&mut C) -> DispatchOutcome,
) -> Option<DispatchOutcome> {
    let outcome = dispatch(connections.get_mut(&id)?);
    if outcome.removes_connection() {
        connections.remove(&id);
    }
    Some(outcome)
}

pub fn sweep_due(elapsed: Duration) -> bool {
    elapsed >= SWEEP_INTERVAL
}

pub fn live_after_idle(lingering: bool, elapsed: Duration) -> bool {
    let timeout = if lingering { LINGER } else { IDLE };
    elapsed <= timeout
}

pub fn admit_socket<S, C>(
    socket: S,
    live: usize,
    next: &mut u64,
    register: impl FnOnce(&S, u64, Interest) -> io::Result<()>,
    construct: impl FnOnce(S) -> C,
) -> io::Result<Option<(u64, C)>> {
    if live >= MAX_CONNECTIONS {
        return Ok(None);
    }
    let id = *next;
    *next = id
        .checked_add(1)
        .ok_or_else(|| io::Error::other("connection IDs exhausted"))?;
    register(&socket, id, Interest::Read)?;
    Ok(Some((id, construct(socket))))
}
