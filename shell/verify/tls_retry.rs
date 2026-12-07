use super::*;
use crate::connection_events::socket_ready;
use crate::core::{CredentialCase, Secret, CREDENTIAL};
use crate::socket_io::TransferObservation;
use crate::tls_input::Record;
use std::ptr;

#[derive(Default)]
struct RetrySocket {
    reads: usize,
    writes: usize,
    read_target: Option<*const [u8]>,
    write_offer: Option<*const [u8]>,
}

impl Read for RetrySocket {
    fn read(&mut self, target: &mut [u8]) -> io::Result<usize> {
        self.reads += 1;
        self.read_target = Some(&*target);
        Err(io::ErrorKind::WouldBlock.into())
    }
}

impl Write for RetrySocket {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.writes += 1;
        self.write_offer = Some(bytes);
        Err(io::ErrorKind::WouldBlock.into())
    }

    fn flush(&mut self) -> io::Result<()> {
        unreachable!("the epoll dispatcher does not flush")
    }
}

impl ConnectionSocket for RetrySocket {
    fn half_close(&self) -> io::Result<()> {
        unreachable!("the output queue is still open")
    }
}

static mut CLOCK_READS: usize = 0;

fn clock() -> ClockTime {
    unsafe { CLOCK_READS += 1 };
    0
}

fn unexpected_input<'cred>(
    _: &mut TlsState<'cred>,
    _: &[u8],
    _: &mut [u8; RECORD_OUTPUT_CAP],
    _: &mut [u8],
    _: &mut Option<NativeInputReport>,
) -> io::Result<Record>
where
    'cred: 'cred,
{
    unreachable!("TLS input waits for the existing ciphertext to drain")
}

struct HalfCloseSocket {
    succeeds: bool,
    calls: std::cell::Cell<usize>,
}

impl Read for HalfCloseSocket {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        unreachable!("half-close cannot read")
    }
}

impl Write for HalfCloseSocket {
    fn write(&mut self, _: &[u8]) -> io::Result<usize> {
        unreachable!("half-close cannot write")
    }

    fn flush(&mut self) -> io::Result<()> {
        unreachable!("half-close cannot flush")
    }
}

impl ConnectionSocket for HalfCloseSocket {
    fn half_close(&self) -> io::Result<()> {
        self.calls.set(self.calls.get() + 1);
        assert_eq!(unsafe { CLOCK_READS }, 0);
        if self.succeeds {
            Ok(())
        } else {
            Err(io::ErrorKind::BrokenPipe.into())
        }
    }
}

fn linger_clock() -> ClockTime {
    clock() + 1_000_000_000
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(clock_now, linger_clock)]
#[kani::stub(crate::core::Lib_Memzero0_memzero0, crate::core::model_wipe)]
#[kani::stub(crate::core::Tls_Conn_init, crate::core::model_init)]
fn half_close_action_observes_the_exact_result_and_activity() {
    let succeeds: bool = kani::any();
    let socket = HalfCloseSocket {
        succeeds,
        calls: std::cell::Cell::new(0),
    };
    let mut connection = Connection::new(socket, None);
    // The construction clock is outside the action under verification.
    unsafe { CLOCK_READS = 0 };
    let before: ClockTime = 0;
    let after = before + 1_000_000_000;
    connection.last = before;
    let mut observed = false;
    let outcome = connection.linger(&mut |event| {
        let DriveObservation::HalfClose {
            result,
            lingering,
            last_activity,
        } = event
        else {
            unreachable!("half-close reports its own action");
        };
        assert!(!observed);
        observed = true;
        assert_eq!(lingering, succeeds);
        assert_eq!(last_activity, if succeeds { after } else { before });
        assert_eq!(unsafe { CLOCK_READS }, usize::from(succeeds));
        if succeeds {
            assert!(matches!(result, Ok(Interest::Read)));
        } else {
            assert!(matches!(result, Err(error) if error.kind() == io::ErrorKind::BrokenPipe));
        }
    });
    assert!(observed);
    assert_eq!(connection.socket.calls.get(), 1);
    assert_eq!(connection.last, if succeeds { after } else { before });
    assert_eq!(connection.lingering, succeeds);
    if succeeds {
        assert!(matches!(outcome, Ok(Interest::Read)));
    } else {
        assert!(matches!(outcome, Err(error) if error.kind() == io::ErrorKind::BrokenPipe));
    }
    kani::cover!(succeeds);
    kani::cover!(!succeeds);
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(clock_now, clock)]
#[kani::stub(crate::core::Lib_Memzero0_memzero0, crate::core::model_wipe)]
#[kani::stub(crate::core::Tls_Conn_init, crate::core::model_init)]
#[kani::stub(TlsState::input, unexpected_input)]
#[kani::stub(TlsState::seal, crate::core::dispatch::unexpected_seal)]
#[kani::stub(TlsState::close, crate::core::dispatch::unexpected_close)]
#[kani::stub(crate::core::request, crate::core::dispatch::unexpected_parse)]
fn epoll_dispatch_joins_a_blocked_write_to_its_retained_view() {
    let ready = socket_ready(kani::any());
    let registered = if kani::any() {
        Interest::Read
    } else {
        Interest::Write
    };
    let registration_fails: bool = kani::any();
    let wire_len: usize = kani::any();
    let staged: usize = kani::any();
    let written: usize = kani::any();
    kani::assume(wire_len < RECORD_INPUT_CAP);
    kani::assume(written < staged && staged <= RECORD_OUTPUT_CAP);
    let credentials = Credentials {
        chain: Vec::new(),
        key: Box::new(Secret([0; 32])),
        aes_ok: kani::any(),
        hybrid_required: false,
    };
    unsafe {
        CREDENTIAL = CredentialCase {
            chain: credentials.chain.as_ptr(),
            length: credentials.chain.len(),
            key: credentials.key.0.as_ptr(),
            point: None,
            matches: true,
            aes: credentials.aes_ok,
        };
    }
    let mut connection = Connection::new(RetrySocket::default(), Some(&credentials));
    connection.interest = registered;
    let last = connection.last;
    let tls = connection.tls.as_mut().unwrap();
    tls.state.state.0[0] = 1;
    tls.state.state.0[245] = 3;
    tls.rx_len = wire_len;
    assert!(tls.output.queue(staged, false).is_ok());
    if written != 0 {
        assert!(tls.output.write_once(&tls.tx, |_| Ok(written)).is_ok());
    }
    let wire: *const [u8] = &tls.rx[..wire_len];
    let read_space: *const [u8] = &tls.rx[wire_len..];
    let queued: *const [u8] = &tls.tx[written..staged];
    let check_view = |view: TlsIteration<'_>, interest| {
        assert_eq!(view.registered, interest);
        assert_eq!(view.last_activity, last);
        assert_eq!(
            (view.native_phase, view.suite, view.gate_open),
            (1, Some(3), true)
        );
        assert!(ptr::eq(view.wire.unwrap(), wire));
        assert!(ptr::eq(view.queued, queued));
    };

    let should_read = !ready.hung_up && registered == Interest::Read && ready.readable;
    let should_write =
        should_read || (!ready.hung_up && registered == Interest::Write && ready.writable);
    let expected = if ready.hung_up {
        DispatchOutcome::Hangup
    } else if !should_write {
        DispatchOutcome::Ignored
    } else if registered == Interest::Write {
        DispatchOutcome::InterestUnchanged
    } else if registration_fails {
        DispatchOutcome::RegistrationFailed(Interest::Write)
    } else {
        DispatchOutcome::InterestChanged(Interest::Write)
    };

    let mut events = 0usize;
    let mut changed_watch = false;
    let site = Site {
        entries: &[],
        blob: &[],
    };
    let outcome = connection.dispatch_observed(
        ready,
        &site,
        &mut [0; MAX_PLAINTEXT],
        |socket, interest| {
            assert_eq!(interest, Interest::Write);
            assert_eq!((socket.reads, socket.writes), (1, 1));
            changed_watch = true;
            if registration_fails {
                Err(io::ErrorKind::PermissionDenied.into())
            } else {
                Ok(())
            }
        },
        |event| {
            match event {
                DispatchObservation::Begin { ready: seen, tls } => {
                    assert_eq!((events, seen), (0, ready));
                    check_view(tls.unwrap(), registered);
                }
                DispatchObservation::Drive(DriveObservation::Read {
                    target,
                    read,
                    last_activity,
                }) => {
                    assert!(should_write);
                    assert_eq!((events, target, last_activity), (1, ReadTarget::Wire, last));
                    assert!(ptr::eq(read.pending.unwrap(), wire));
                    if should_read {
                        assert!(matches!(read.transfer, TransferObservation::Retry));
                    } else {
                        assert!(matches!(read.transfer, TransferObservation::Skipped));
                    }
                }
                DispatchObservation::Drive(DriveObservation::Iteration {
                    snapshot,
                    action,
                    tls,
                }) => {
                    assert_eq!((events, action), (2, DriveAction::WriteTls));
                    assert_eq!(snapshot.progress.output_pending, staged - written);
                    check_view(tls, registered);
                }
                DispatchObservation::Drive(DriveObservation::WriteTls {
                    write,
                    last_activity,
                }) => {
                    assert_eq!((events, last_activity), (3, last));
                    assert!(matches!(write.transfer, TransferObservation::Retry));
                    assert!(ptr::eq(write.offered, queued) && ptr::eq(write.remaining, queued));
                }
                DispatchObservation::Complete { outcome, retained } => {
                    assert_eq!(
                        (events, outcome),
                        (if should_write { 4 } else { 1 }, expected)
                    );
                    if expected.removes_connection() {
                        assert!(retained.is_none());
                    } else {
                        check_view(
                            retained.unwrap(),
                            if should_write {
                                Interest::Write
                            } else {
                                registered
                            },
                        );
                    }
                }
                _ => unreachable!("this wake can only retry its existing write"),
            }
            events += 1;
        },
    );
    assert_eq!(outcome, expected);
    assert_eq!(events, if should_write { 5 } else { 2 });
    assert_eq!(connection.socket.reads, usize::from(should_read));
    assert_eq!(connection.socket.writes, usize::from(should_write));
    assert_eq!(changed_watch, should_read);
    assert_eq!(unsafe { CLOCK_READS }, 1);
    if should_read {
        assert!(ptr::eq(connection.socket.read_target.unwrap(), read_space));
    }
    if should_write {
        assert!(ptr::eq(connection.socket.write_offer.unwrap(), queued));
    }
    kani::cover!(
        should_read && !registration_fails,
        "a readable wake installs write interest"
    );
    kani::cover!(
        should_read && registration_fails,
        "rejected registration discards the view"
    );
    kani::cover!(
        should_write && !should_read,
        "a writable wake needs no read"
    );
}
