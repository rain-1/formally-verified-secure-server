#![allow(dead_code)] // Kani calls the models through its stub attributes.

use super::*;
use crate::connection_events::Interest;
use std::mem::ManuallyDrop;

const POLLER_FD: RawFd = 10;
const SOCKET_FD: RawFd = 11;

fn modeled_fd(fd: RawFd) -> ManuallyDrop<OwnedFd> {
    // The syscall model treats these identifiers as live owned descriptors.
    // ManuallyDrop keeps the proof from trying to close a host descriptor.
    ManuallyDrop::new(unsafe { OwnedFd::from_raw_fd(fd) })
}

static mut LAST_ERROR: io::ErrorKind = io::ErrorKind::PermissionDenied;
static mut ERROR_READS: usize = 0;

fn model_last_os_error() -> io::Error {
    unsafe {
        ERROR_READS += 1;
        LAST_ERROR.into()
    }
}

static mut ACCEPT_CALLS: usize = 0;
static mut ACCEPT_INTERRUPT: bool = false;
static mut ACCEPT_ERROR: Option<libc::c_int> = None;
static mut NODELAY_CALLS: usize = 0;

unsafe fn model_accept4(
    listener: RawFd,
    address: *mut libc::sockaddr,
    length: *mut libc::socklen_t,
    flags: libc::c_int,
) -> RawFd {
    assert_eq!(listener, POLLER_FD);
    assert!(address.is_null() && length.is_null());
    assert_eq!(flags, libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC);
    let interrupted = ACCEPT_INTERRUPT && ACCEPT_CALLS == 0;
    ACCEPT_CALLS += 1;
    if interrupted || ACCEPT_ERROR.is_some() {
        -1
    } else {
        SOCKET_FD
    }
}

unsafe fn model_tcp_nodelay(fd: RawFd, enabled: *const libc::c_int, len: libc::socklen_t) {
    assert_eq!(fd, SOCKET_FD);
    assert_eq!(enabled.read(), 1);
    assert_eq!(len as usize, size_of::<libc::c_int>());
    NODELAY_CALLS += 1;
}

fn model_accept_error() -> io::Error {
    let errno = unsafe {
        if ACCEPT_INTERRUPT && ACCEPT_CALLS == 1 {
            libc::EINTR
        } else {
            ACCEPT_ERROR.expect("the modeled accept failed")
        }
    };
    io::Error::from_raw_os_error(errno)
}

#[kani::proof]
#[kani::unwind(3)]
#[kani::stub(kernel_accept4, model_accept4)]
#[kani::stub(kernel_tcp_nodelay, model_tcp_nodelay)]
#[kani::stub(last_syscall_error, model_accept_error)]
fn accept_retries_interrupts_and_classifies_the_final_result() {
    let first_interrupt: bool = kani::any();
    let error: Option<libc::c_int> = match kani::any::<u8>() {
        0 => None,
        1 => Some(libc::EAGAIN),
        2 => Some(libc::EMFILE),
        3 => Some(libc::ENFILE),
        4 => Some(libc::ECONNABORTED),
        _ => Some(libc::EBADF),
    };
    unsafe {
        ACCEPT_INTERRUPT = first_interrupt;
        ACCEPT_ERROR = error;
    }
    let listener = modeled_fd(POLLER_FD);
    let result = ManuallyDrop::new(accept(&listener));
    match (error, &*result) {
        (None, Ok(AcceptedSocket::Socket(socket))) => assert_eq!(socket.as_raw_fd(), SOCKET_FD),
        (Some(libc::EAGAIN), Ok(AcceptedSocket::QueueDrained)) => {}
        (
            Some(libc::EMFILE | libc::ENFILE | libc::ECONNABORTED),
            Ok(AcceptedSocket::TransientError),
        ) => {}
        (Some(libc::EBADF), Err(error)) => assert_eq!(error.raw_os_error(), Some(libc::EBADF)),
        _ => panic!("accept result disagrees with the final syscall"),
    }
    assert_eq!(unsafe { ACCEPT_CALLS }, 1 + usize::from(first_interrupt));
    assert_eq!(unsafe { NODELAY_CALLS }, usize::from(error.is_none()));
}

#[derive(Clone, Copy)]
struct Control {
    operation: libc::c_int,
    id: u64,
    flags: u32,
    returned: libc::c_int,
}

static mut CONTROL: Option<Control> = None;

unsafe fn model_epoll_ctl(
    epfd: RawFd,
    op: libc::c_int,
    fd: RawFd,
    event: *mut libc::epoll_event,
) -> libc::c_int {
    let expected = CONTROL.expect("the control call has an expected event");
    CONTROL = None;
    assert_eq!((epfd, op, fd), (POLLER_FD, expected.operation, SOCKET_FD));
    let event = event.read();
    // Copy packed fields before checking them.
    let libc::epoll_event { events, u64: id } = event;
    assert_eq!((events, id), (expected.flags, expected.id));
    expected.returned
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(kernel_epoll_ctl, model_epoll_ctl)]
#[kani::stub(last_syscall_error, model_last_os_error)]
fn epoll_registration_passes_the_watch_mask_and_connection_id() {
    let poller = ManuallyDrop::new(Poller(ManuallyDrop::into_inner(modeled_fd(POLLER_FD))));
    let socket = modeled_fd(SOCKET_FD);
    let add: bool = kani::any();
    let read: bool = kani::any();
    let id = kani::any();
    let returned: libc::c_int = kani::any();
    let interest = if read {
        Interest::Read
    } else {
        Interest::Write
    };
    unsafe {
        CONTROL = Some(Control {
            operation: if add {
                libc::EPOLL_CTL_ADD
            } else {
                libc::EPOLL_CTL_MOD
            },
            id,
            flags: if read { 0x2001 } else { 0x0004 },
            returned,
        });
    }
    let result = if add {
        poller.add(&*socket, id, socket_events(interest))
    } else {
        poller.modify(&*socket, id, socket_events(interest))
    };
    let pending = unsafe { CONTROL };
    assert!(pending.is_none());
    assert_eq!(unsafe { ERROR_READS }, usize::from(returned < 0));
    if returned < 0 {
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::PermissionDenied);
    } else {
        assert!(result.is_ok());
    }
}

#[derive(Clone, Copy)]
struct Wait {
    events: *mut libc::epoll_event,
    returned: libc::c_int,
    probe: usize,
    id: u64,
    flags: u32,
}

static mut WAIT: Option<Wait> = None;

unsafe fn model_epoll_wait(
    epfd: RawFd,
    events: *mut libc::epoll_event,
    capacity: libc::c_int,
    timeout: libc::c_int,
) -> libc::c_int {
    let expected = WAIT.expect("the wait has an expected event array");
    WAIT = None;
    assert_eq!((epfd, capacity, timeout), (POLLER_FD, 128, 1000));
    assert!(ptr::eq(events, expected.events));
    if 0 < expected.returned
        && expected.returned <= capacity
        && expected.probe < expected.returned as usize
    {
        events.add(expected.probe).write(libc::epoll_event {
            events: expected.flags,
            u64: expected.id,
        });
    }
    expected.returned
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(kernel_epoll_wait, model_epoll_wait)]
#[kani::stub(last_syscall_error, model_last_os_error)]
fn epoll_wait_returns_only_the_kernel_reported_prefix() {
    let poller = ManuallyDrop::new(Poller(ManuallyDrop::into_inner(modeled_fd(POLLER_FD))));
    let mut events = [libc::epoll_event { events: 0, u64: 0 }; POLL_BATCH_CAP];
    let expected = Wait {
        events: events.as_mut_ptr(),
        returned: kani::any(),
        probe: kani::any(),
        id: kani::any(),
        flags: kani::any(),
    };
    let error = if kani::any() {
        io::ErrorKind::Interrupted
    } else {
        io::ErrorKind::PermissionDenied
    };
    unsafe {
        WAIT = Some(expected);
        LAST_ERROR = error;
    }

    let result = poller.wait(&mut events);
    let pending = unsafe { WAIT };
    assert!(pending.is_none());
    assert_eq!(unsafe { ERROR_READS }, usize::from(expected.returned < 0));
    if expected.returned < 0 && error != io::ErrorKind::Interrupted {
        assert_eq!(result.unwrap_err().kind(), error);
    } else if expected.returned > POLL_BATCH_CAP as libc::c_int {
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::InvalidData);
    } else {
        let ready = result.unwrap();
        assert_eq!(ready.len(), expected.returned.max(0) as usize);
        assert!(ptr::eq(ready.as_ptr(), expected.events));
        if let Some(event) = ready.get(expected.probe) {
            let libc::epoll_event { events, u64: id } = *event;
            assert_eq!((events, id), (expected.flags, expected.id));
        }
    }
}

const ENTROPY_CAP: usize = 96;

#[derive(Clone, Copy, PartialEq, Eq)]
enum RandomFinish {
    Success,
    Empty,
    Error,
    Oversized,
}

#[derive(Clone, Copy)]
struct Random {
    buffer: *mut u8,
    first: usize,
    interrupt: bool,
    finish: RandomFinish,
    probe: usize,
    byte: u8,
    filled: usize,
    calls: usize,
}

static mut RANDOM: Option<Random> = None;

unsafe fn model_getrandom(
    output: *mut libc::c_void,
    count: usize,
    flags: libc::c_uint,
) -> libc::ssize_t {
    let mut random = RANDOM.expect("the entropy call has a model");
    assert_eq!(flags, 0);
    assert!(random.filled < ENTROPY_CAP);
    assert_eq!(count, ENTROPY_CAP - random.filled);
    assert!(ptr::eq(
        output.cast::<u8>(),
        random.buffer.add(random.filled)
    ));
    let returned = if random.interrupt && random.calls == 0 {
        LAST_ERROR = io::ErrorKind::Interrupted;
        -1
    } else if random.filled == 0 {
        random.first as libc::ssize_t
    } else {
        match random.finish {
            RandomFinish::Success => count as libc::ssize_t,
            RandomFinish::Empty => 0,
            RandomFinish::Error => {
                LAST_ERROR = io::ErrorKind::PermissionDenied;
                -1
            }
            RandomFinish::Oversized => (count + 1) as libc::ssize_t,
        }
    };
    random.calls += 1;
    if 0 < returned && returned as usize <= count {
        let end = random.filled + returned as usize;
        if random.filled <= random.probe && random.probe < end {
            output
                .cast::<u8>()
                .add(random.probe - random.filled)
                .write(random.byte);
        }
        random.filled = end;
    }
    RANDOM = Some(random);
    returned
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(kernel_getrandom, model_getrandom)]
#[kani::stub(last_syscall_error, model_last_os_error)]
fn getrandom_fills_the_exact_remaining_entropy_span() {
    let mut entropy = [0; ENTROPY_CAP];
    let script = Random {
        buffer: entropy.as_mut_ptr(),
        first: kani::any(),
        interrupt: kani::any(),
        finish: match kani::any::<u8>() {
            0 => RandomFinish::Success,
            1 => RandomFinish::Empty,
            2 => RandomFinish::Error,
            _ => RandomFinish::Oversized,
        },
        probe: kani::any(),
        byte: kani::any(),
        filled: 0,
        calls: 0,
    };
    kani::assume(0 < script.first && script.first <= entropy.len());
    kani::assume(script.probe < entropy.len());
    unsafe { RANDOM = Some(script) };

    let result = fill_random(&mut entropy);
    let actual = unsafe { RANDOM.unwrap() };
    let needed_second_read = script.first < entropy.len();
    assert_eq!(
        actual.calls,
        1 + usize::from(script.interrupt) + usize::from(needed_second_read)
    );
    assert_eq!(
        unsafe { ERROR_READS },
        usize::from(script.interrupt)
            + usize::from(needed_second_read && script.finish == RandomFinish::Error)
    );
    if !needed_second_read || script.finish == RandomFinish::Success {
        assert!(result.is_ok());
        assert_eq!(actual.filled, entropy.len());
    } else {
        let kind = match script.finish {
            RandomFinish::Success => unreachable!("the successful cases have been checked"),
            RandomFinish::Empty => io::ErrorKind::UnexpectedEof,
            RandomFinish::Error => io::ErrorKind::PermissionDenied,
            RandomFinish::Oversized => io::ErrorKind::InvalidData,
        };
        assert_eq!(result.unwrap_err().kind(), kind);
        assert_eq!(actual.filled, script.first);
    }
    assert_eq!(
        entropy[script.probe],
        if script.probe < actual.filled {
            script.byte
        } else {
            0
        }
    );
}
