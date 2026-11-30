#[path = "../src/socket_io.rs"]
mod socket_io;
#[allow(dead_code)]
#[path = "../src/tls_input.rs"]
mod tls_input;

use socket_io::{write_response_once, TlsOutput, WriteStep};
use std::io::{self, ErrorKind};
use tls_input::RECORD_OUTPUT_CAP;

#[kani::proof]
fn close_staging_commits_only_a_checked_output_prefix() {
    let mut wire = [0; RECORD_OUTPUT_CAP];
    let mut queue = TlsOutput::default();
    let pending: usize = kani::any();
    let already_closing: bool = kani::any();
    kani::assume(pending <= wire.len());
    assert!(queue.queue(pending, already_closing).is_ok());
    let base = wire.as_ptr();
    let count: usize = kani::any();
    let marker: u8 = kani::any();
    let fails: bool = kani::any();

    let mut called = false;
    let result = queue.stage_close(&mut wire, |target| {
        called = true;
        assert!(std::ptr::eq(target.as_ptr(), base));
        target[0] = marker;
        if fails {
            Err(ErrorKind::BrokenPipe.into())
        } else {
            Ok(count)
        }
    });
    let available = pending == 0 && !already_closing;
    let staged = available && !fails && count <= wire.len();
    assert_eq!(called, available);
    if staged {
        assert!(matches!(result, Ok(length) if length == count));
    } else {
        let kind = if available && fails {
            ErrorKind::BrokenPipe
        } else {
            ErrorKind::InvalidData
        };
        assert!(matches!(result, Err(error) if error.kind() == kind));
    }
    let end = if staged { count } else { pending };
    assert_eq!(queue.is_closing(), staged || already_closing);
    assert!(std::ptr::eq(queue.pending_bytes(&wire), &wire[..end]));
    assert_eq!(wire[0], if called { marker } else { 0 });
}

#[kani::proof]
fn vectored_write_advances_only_by_a_valid_positive_count() {
    let header = [0u8; 4096];
    let body = [0u8; 16385];
    let head_len: usize = kani::any();
    let body_len: usize = kani::any();
    kani::assume(head_len <= header.len() && body_len <= body.len());
    let mut called = false;
    let before: usize = kani::any();
    let mut sent = before;
    let kind: u8 = kani::any();
    let count: usize = kani::any();
    let result = write_response_once(&header[..head_len], &body[..body_len], &mut sent, |parts| {
        called = true;
        assert_eq!(parts.len(), 2);
        assert!(std::ptr::eq(&*parts[0], &header[..head_len]));
        assert!(std::ptr::eq(&*parts[1], &body[..body_len]));
        match kind {
            0 => Err(ErrorKind::WouldBlock.into()),
            1 => Err(ErrorKind::Interrupted.into()),
            2 => Err(ErrorKind::BrokenPipe.into()),
            _ => Ok(count),
        }
    });
    assert!(called);
    let advanced = kind > 2
        && count != 0
        && count <= head_len + body_len
        && before as u128 + count as u128 <= usize::MAX as u128;
    match kind {
        0 | 1 => assert!(matches!(result, Ok(false))),
        2 => assert!(matches!(result, Err(err) if err.kind() == ErrorKind::BrokenPipe)),
        _ if count == 0 => {
            assert!(matches!(result, Err(err) if err.kind() == ErrorKind::WriteZero))
        }
        _ if advanced => assert!(matches!(result, Ok(true))),
        _ => assert!(matches!(result, Err(err) if err.kind() == ErrorKind::InvalidData)),
    }
    assert_eq!(sent, if advanced { before + count } else { before });
}

#[kani::proof]
fn queued_output_tracks_each_write() {
    let wire = [0; RECORD_OUTPUT_CAP];
    let end: usize = kani::any();
    let sent: usize = kani::any();
    let closing: bool = kani::any();
    kani::assume(sent < end && end <= wire.len());

    let mut queue = TlsOutput::default();
    assert!(queue.queue(end, closing).is_ok());
    if sent != 0 {
        let step = queue.write_once(&wire, |_| Ok(sent));
        assert!(matches!(step, Ok(WriteStep::Progress(n)) if n.get() == sent));
    }

    let replacement: usize = kani::any();
    let replacement_close: bool = kani::any();
    assert!(queue.queue(replacement, replacement_close).is_err());

    let kind: u8 = kani::any();
    let written: usize = kani::any();
    let attempt = match kind {
        0 => Err(ErrorKind::WouldBlock.into()),
        1 => Err(ErrorKind::Interrupted.into()),
        2 => Err(ErrorKind::BrokenPipe.into()),
        _ => Ok(written),
    };
    let mut called = false;
    let step = queue.write_once(&wire, |pending| {
        called = true;
        assert!(std::ptr::eq(pending, &wire[sent..end]));
        attempt
    });
    assert!(called);

    let mut next = sent;
    match kind {
        0 | 1 => assert!(matches!(step, Ok(WriteStep::Blocked))),
        2 => assert_error(step, ErrorKind::BrokenPipe),
        _ if written == 0 => assert_error(step, ErrorKind::WriteZero),
        _ if written > end - sent => assert_error(step, ErrorKind::InvalidData),
        _ => {
            assert!(matches!(step, Ok(WriteStep::Progress(n)) if n.get() == written));
            next += written;
        }
    }

    let mut called = false;
    let step = queue.write_once(&wire, |pending| {
        called = true;
        assert!(next < end && std::ptr::eq(pending, &wire[next..end]));
        Err(ErrorKind::WouldBlock.into())
    });
    assert_eq!(called, next < end);
    if next < end {
        assert!(matches!(step, Ok(WriteStep::Blocked)));
    } else if closing {
        assert!(matches!(step, Ok(WriteStep::Shutdown)));
        assert!(queue.queue(replacement, replacement_close).is_err());
    } else {
        assert!(matches!(step, Ok(WriteStep::Drained)));
        assert_eq!(
            queue.queue(replacement, replacement_close).is_ok(),
            replacement <= wire.len()
        );
    }
}

fn assert_error(step: io::Result<WriteStep>, kind: ErrorKind) {
    assert!(matches!(step, Err(err) if err.kind() == kind));
}

#[kani::proof]
fn empty_output_never_calls_write() {
    let mut queue = TlsOutput::default();
    let wire = [0; RECORD_OUTPUT_CAP];
    let length: usize = kani::any();
    let closing: bool = kani::any();
    kani::assume(length == 0 || length > wire.len());
    assert_eq!(queue.queue(length, closing).is_ok(), length == 0);
    let step = queue.write_once(&wire, |_| {
        kani::assert(false, "empty output called write");
        Ok(0)
    });
    if length == 0 && closing {
        assert!(matches!(step, Ok(WriteStep::Shutdown)));
    } else {
        assert!(matches!(step, Ok(WriteStep::Drained)));
    }
}
