#[allow(dead_code)]
#[path = "../src/connection_events.rs"]
mod connection_events;
#[allow(dead_code)]
#[path = "../src/socket_io.rs"]
mod socket_io;
#[allow(dead_code)]
#[path = "../src/tls_input.rs"]
mod tls_input;

use connection_events::drive_socket_read;
use socket_io::{
    process_tls_input, read_once, ReadObservation, ReceiveStep, TlsOutput, Transfer,
    TransferObservation,
};
use std::{io::ErrorKind, ptr};
use tls_input::{ReceiveGate, RECORD_INPUT_CAP, RECORD_OUTPUT_CAP, REQUEST_CAP};

#[kani::proof]
fn socket_read_preserves_pending_and_appends_the_reported_prefix() {
    let mut buffer: [u8; RECORD_INPUT_CAP] = kani::any();
    let capacity: usize = kani::any();
    let sample: usize = kani::any();
    kani::assume(capacity <= buffer.len() && sample < buffer.len());
    let original = buffer[sample];
    let start: usize = kani::any();
    let count: usize = kani::any();
    let situation: u8 = kani::any();
    let byte: u8 = kani::any();
    let base = buffer.as_mut_ptr();
    let mut filled = start;
    let mut called = false;
    let step = read_once(&mut buffer[..capacity], &mut filled, |free| {
        called = true;
        assert!(start < capacity);
        assert_eq!(free.len(), capacity - start);
        assert!(ptr::eq(free.as_ptr(), base.wrapping_add(start)));
        if start <= sample && sample < capacity {
            free[sample - start] = byte;
        }
        match situation {
            0 => Err(ErrorKind::WouldBlock.into()),
            1 => Err(ErrorKind::Interrupted.into()),
            2 => Err(ErrorKind::ConnectionReset.into()),
            _ => Ok(count),
        }
    });

    assert_eq!(called, start < capacity);
    let next = if start >= capacity {
        assert!(matches!(&step, Err(err) if err.kind() == ErrorKind::InvalidData));
        start
    } else {
        match situation {
            0 | 1 => assert!(matches!(&step, Ok(Transfer::Retry))),
            2 => assert!(matches!(&step, Err(err) if err.kind() == ErrorKind::ConnectionReset)),
            _ if count == 0 => {
                assert!(matches!(&step, Err(err) if err.kind() == ErrorKind::UnexpectedEof));
            }
            _ if count > capacity - start => {
                assert!(matches!(&step, Err(err) if err.kind() == ErrorKind::InvalidData));
            }
            _ => assert!(matches!(&step, Ok(Transfer::Transferred(n)) if n.get() == count)),
        }
        if situation > 2 && count <= capacity - start {
            start + count
        } else {
            start
        }
    };
    assert_eq!(filled, next);
    let observation =
        TransferObservation::from_result(step.as_ref().map(|result| Some(*result)), |count| {
            &buffer[filled - count..filled]
        });
    match (step.as_ref(), observation) {
        (Ok(Transfer::Transferred(count)), TransferObservation::Transferred(bytes)) => {
            assert!(ptr::eq(bytes, &buffer[start..next]));
            assert_eq!(bytes.len(), count.get());
        }
        (Ok(Transfer::Retry), TransferObservation::Retry) => {}
        (Err(error), TransferObservation::Failed(observed)) => assert!(ptr::eq(error, observed)),
        _ => panic!("the read observation must preserve the result"),
    }

    // Pick any byte. The wrapper preserves the old prefix and any byte
    // written by the callback within the suffix offered to it.
    let expected = if called && start <= sample && sample < capacity {
        byte
    } else {
        original
    };
    assert_eq!(buffer[sample], expected);
}

#[kani::proof]
fn initial_read_chooses_the_correct_buffer_and_updates_activity() {
    let mut tls = [0; RECORD_INPUT_CAP];
    let mut request = [0; REQUEST_CAP];
    let tls_sample: usize = kani::any();
    let req_sample: usize = kani::any();
    kani::assume(tls_sample < tls.len() && req_sample < request.len());
    let prior_tls: u8 = kani::any();
    let prior_req: u8 = kani::any();
    tls[tls_sample] = prior_tls;
    request[req_sample] = prior_req;
    let tls_base = tls.as_mut_ptr();
    let req_base = request.as_mut_ptr();
    let has_tls: bool = kani::any();
    let readable: bool = kani::any();
    let mut tls_len: usize = kani::any();
    let mut request_len: usize = kani::any();
    let initial_tls = tls_len;
    let initial_req = request_len;
    let (base, start, cap, sample) = if has_tls {
        (tls_base, initial_tls, RECORD_INPUT_CAP, tls_sample)
    } else {
        (req_base, initial_req, REQUEST_CAP, req_sample)
    };

    let previous_activity: u64 = kani::any();
    let new_activity: u64 = kani::any();
    let mut activity = previous_activity;
    let mut timed = false;
    let mut called = false;
    let result_kind: u8 = kani::any();
    let count: usize = kani::any();
    let byte: u8 = kani::any();
    let result = drive_socket_read(
        readable,
        (&mut request, &mut request_len),
        has_tls.then_some((&mut tls[..], &mut tls_len)),
        &mut activity,
        || {
            timed = true;
            new_activity
        },
        |offered| {
            called = true;
            assert!(start < cap);
            assert_eq!(offered.len(), cap - start);
            assert!(ptr::eq(offered.as_ptr(), base.wrapping_add(start)));
            if start <= sample {
                offered[sample - start] = byte;
            }
            match result_kind {
                0 => Err(ErrorKind::WouldBlock.into()),
                1 => Err(ErrorKind::Interrupted.into()),
                2 => Err(ErrorKind::ConnectionReset.into()),
                _ => Ok(count),
            }
        },
    );

    assert_eq!(called, readable && start < cap);
    let advanced = called && result_kind > 2 && count != 0 && count <= cap - start;
    let delta = if advanced { count } else { 0 };
    assert_eq!(
        activity,
        if advanced {
            new_activity
        } else {
            previous_activity
        }
    );
    assert_eq!(timed, advanced);
    assert_eq!(tls_len, initial_tls + if has_tls { delta } else { 0 });
    assert_eq!(request_len, initial_req + if has_tls { 0 } else { delta });
    let (selected, filled) = if has_tls {
        (&tls[..], tls_len)
    } else {
        (&request[..], request_len)
    };
    let read = ReadObservation::from_result(selected, filled, result.as_ref().copied());
    assert_eq!(read.capacity, cap);
    if let Some(pending) = read.pending {
        assert_eq!(pending.len(), start + delta);
        assert!(ptr::eq(pending.as_ptr(), base));
    } else {
        assert!(start > cap);
    }
    match &read.transfer {
        TransferObservation::Skipped => assert!(!readable),
        TransferObservation::Retry => assert!(called && result_kind < 2 && start < cap),
        TransferObservation::Transferred(bytes) => {
            assert!(advanced);
            assert!(ptr::eq(*bytes, &selected[start..filled]));
            assert!(bytes.len() > 0 && bytes.len() <= cap - start);
        }
        TransferObservation::Failed(observed) => {
            assert!(matches!(&result, Err(error) if ptr::eq(error, *observed)));
        }
    }
    let changed_sample = called && start <= sample;
    assert_eq!(
        tls[tls_sample],
        if has_tls && changed_sample {
            byte
        } else {
            prior_tls
        }
    );
    assert_eq!(
        request[req_sample],
        if !has_tls && changed_sample {
            byte
        } else {
            prior_req
        }
    );
    if !readable {
        assert!(matches!(result, Ok(None)));
    } else if advanced {
        assert!(matches!(result, Ok(Some(Transfer::Transferred(n))) if n.get() == count));
    } else if called && result_kind < 2 {
        assert!(matches!(result, Ok(Some(Transfer::Retry))));
    } else {
        let expected = if !called {
            ErrorKind::InvalidData
        } else if result_kind == 2 {
            ErrorKind::ConnectionReset
        } else if count == 0 {
            ErrorKind::UnexpectedEof
        } else {
            ErrorKind::InvalidData
        };
        assert!(matches!(result, Err(error) if error.kind() == expected));
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn readable_wake_presents_the_assembled_prefix_to_tls() {
    let mut wire = [0; RECORD_INPUT_CAP];
    let base = wire.as_ptr();
    let offset: usize = kani::any();
    let count: usize = kani::any();
    let sample: usize = kani::any();
    kani::assume(offset < RECORD_INPUT_CAP && 0 < count && count <= RECORD_INPUT_CAP - offset);
    kani::assume(sample < RECORD_INPUT_CAP);
    // Track an arbitrary byte through the real receive allocation. The
    // callback may set any byte in the newly reported prefix.
    let original: u8 = kani::any();
    wire[sample] = original;
    let retry: bool = kani::any();
    let supplied: u8 = kani::any();
    let mut filled = offset;
    let mut request = [0; REQUEST_CAP];
    let mut request_len = 0;
    let mut activity = false;
    let step = drive_socket_read(
        true,
        (&mut request, &mut request_len),
        Some((&mut wire, &mut filled)),
        &mut activity,
        || true,
        |free| {
            if retry {
                return Err(ErrorKind::WouldBlock.into());
            }
            if offset <= sample && sample < offset + count {
                free[sample - offset] = supplied;
            }
            Ok(count)
        },
    );
    if retry {
        assert!(matches!(step, Ok(Some(Transfer::Retry))));
    } else {
        assert!(matches!(step, Ok(Some(Transfer::Transferred(n))) if n.get() == count));
    }
    assert_eq!(activity, !retry);
    let expected_len = offset + if retry { 0 } else { count };
    assert_eq!(filled, expected_len);
    let expected_sample = if !retry && offset <= sample {
        supplied
    } else {
        original
    };

    let mut transmit = [0; RECORD_OUTPUT_CAP];
    let mut output = TlsOutput::default();
    let mut gate = ReceiveGate::default();
    let mut offered = false;
    let result = process_tls_input(
        (&mut wire, &mut filled),
        (&mut request, &mut request_len),
        (&mut transmit, &mut output),
        &mut gate,
        |gate, pending, _, app| {
            offered = true;
            assert_eq!(pending.len(), expected_len);
            assert_eq!(app.len(), REQUEST_CAP);
            assert!(std::ptr::eq(pending.as_ptr(), base));
            if sample < expected_len {
                assert_eq!(pending[sample], expected_sample);
            }
            gate.input(pending.len(), app.len(), || Ok([0; 4]))
        },
        |_, _| unreachable!(),
    );
    let expected = if expected_len == 0 {
        ReceiveStep::EmptyInput
    } else {
        ReceiveStep::NeedMore
    };
    assert_eq!(result.ok(), Some(expected));
    assert_eq!(offered, expected_len != 0);
    assert_eq!(filled, expected_len);
    assert_eq!(request_len, 0);
}
