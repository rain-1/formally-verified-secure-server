#[path = "../src/tls_input.rs"]
mod tls_input;

use std::io;
use tls_input::*;

#[kani::proof]
#[kani::unwind(10)]
fn driver_receive_step_follows_the_core_result() {
    let mut wire = [0; RECORD_INPUT_CAP];
    let mut request = [0; REQUEST_CAP];
    let wire_base = wire.as_ptr();
    let request_base = request.as_ptr();
    let before_wire: usize = kani::any();
    let before_request: usize = kani::any();
    let mut wire_len = before_wire;
    let mut request_len = before_request;
    let words: [u32; 4] = kani::any();
    let callback_error: bool = kani::any();
    let stopped: bool = kani::any();
    let mut gate = ReceiveGate::default();
    assert!(gate
        .input(1, 0, || Ok([1, 0, 0, u32::from(stopped)]))
        .is_ok());

    let mut called = false;
    let mut invoked_core = false;
    let result = receive_pending(
        &mut wire,
        &mut wire_len,
        &mut request,
        &mut request_len,
        |pending, free| {
            called = true;
            assert!(before_wire != 0 && before_wire <= RECORD_INPUT_CAP);
            assert!(before_request <= REQUEST_CAP);
            assert!(std::ptr::eq(pending.as_ptr(), wire_base));
            assert_eq!(pending.len(), before_wire);
            assert!(std::ptr::eq(
                free.as_ptr(),
                request_base.wrapping_add(before_request)
            ));
            assert_eq!(free.len(), REQUEST_CAP - before_request);
            gate.input(pending.len(), free.len(), || {
                invoked_core = true;
                if callback_error {
                    Err(io::ErrorKind::Other.into())
                } else {
                    Ok(words)
                }
            })
        },
    );
    let fits = before_wire != 0 && before_wire <= RECORD_INPUT_CAP && before_request <= REQUEST_CAP;
    assert_eq!(called, fits);
    assert_eq!(invoked_core, fits && !stopped);
    let mut consumed = 0;
    let mut appended = 0;
    if before_wire == 0 {
        assert!(matches!(result, Ok(None)));
    } else if !fits || stopped || callback_error {
        assert!(result.is_err());
    } else {
        match Record::decode(words, before_wire, REQUEST_CAP - before_request) {
            None => assert!(result.is_err()),
            Some(expected) if expected.consumed == 0 => assert!(matches!(result, Ok(None))),
            Some(expected) => {
                let Ok(Some(actual)) = result else {
                    panic!("a complete record was lost");
                };
                assert_eq!(actual.consumed, expected.consumed);
                assert_eq!(actual.output, expected.output);
                assert_eq!(actual.app, expected.app);
                assert!(actual.disposition == expected.disposition);
                consumed = expected.consumed;
                appended = expected.app;
            }
        }
    }
    assert_eq!(wire_len, before_wire - consumed);
    assert_eq!(request_len, before_request + appended);
}

#[kani::proof]
fn record_words_match_contract() {
    let input_len: usize = kani::any();
    let app_cap: usize = kani::any();
    let words: [u32; 4] = kani::any();
    let [consumed, output, app, status] = words;
    let within_spans = u64::from(consumed) <= input_len as u64
        && u64::from(output) <= RECORD_OUTPUT_CAP as u64
        && u64::from(app) <= app_cap as u64;
    let disposition_valid = match status {
        0 => consumed != 0 || (output == 0 && app == 0),
        1 | 2 => consumed != 0 && app == 0,
        _ => false,
    };
    let result = Record::decode(words, input_len, app_cap);
    assert_eq!(result.is_some(), within_spans && disposition_valid);
    if let Some(record) = result {
        assert_eq!(record.consumed as u64, u64::from(consumed));
        assert_eq!(record.output as u64, u64::from(output));
        assert_eq!(record.app as u64, u64::from(app));
        let decoded_status = match record.disposition {
            Disposition::Continue => 0,
            Disposition::Fatal => 1,
            Disposition::Shutdown => 2,
        };
        assert_eq!(decoded_status, status);
    }
}

#[kani::proof]
fn consume_keeps_lengths_in_bounds() {
    let mut pending = [0; RECORD_INPUT_CAP];
    let input_len: usize = kani::any();
    let old_request_len: usize = kani::any();
    kani::assume(input_len <= RECORD_INPUT_CAP && old_request_len <= REQUEST_CAP);
    let words: [u32; 4] = kani::any();
    if let Some(record) = Record::decode(words, input_len, REQUEST_CAP - old_request_len) {
        if record.consumed == 0 {
            return;
        }
        let mut request_len = old_request_len;
        let remaining = record.consume(&mut pending[..input_len], &mut request_len);
        assert_eq!(input_len, record.consumed + remaining);
        assert_eq!(request_len, old_request_len + record.app);
        assert!(request_len <= REQUEST_CAP);
    }
}

#[kani::proof]
fn consume_preserves_pending_suffix() {
    const BUFFER_SIZE: usize = 32;
    let old: [u8; BUFFER_SIZE] = kani::any();
    let mut pending = old;
    let input_len: usize = kani::any();
    kani::assume(input_len <= BUFFER_SIZE);
    let words: [u32; 4] = kani::any();
    if let Some(record) = Record::decode(words, input_len, REQUEST_CAP) {
        if record.consumed == 0 {
            return;
        }
        let mut request_len = 0;
        let remaining = record.consume(&mut pending[..input_len], &mut request_len);
        let i: usize = kani::any();
        if i < remaining {
            assert_eq!(pending[i], old[record.consumed + i]);
        }
        if remaining <= i && i < BUFFER_SIZE {
            assert_eq!(pending[i], old[i]);
        }
    }
}

#[kani::proof]
fn receive_gate_transition_is_irreversible() {
    let mut gate = ReceiveGate::default();
    assert!(gate.is_open());
    let stopped: bool = kani::any();
    let initial = gate.input(1, 0, || Ok([1, 0, 0, u32::from(stopped)]));
    assert!(initial.is_ok());
    assert_eq!(gate.is_open(), !stopped);

    let input_len: usize = kani::any();
    let app_cap: usize = kani::any();
    let words: [u32; 4] = kani::any();
    let callback_error: bool = kani::any();
    let mut called = false;
    let result = gate.input(input_len, app_cap, || {
        called = true;
        if callback_error {
            Err(io::ErrorKind::Other.into())
        } else {
            Ok(words)
        }
    });
    let fits = input_len <= RECORD_INPUT_CAP && app_cap <= REQUEST_CAP;
    assert_eq!(called, !stopped && fits);
    let expected = if called && !callback_error {
        Record::decode(words, input_len, app_cap)
    } else {
        None
    };
    assert_eq!(result.is_ok(), expected.is_some());
    let continues = matches!(expected, Some(record) if record.disposition == Disposition::Continue);
    assert_eq!(gate.is_open(), continues);
    let retry = gate.input(1, 0, || {
        assert!(continues);
        Ok([1, 0, 0, 0])
    });
    assert_eq!(retry.is_ok(), continues);
    assert_eq!(gate.is_open(), continues);
    if let Err(error) = retry {
        assert_eq!(error.kind(), io::ErrorKind::ConnectionAborted);
    }
}
