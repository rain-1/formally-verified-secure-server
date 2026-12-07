use super::snapshot_proof::NoIo;
use super::*;
use crate::core::{Secret, STATE_LEN, TRANSCRIPT_LEN};
use crate::tls_input::{Disposition, ReceiveGate, Record};
use std::ptr;

#[derive(Clone, Copy)]
struct ReceiveCall {
    wire: *const [u8],
    app: *const [u8],
    output: *const u8,
    words: [u32; 4],
    close_len: u32,
}

static mut RECEIVE_CALL: Option<ReceiveCall> = None;
static mut INPUT_CALLED: bool = false;
static mut CLOSE_CALLED: bool = false;

fn input<'cred>(
    tls: &mut TlsState<'cred>,
    wire: &[u8],
    output: &mut [u8; RECORD_OUTPUT_CAP],
    app: &mut [u8],
    native: &mut Option<NativeInputReport>,
) -> io::Result<Record>
where
    'cred: 'cred,
{
    let call = unsafe {
        assert!(!INPUT_CALLED);
        INPUT_CALLED = true;
        RECEIVE_CALL.unwrap()
    };
    assert!(ptr::eq(wire, call.wire));
    assert!(ptr::eq(&*app, call.app));
    assert!(ptr::eq(output.as_ptr(), call.output));
    *native = Some(NativeInputReport {
        kind: crate::tls_input::NativeInputKind::Records,
        wire_len: wire.len(),
        app_capacity: app.len(),
        words: call.words,
    });
    tls.receive.input(wire.len(), app.len(), || Ok(call.words))
}

unsafe extern "C" fn close(state: *mut u8, out: *mut u8) -> u32 {
    assert!(INPUT_CALLED && !CLOSE_CALLED);
    CLOSE_CALLED = true;
    assert_eq!(state.read(), 2);
    let call = RECEIVE_CALL.unwrap();
    assert!(ptr::eq(out, call.output));
    call.close_len
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(crate::core::Lib_Memzero0_memzero0, crate::core::model_wipe)]
#[kani::stub(TlsState::input, input)]
#[kani::stub(crate::core::Tls_ReceiveAbi_close_notify, close)]
#[kani::stub(Record::consume, crate::core::model_consume_counts)]
fn receive_action_observes_the_committed_spans() {
    // The ABI harness proves the input wrapper and the compaction harness
    // proves the suffix copy. This action checks their counts and borrows.
    let wire_len: usize = kani::any();
    let request_len: usize = kani::any();
    kani::assume(wire_len <= RECORD_INPUT_CAP && request_len <= REQUEST_CAP);
    let phase: u8 = kani::any();
    kani::assume(phase == 2 || (phase < 2 && wire_len == 0 && request_len == 0));

    let consumed: u32 = kani::any();
    let emitted: u32 = kani::any();
    let delivered: u32 = kani::any();
    let status: u32 = kani::any();
    let close_len: u32 = kani::any();
    kani::assume(consumed as usize <= wire_len && emitted as usize <= RECORD_OUTPUT_CAP);
    kani::assume(delivered as usize <= REQUEST_CAP - request_len && status <= 2);
    kani::assume(if consumed == 0 {
        emitted == 0 && delivered == 0 && status == 0
    } else if status == 0 {
        emitted == 0
    } else {
        delivered == 0 && (status != 2 || emitted == 0)
    });
    kani::assume(matches!(close_len, 0 | 24 | 25));

    let suite: u8 = kani::any();
    let credentials = Credentials {
        chain: Vec::new(),
        key: Box::new(Secret([0; 32])),
        aes_ok: kani::any(),
        hybrid_required: false,
    };
    let mut state = Secret([0; STATE_LEN]);
    let state_offset: usize = kani::any();
    kani::assume(state_offset < STATE_LEN);
    state.0[state_offset] = kani::any();
    state.0[0] = phase;
    state.0[245] = suite;
    let state_byte_before = state.0[state_offset];
    let mut connection = Connection {
        socket: NoIo,
        last: 0,
        request: [0; REQUEST_CAP],
        request_len,
        header: [0; HEADER_CAP],
        reply: None,
        sent: 0,
        lingering: false,
        tls: Some(TlsIo {
            state: TlsState {
                credentials: &credentials,
                state,
                transcript: Box::new([0; TRANSCRIPT_LEN]),
                receive: ReceiveGate::default(),
            },
            rx: Box::new([0; RECORD_INPUT_CAP]),
            rx_len: wire_len,
            tx: Box::new([0; RECORD_OUTPUT_CAP]),
            output: TlsOutput::default(),
        }),
        interest: Interest::Read,
    };
    let tls = connection.tls.as_ref().unwrap();
    let request = connection.request.as_ptr();
    let call = ReceiveCall {
        wire: &tls.rx[..wire_len],
        app: &connection.request[request_len..],
        output: tls.tx.as_ptr(),
        words: [consumed, emitted, delivered, status],
        close_len,
    };
    let wire: *const u8 = tls.rx.as_ptr();
    unsafe { RECEIVE_CALL = Some(call) };

    let synthesized_close = status == 2 && emitted == 0;
    let close_failed = synthesized_close && close_len == 25;
    let queued = if close_failed {
        0
    } else if synthesized_close {
        close_len
    } else {
        emitted
    } as usize;
    let record = Record {
        consumed: consumed as usize,
        output: emitted as usize,
        app: delivered as usize,
        disposition: match status {
            0 => Disposition::Continue,
            1 => Disposition::Fatal,
            _ => Disposition::Shutdown,
        },
    };
    let before_parse: bool = kani::any();
    let mut parse_pending = before_parse;
    let mut observed = false;
    let action = connection.receive_tls(&mut parse_pending, &mut |event| {
        let DriveObservation::ReceiveTls {
            phase_before,
            phase_after,
            suite_before,
            suite_after,
            gate_open_before,
            gate_open_after,
            native,
            fallback_close_word,
            result,
            spans,
        } = event
        else {
            unreachable!("receive reports its own action");
        };
        assert!(!observed);
        observed = true;
        assert_eq!((phase_before, phase_after), (phase, phase));
        let negotiated = (phase != 0).then_some(suite);
        assert_eq!((suite_before, suite_after), (negotiated, negotiated));
        assert!(gate_open_before);
        assert_eq!(gate_open_after, status == 0);
        assert_eq!(fallback_close_word, synthesized_close.then_some(close_len));
        crate::core::assert_native_input_report(
            native,
            (wire_len != 0).then_some(NativeInputReport {
                kind: crate::tls_input::NativeInputKind::Records,
                wire_len,
                app_capacity: REQUEST_CAP - request_len,
                words: call.words,
            }),
        );

        assert!(ptr::eq(spans.pending_wire.as_ptr(), wire));
        assert_eq!(spans.pending_wire.len(), wire_len - record.consumed);
        assert!(ptr::eq(spans.pending_request.as_ptr(), request));
        assert_eq!(spans.pending_request.len(), request_len + record.app);
        assert!(ptr::eq(
            spans.application.as_ptr(),
            request.wrapping_add(request_len)
        ));
        assert_eq!(spans.application.len(), record.app);
        assert!(ptr::eq(spans.output.as_ptr(), call.output));
        assert_eq!(spans.output.len(), queued);
        assert_eq!(spans.closing, status != 0 && !close_failed);
        if wire_len == 0 {
            assert!(matches!(result, Ok(ReceiveStep::EmptyInput)));
        } else if record.consumed == 0 {
            assert!(matches!(result, Ok(ReceiveStep::NeedMore)));
        } else if close_failed {
            assert!(matches!(result, Err(failure)
                if failure.committed == Some(record)
                && failure.error.kind() == io::ErrorKind::InvalidData));
        } else {
            assert!(
                matches!(result, Ok(ReceiveStep::Progress { record: seen, queued: count })
                if *seen == record && *count == queued)
            );
        }
    });

    assert!(observed);
    assert_eq!(unsafe { INPUT_CALLED }, wire_len != 0);
    assert_eq!(unsafe { CLOSE_CALLED }, synthesized_close);
    if wire_len == 0 {
        let tls = connection.tls.as_ref().unwrap();
        assert_eq!(tls.state.state.0[state_offset], state_byte_before);
    }
    assert_eq!(
        connection.tls.as_ref().unwrap().rx_len,
        wire_len - record.consumed
    );
    assert_eq!(connection.request_len, request_len + record.app);
    if close_failed {
        assert!(matches!(action, Err(error) if error.kind() == io::ErrorKind::InvalidData));
    } else if record.consumed == 0 {
        assert!(matches!(action, Ok(ControlFlow::Break(Interest::Read))));
    } else {
        assert!(matches!(action, Ok(ControlFlow::Continue(()))));
    }
    assert_eq!(
        parse_pending,
        if record.consumed == 0 || close_failed {
            before_parse
        } else {
            record.app != 0
        }
    );
    kani::cover!(phase == 0 && wire_len == 0);
    kani::cover!(phase == 1 && wire_len == 0);
    kani::cover!(phase == 2 && wire_len == 0);
    kani::cover!(wire_len > 0 && record.consumed == 0);
    kani::cover!(record.app > 0 && record.consumed < wire_len);
    kani::cover!(status == 1 && queued > 0);
    kani::cover!(synthesized_close && queued == 24);
    kani::cover!(close_failed);
}
