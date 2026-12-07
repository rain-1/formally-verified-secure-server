use super::*;
use crate::core::{Secret, STATE_LEN, TRANSCRIPT_LEN};
use crate::tls_input::ReceiveGate;
use std::ptr;

#[derive(Clone, Copy)]
struct SealCall {
    state: *const u8,
    plaintext: *const u8,
    length: usize,
    wire: *const u8,
    returned: u32,
    probe: usize,
    plaintext_byte: u8,
    ciphertext_byte: u8,
}

static mut SEAL_CALL: Option<SealCall> = None;
static mut SEAL_CALLED: bool = false;

unsafe extern "C" fn seal(state: *mut u8, plaintext: *const u8, length: u32, wire: *mut u8) -> u32 {
    let expected = unsafe {
        assert!(!SEAL_CALLED);
        SEAL_CALLED = true;
        SEAL_CALL.unwrap()
    };
    assert!(ptr::eq(state, expected.state));
    assert!(ptr::eq(plaintext, expected.plaintext));
    assert_eq!(length as usize, expected.length);
    assert!(ptr::eq(wire, expected.wire));
    if expected.probe < expected.length {
        assert_eq!(unsafe { *plaintext.add(expected.probe) }, expected.plaintext_byte);
    }
    if expected.returned as usize == expected.length + 22 {
        unsafe { *wire.add(expected.probe) = expected.ciphertext_byte };
    }
    expected.returned
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(crate::core::Lib_Memzero0_memzero0, crate::core::model_wipe)]
#[kani::stub(crate::core::Tls_ReceiveAbi_seal_app, seal)]
fn seal_action_observes_the_exact_staged_plaintext_and_queue() {
    let body: [u8; 8] = kani::any();
    let header: [u8; 8] = kani::any();
    let header_len: usize = kani::any();
    let body_start: usize = kani::any();
    let body_end: usize = kani::any();
    let sent: usize = kani::any();
    kani::assume(header_len <= header.len());
    kani::assume(body_start <= body_end && body_end <= body.len());
    let total = header_len + (body_end - body_start);
    kani::assume(sent < total);
    let credentials = Credentials {
        chain: Vec::new(),
        key: Box::new(Secret([0; 32])),
        aes_ok: kani::any(),
        hybrid_required: false,
    };
    let mut state = Secret([0; STATE_LEN]);
    state.0[0] = 2;
    let mut tls = TlsIo {
        state: TlsState {
            credentials: &credentials,
            state,
            transcript: Box::new([0; TRANSCRIPT_LEN]),
            receive: ReceiveGate::default(),
        },
        rx: Box::new([0; RECORD_INPUT_CAP]),
        rx_len: 0,
        tx: Box::new([0; RECORD_OUTPUT_CAP]),
        output: TlsOutput::default(),
    };
    let mut scratch = [0; MAX_PLAINTEXT];
    let probe: usize = kani::any();
    let length = total - sent;
    kani::assume(probe < length + 22);
    let plaintext_byte = if probe < length {
        let offset = sent + probe;
        if offset < header_len {
            header[offset]
        } else {
            body[body_start + offset - header_len]
        }
    } else {
        0
    };
    let returned = match kani::any::<u8>() {
        0 => 0,
        1 => (length + 22) as u32,
        _ => (length + 23) as u32,
    };
    let call = SealCall {
        state: tls.state.state.0.as_ptr(),
        plaintext: scratch.as_ptr(),
        length,
        wire: tls.tx.as_ptr(),
        returned,
        probe,
        plaintext_byte,
        ciphertext_byte: kani::any(),
    };
    unsafe { SEAL_CALL = Some(call) };
    let success = returned as usize == length + 22;
    let expected_sent = if success { total } else { sent };
    let expected_error = if returned == 0 {
        io::ErrorKind::ConnectionAborted
    } else {
        io::ErrorKind::InvalidData
    };
    let head_left = &header[sent.min(header_len)..header_len];
    let body_left = &body[body_start + sent.saturating_sub(header_len)..body_end];
    let mut cursor = sent;
    let mut observed = false;
    let result = tls.stage_reply(
        &mut scratch,
        head_left,
        body_left,
        &mut cursor,
        &mut |event| {
            let DriveObservation::SealReply {
                plaintext,
                native_word,
                result,
                sent_before,
                sent_after,
                output,
            } = event
            else {
                unreachable!("staging reports the native seal");
            };
            assert!(!observed && unsafe { SEAL_CALLED });
            observed = true;
            assert_eq!((sent_before, sent_after), (sent, expected_sent));
            assert_eq!(native_word, Some(returned));
            let plaintext = plaintext.unwrap();
            assert!(ptr::eq(plaintext.as_ptr(), call.plaintext));
            assert_eq!(plaintext.len(), length);
            if probe < length {
                assert_eq!(plaintext[probe], plaintext_byte);
            }
            assert!(ptr::eq(output.as_ptr(), call.wire));
            if success {
                assert!(result.is_ok());
                assert_eq!(output.len(), length + 22);
                assert_eq!(output[probe], call.ciphertext_byte);
            } else {
                assert!(matches!(result, Err(error) if error.kind() == expected_error));
                assert!(output.is_empty());
            }
        },
    );
    assert!(observed);
    assert_eq!(cursor, expected_sent);
    if success {
        assert!(result.is_ok());
    } else {
        assert!(matches!(result, Err(error) if error.kind() == expected_error));
    }
    kani::cover!(success && sent < header_len && header_len < total);
    kani::cover!(success && header_len < sent);
    kani::cover!(returned == 0);
    kani::cover!(returned != 0 && !success);
}

struct NoTransport;

impl Read for NoTransport {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        unreachable!("reply retirement does not read")
    }
}

impl Write for NoTransport {
    fn write(&mut self, _: &[u8]) -> io::Result<usize> {
        unreachable!("reply retirement queues the alert for the next write")
    }

    fn flush(&mut self) -> io::Result<()> {
        unreachable!("reply retirement does not flush")
    }
}

impl ConnectionSocket for NoTransport {
    fn half_close(&self) -> io::Result<()> {
        unreachable!("TLS half-close follows the retirement action")
    }
}

#[derive(Clone, Copy)]
struct CloseCall {
    state: *mut u8,
    wire: *mut u8,
    returned: u32,
    probe: usize,
    marker: u8,
}

static mut CLOSE_CALL: Option<CloseCall> = None;
static mut CLOSE_CALLED: bool = false;

unsafe fn close_notify(state: *mut u8, wire: *mut u8) -> u32 {
    let expected = unsafe {
        assert!(!CLOSE_CALLED);
        CLOSE_CALLED = true;
        CLOSE_CALL.unwrap()
    };
    assert!(ptr::eq(state, expected.state));
    assert!(ptr::eq(wire, expected.wire));
    if expected.returned == 24 {
        unsafe { *wire.add(expected.probe) = expected.marker };
    }
    expected.returned
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(crate::core::Lib_Memzero0_memzero0, crate::core::model_wipe)]
#[kani::stub(crate::core::Tls_ReceiveAbi_close_notify, close_notify)]
fn retirement_action_reports_its_exact_close_result() {
    let pending: usize = kani::any();
    let consumed: usize = kani::any();
    kani::assume(0 < consumed && consumed <= pending && pending <= REQUEST_CAP);
    let credentials = Credentials {
        chain: Vec::new(),
        key: Box::new(Secret([0; 32])),
        aes_ok: kani::any(),
        hybrid_required: false,
    };
    let mut state = Secret([0; STATE_LEN]);
    state.0[0] = 2;
    let mut connection = Connection {
        socket: NoTransport,
        last: 0,
        request: [0; REQUEST_CAP],
        request_len: pending,
        header: [0; HEADER_CAP],
        reply: Some(Reply {
            consumed,
            header_len: 1,
            body: 0..1,
            close: true,
        }),
        sent: 2,
        lingering: false,
        tls: Some(TlsIo {
            state: TlsState {
                credentials: &credentials,
                state,
                transcript: Box::new([0; TRANSCRIPT_LEN]),
                receive: ReceiveGate::default(),
            },
            rx: Box::new([0; RECORD_INPUT_CAP]),
            rx_len: 0,
            tx: Box::new([0; RECORD_OUTPUT_CAP]),
            output: TlsOutput::default(),
        }),
        interest: Interest::Write,
    };
    let request = connection.request.as_ptr();
    let tls = connection.tls.as_mut().unwrap();
    let returned = match kani::any::<u8>() {
        0 => 0,
        1 => 24,
        _ => 25,
    };
    let call = CloseCall {
        state: tls.state.state.0.as_mut_ptr(),
        wire: tls.tx.as_mut_ptr(),
        returned,
        probe: kani::any(),
        marker: kani::any(),
    };
    kani::assume(call.probe < 24);
    unsafe { CLOSE_CALL = Some(call) };
    let mut scratch = [0; MAX_PLAINTEXT];
    let mut parse_pending = true;
    let mut observed = false;
    let result = connection.respond(
        &Site {
            entries: &[],
            blob: &[0],
        },
        &mut scratch,
        &mut parse_pending,
        &mut |event| {
            let DriveObservation::RetireReply {
                consumed: reported,
                result: Ok(Retirement::Close),
                pending_request,
                sent_after: 0,
                reply_active: false,
                close: Some(CloseObservation { native_word, result, output }),
            } = event
            else {
                unreachable!("the retirement and its close result belong to one report")
            };
            assert!(!observed && unsafe { CLOSE_CALLED });
            observed = true;
            assert_eq!(reported, consumed);
            assert_eq!(native_word, Some(returned));
            assert_eq!(pending_request.len(), pending);
            assert!(ptr::eq(pending_request.as_ptr(), request));
            assert!(ptr::eq(output.as_ptr(), call.wire));
            if returned == 25 {
                assert!(matches!(result, Err(error) if error.kind() == io::ErrorKind::InvalidData));
                assert!(output.is_empty());
            } else {
                assert_eq!(result.as_ref().ok().copied(), Some(returned as usize));
                assert_eq!(output.len(), returned as usize);
                if returned == 24 {
                    assert_eq!(output[call.probe], call.marker);
                }
            }
        },
    );
    assert!(observed && !parse_pending);
    assert!(connection.reply.is_none() && !connection.lingering);
    assert_eq!(connection.request_len, pending);
    assert_eq!(
        connection.tls.as_ref().unwrap().output.is_closing(),
        returned != 25
    );
    if returned == 25 {
        assert!(matches!(result, Err(error) if error.kind() == io::ErrorKind::InvalidData));
    } else {
        assert!(matches!(result, Ok(ControlFlow::Continue(()))));
    }
    kani::cover!(returned == 0);
    kani::cover!(returned == 24);
    kani::cover!(returned == 25);
}
