use super::*;
use crate::connection_events::DrivePhase;
use crate::core::{Secret, STATE_LEN, TRANSCRIPT_LEN};
use crate::tls_input::ReceiveGate;
use std::ptr;

pub(super) struct NoIo;

impl Read for NoIo {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        unreachable!("this driver action cannot read the socket")
    }
}

impl Write for NoIo {
    fn write(&mut self, _: &[u8]) -> io::Result<usize> {
        unreachable!("this driver action cannot write the socket")
    }

    fn flush(&mut self) -> io::Result<()> {
        unreachable!("this driver action cannot flush the socket")
    }
}

impl ConnectionSocket for NoIo {
    fn half_close(&self) -> io::Result<()> {
        unreachable!("this driver action cannot shut down the socket")
    }
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(crate::core::Lib_Memzero0_memzero0, crate::core::model_wipe)]
fn guarded_snapshot_uses_the_same_live_spans_and_reply() {
    let wire_len: usize = kani::any();
    let request_len: usize = kani::any();
    let staged: usize = kani::any();
    let written: usize = kani::any();
    let reply_active: bool = kani::any();
    let consumed: usize = kani::any();
    let header_len: usize = kani::any();
    let body_start: usize = kani::any();
    let body_end: usize = kani::any();
    let sent: usize = kani::any();
    let closing: bool = kani::any();
    let parse_pending: bool = kani::any();
    kani::assume(wire_len <= RECORD_INPUT_CAP && request_len <= REQUEST_CAP);
    kani::assume(written <= staged && staged <= RECORD_OUTPUT_CAP);
    let blob = [0; 16];
    let site = Site {
        entries: &[],
        blob: &blob,
    };
    let reply = if reply_active {
        kani::assume(0 < consumed && consumed <= request_len && header_len <= HEADER_CAP);
        kani::assume(body_start <= body_end && body_end <= blob.len());
        kani::assume(sent <= header_len + (body_end - body_start));
        Some(Reply {
            consumed,
            header_len,
            body: body_start..body_end,
            close: kani::any(),
        })
    } else {
        kani::assume(sent == 0);
        None
    };

    let credentials = Credentials {
        chain: Vec::new(),
        key: Box::new(Secret([0; 32])),
        aes_ok: kani::any(),
        hybrid_required: false,
    };
    let phase: u8 = kani::any();
    let suite: u8 = kani::any();
    let gate_open: bool = kani::any();
    let mut receive = ReceiveGate::default();
    if !gate_open {
        assert!(receive.input(1, 0, || Ok([1, 0, 0, 1])).is_ok());
    }
    let mut state = Secret([0; STATE_LEN]);
    state.0[0] = phase;
    state.0[245] = suite;
    let mut output = TlsOutput::default();
    assert!(output.queue(staged, closing).is_ok());
    let tx = Box::new([0; RECORD_OUTPUT_CAP]);
    if written > 0 {
        assert!(output.write_once(&tx, |_| Ok(written)).is_ok());
    }
    // Zero is a valid monotonic timespec on the harness's Linux target.
    let last: ClockTime = kani::any();
    let connection = Connection {
        socket: NoIo,
        last,
        request: [0; REQUEST_CAP],
        request_len,
        header: [0; HEADER_CAP],
        reply,
        sent,
        lingering: kani::any(),
        tls: Some(TlsIo {
            state: TlsState {
                credentials: &credentials,
                state,
                transcript: Box::new([0; TRANSCRIPT_LEN]),
                receive,
            },
            rx: Box::new([0; RECORD_INPUT_CAP]),
            rx_len: wire_len,
            tx,
            output,
        }),
        interest: if kani::any() {
            Interest::Read
        } else {
            Interest::Write
        },
    };
    let snapshot = connection.capture_drive_snapshot(parse_pending).unwrap();
    let view = connection.tls_view(&site, parse_pending).unwrap();
    let tls = connection.tls.as_ref().unwrap();
    let wire = view.wire.unwrap();
    let request = view.request.unwrap();

    assert!(snapshot.tls_enabled);
    assert_eq!(view.native_phase, phase);
    assert_eq!(view.suite, matches!(phase, 1 | 2).then_some(suite));
    assert_eq!(view.aes_enabled, credentials.aes_ok);
    assert_eq!(view.gate_open, gate_open);
    assert_eq!(view.registered, connection.interest);
    assert_eq!(view.last_activity, last);
    assert_eq!(view.lingering, connection.lingering);
    assert_eq!(view.closing, closing);
    assert_eq!(view.parse_pending, parse_pending);
    assert_eq!(view.sent, sent);

    assert!(ptr::eq(wire.as_ptr(), tls.rx.as_ptr()));
    assert!(ptr::eq(request.as_ptr(), connection.request.as_ptr()));
    assert!(ptr::eq(view.queued.as_ptr(), tls.tx[written..].as_ptr()));
    assert_eq!(wire.len(), wire_len);
    assert_eq!(request.len(), request_len);
    assert_eq!(view.queued.len(), staged - written);

    let progress = snapshot.progress;
    assert_eq!(progress.wire_pending, wire.len());
    assert_eq!(progress.request_pending, request.len());
    assert_eq!(progress.output_pending, view.queued.len());
    assert_eq!(snapshot.reply_active, reply_active);
    assert_eq!(
        progress.phase,
        if view.closing {
            DrivePhase::Closing
        } else if view.parse_pending && view.reply.is_none() {
            DrivePhase::NeedsParse
        } else {
            DrivePhase::Serving
        }
    );
    if reply_active {
        let observed = view.reply.unwrap();
        let (header, body) = view.response.unwrap();
        assert!(ptr::eq(observed, connection.reply.as_ref().unwrap()));
        assert_eq!(observed.consumed, consumed);
        assert!(ptr::eq(header.as_ptr(), connection.header.as_ptr()));
        assert!(ptr::eq(body.as_ptr(), blob[body_start..].as_ptr()));
        assert_eq!(header.len(), header_len);
        assert_eq!(body.len(), body_end - body_start);
        assert_eq!(
            progress.response_remaining,
            header.len() + body.len() - view.sent
        );
    } else {
        assert!(view.reply.is_none() && view.response.is_none());
        assert_eq!(progress.response_remaining, 0);
    }
    kani::cover!(reply_active, "the full response is borrowed from the reply");
    kani::cover!(!reply_active, "a snapshot can have no reply");
}
