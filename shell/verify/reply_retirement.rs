#[allow(dead_code)]
#[path = "../src/socket_io.rs"]
mod socket_io;
#[allow(dead_code)]
#[path = "../src/tls_input.rs"]
mod tls_input;

use socket_io::{retire_reply, Reply, Retirement, TlsOutput, WriteStep};
use std::io::ErrorKind;
use tls_input::{RECORD_OUTPUT_CAP, REQUEST_CAP};

#[kani::proof]
#[kani::unwind(12)]
fn retirement_requires_a_complete_response_and_a_drained_queue() {
    let mut request = [0; REQUEST_CAP];
    let original_len: usize = kani::any();
    let mut request_len = original_len;
    let original_sent: usize = kani::any();
    let mut sent = original_sent;
    let consumed: usize = kani::any();
    let header_len: usize = kani::any();
    let body_len: usize = kani::any();
    let close: bool = kani::any();
    let has_reply: bool = kani::any();
    let mut reply = has_reply.then_some(Reply {
        consumed,
        header_len,
        body: 0..body_len,
        close,
    });

    let tls: bool = kani::any();
    let queued: usize = kani::any();
    let written: usize = kani::any();
    let terminal_output: bool = kani::any();
    kani::assume(written <= queued && queued <= RECORD_OUTPUT_CAP);
    let mut output = TlsOutput::default();
    assert!(output.queue(queued, terminal_output).is_ok());
    if written != 0 {
        let wire = [0; RECORD_OUTPUT_CAP];
        let result = output.write_once(&wire, |_| Ok(written));
        assert!(matches!(result, Ok(WriteStep::Progress(_))));
    }

    let result = retire_reply(
        &mut reply,
        &mut sent,
        &mut request,
        &mut request_len,
        tls.then_some(&output),
    );
    let size = header_len as u128 + body_len as u128;
    let drained = !tls || (written == queued && !terminal_output);
    let mut retired = false;
    if !has_reply {
        assert!(matches!(result, Ok(Retirement::Pending)));
    } else if original_sent as u128 > size {
        assert!(matches!(result, Err(err) if err.kind() == ErrorKind::InvalidData));
    } else if original_sent as u128 != size || !drained {
        assert!(matches!(result, Ok(Retirement::Pending)));
    } else if consumed == 0 || consumed > original_len || original_len > REQUEST_CAP {
        assert!(matches!(result, Err(err) if err.kind() == ErrorKind::InvalidData));
    } else {
        let expected = if close {
            Retirement::Close
        } else {
            Retirement::KeepAlive
        };
        assert!(matches!(result, Ok(action) if action == expected));
        retired = true;
    }
    assert_eq!(reply.is_none(), retired || !has_reply);
    if let Some(reply) = reply {
        assert_eq!(reply.consumed, consumed);
        assert_eq!(reply.header_len, header_len);
        assert_eq!(reply.body, 0..body_len);
        assert_eq!(reply.close, close);
    }
    assert_eq!(sent, if retired { 0 } else { original_sent });
    assert_eq!(
        request_len,
        if retired && !close {
            original_len - consumed
        } else {
            original_len
        }
    );
}

#[kani::proof]
#[kani::unwind(12)]
fn retirement_preserves_bytes_in_a_bounded_buffer() {
    const BYTE_PROOF_CAP: usize = 32;
    let mut request: [u8; BYTE_PROOF_CAP] = kani::any();
    let mut filled: usize = kani::any();
    let consumed: usize = kani::any();
    let sample: usize = kani::any();
    let close: bool = kani::any();
    kani::assume(0 < consumed && consumed <= filled && filled <= request.len());
    kani::assume(sample < request.len());
    let remaining = filled - consumed;
    let expected = if !close && sample < remaining {
        request[consumed + sample]
    } else {
        request[sample]
    };
    let mut sent = 12;
    let mut reply = Some(Reply {
        consumed,
        header_len: 5,
        body: 32..39,
        close,
    });
    let result = retire_reply(&mut reply, &mut sent, &mut request, &mut filled, None);
    let action = if close {
        Retirement::Close
    } else {
        Retirement::KeepAlive
    };
    assert!(matches!(result, Ok(result) if result == action));
    assert_eq!(request[sample], expected);
}
