#[allow(dead_code)]
#[path = "../src/socket_io.rs"]
mod socket_io;
#[allow(dead_code)]
#[path = "../src/tls_input.rs"]
mod tls_input;

use socket_io::{response_offsets, Reply, TlsOutput, WriteStep};
use std::{io::ErrorKind, ptr};
use tls_input::RECORD_OUTPUT_CAP;

const HEADER_CAP: usize = 4096;
const MAX_PLAINTEXT: usize = 16384;

#[kani::proof]
fn response_cursor_selects_exact_suffixes() {
    let header: usize = kani::any();
    let body: usize = kani::any();
    let sent: usize = kani::any();
    let offsets = response_offsets(header, body, sent);
    assert_eq!(
        offsets.is_some(),
        sent as u128 <= header as u128 + body as u128
    );
    if let Some((head_offset, body_offset)) = offsets {
        assert!(head_offset <= header && body_offset <= body);
        assert_eq!(head_offset + body_offset, sent);
        assert!(body_offset == 0 || head_offset == header);
    }
}

#[kani::proof]
#[kani::unwind(12)]
fn staging_checks_progress_and_queues_the_exact_wire_prefix() {
    let mut scratch = [0; MAX_PLAINTEXT];
    let scratch_base = scratch.as_ptr();
    let mut wire = [0; RECORD_OUTPUT_CAP];
    let wire_base = wire.as_ptr();
    let head = [0; HEADER_CAP];
    let body = [0; MAX_PLAINTEXT + 1];
    let capacity: usize = kani::any();
    let head_len: usize = kani::any();
    let body_len: usize = kani::any();
    kani::assume(capacity <= scratch.len() && head_len <= head.len() && body_len <= body.len());
    let previous: usize = kani::any();
    let already_written: usize = kani::any();
    let closing: bool = kani::any();
    kani::assume(already_written <= previous && previous <= wire.len());
    let mut output = TlsOutput::default();
    assert!(output.queue(previous, closing).is_ok());
    if already_written != 0 {
        let write = output.write_once(&wire, |_| Ok(already_written));
        assert!(matches!(write, Ok(WriteStep::Progress(_))));
    }

    let initial: usize = kani::any();
    let mut sent = initial;
    let reported: usize = kani::any();
    let seal_fails: bool = kani::any();
    let sample: usize = kani::any();
    let byte: u8 = kani::any();
    kani::assume(sample < wire.len());
    let len = capacity.min(head_len + body_len);
    let mut called = false;
    let result = output.stage_application(
        &mut wire,
        &mut scratch[..capacity],
        &head[..head_len],
        &body[..body_len],
        &mut sent,
        |plain, target| {
            called = true;
            assert_eq!(plain.len(), len);
            assert!(ptr::eq(plain.as_ptr(), scratch_base));
            assert!(ptr::eq(target.as_ptr(), wire_base));
            target[sample] = byte;
            if seal_fails {
                Err(ErrorKind::ConnectionAborted.into())
            } else {
                Ok(reported)
            }
        },
    );
    let can_call = already_written == previous
        && !closing
        && head_len <= capacity
        && len != 0
        && initial.checked_add(len).is_some();
    assert_eq!(called, can_call);
    let committed = can_call && !seal_fails && reported > 0 && reported <= wire.len();
    assert_eq!(result.is_ok(), committed);
    assert_eq!(sent, if committed { initial + len } else { initial });

    let pending = if committed {
        0..reported
    } else {
        already_written..previous
    };
    let mut offered = false;
    let step = output.write_once(&wire, |pending| {
        offered = true;
        assert!(!pending.is_empty());
        let expected = if committed {
            &wire[..reported]
        } else {
            &wire[already_written..previous]
        };
        assert!(ptr::eq(pending, expected));
        if committed && sample < reported {
            assert_eq!(pending[sample], byte);
        }
        Err(ErrorKind::WouldBlock.into())
    });
    assert_eq!(offered, !pending.is_empty());
    if offered {
        assert!(matches!(step, Ok(WriteStep::Blocked)));
    } else if closing {
        assert!(matches!(step, Ok(WriteStep::Shutdown)));
    } else {
        assert!(matches!(step, Ok(WriteStep::Drained)));
    }
}

#[kani::proof]
#[kani::unwind(12)]
fn assembly_preserves_the_next_reply_chunk() {
    let mut head = [0; HEADER_CAP];
    let mut blob = [0; MAX_PLAINTEXT + 1];
    let head_len: usize = kani::any();
    let body_start: usize = kani::any();
    let body_end: usize = kani::any();
    kani::assume(head_len <= head.len() && body_start <= body_end && body_end <= blob.len());
    let total = head_len + (body_end - body_start);
    let initial: usize = kani::any();
    kani::assume(initial < total);
    let expected_len = MAX_PLAINTEXT.min(total - initial);
    let index: usize = kani::any();
    kani::assume(index < expected_len);
    let marker: u8 = kani::any();
    let offset = initial + index;
    if offset < head_len {
        head[offset] = marker;
    } else {
        blob[body_start + (offset - head_len)] = marker;
    }

    let reply = Reply {
        consumed: 1,
        header_len: head_len,
        body: body_start..body_end,
        close: false,
    };
    let Ok((header_tail, body_tail)) = reply.remaining(&head, &blob, initial) else {
        panic!("the reply and cursor are in bounds");
    };
    let mut wire = [0; RECORD_OUTPUT_CAP];
    let mut scratch = [0; MAX_PLAINTEXT];
    let mut queue = TlsOutput::default();
    let mut sent = initial;
    let result = queue.stage_application(
        &mut wire,
        &mut scratch,
        header_tail,
        body_tail,
        &mut sent,
        |plain, _| {
            assert_eq!(plain.len(), expected_len);
            assert_eq!(plain[index], marker);
            Ok(plain.len() + 22)
        },
    );
    assert!(result.is_ok());
    assert_eq!(sent, initial + expected_len);
    assert_eq!(queue.pending_len(), expected_len + 22);
}
