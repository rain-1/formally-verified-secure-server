#[path = "../src/connection_events.rs"]
mod connection_events;
#[allow(dead_code)]
#[path = "../src/socket_io.rs"]
mod socket_io;
#[allow(dead_code)]
#[path = "../src/tls_input.rs"]
mod tls_input;

use connection_events::*;
use socket_io::{
    parse_request_step, process_tls_input, read_lingering, ParseFailure, ReadObservation,
    ReceiveSpans, ReceiveStep, Reply, TlsOutput, Transfer, TransferObservation, WriteObservation,
    WriteStep, LINGER_READ_CAP,
};
use std::{cell::Cell, io::ErrorKind, ops::ControlFlow};
use tls_input::{Disposition, ReceiveGate, Record, RECORD_OUTPUT_CAP, REQUEST_CAP};

#[kani::proof]
#[kani::unwind(2)]
fn raw_epoll_flags_select_the_watch_action() {
    let mask: u32 = kani::any();
    let registered = if kani::any() {
        Interest::Read
    } else {
        Interest::Write
    };
    let flag = |index: u32| (mask >> index) & 1 != 0;
    let read = flag(0) || flag(13);
    let write = flag(2);
    let fatal = flag(3) || flag(4);
    let ready = socket_ready(mask);
    assert_eq!(ready.readable, read);
    assert_eq!(ready.writable, write);
    assert_eq!(ready.hung_up, fatal);
    assert_eq!(socket_events(Interest::Read), (1 << 0) | (1 << 13));
    assert_eq!(socket_events(Interest::Write), 1 << 2);

    let mut read_first = None;
    let outcome = dispatch_socket_event(
        &mut (),
        registered,
        ready,
        |_, readable| {
            assert!(read_first.is_none());
            read_first = Some(readable);
            Ok(registered)
        },
        |_, _| unreachable!("the drive kept its interest"),
    );
    let expected = match registered {
        Interest::Read if read && !fatal => Some(true),
        Interest::Write if write && !fatal => Some(false),
        _ => None,
    };
    assert_eq!(read_first, expected);
    if fatal {
        assert_eq!(outcome, DispatchOutcome::Hangup);
    } else if expected.is_some() {
        assert_eq!(outcome, DispatchOutcome::InterestUnchanged);
    } else {
        assert_eq!(outcome, DispatchOutcome::Ignored);
    }
}

#[kani::proof]
fn epoll_only_presents_the_returned_prefix() {
    let events = [0u64; POLL_BATCH_CAP];
    let count: usize = kani::any();
    match poll_event_prefix(&events, count) {
        None => assert!(count > POLL_BATCH_CAP),
        Some(visible) => {
            assert!(count <= POLL_BATCH_CAP);
            assert_eq!(visible.len(), count);
            assert!(std::ptr::eq(visible.as_ptr(), events.as_ptr()));
        }
    }
}

#[kani::proof]
#[kani::unwind(130)]
fn epoll_batch_visits_the_prefix_in_order() {
    let count: usize = kani::any();
    let failed_visit: usize = kani::any();
    let socket: u64 = kani::any();
    let mask: u32 = kani::any();
    kani::assume(count <= POLL_BATCH_CAP);
    kani::assume(socket != LISTENER);

    let event_at = |index| {
        let id = if index % 3 == 1 { LISTENER } else { socket };
        (id, mask.wrapping_add(index as u32))
    };
    let mut cursor = 0;
    let result = run_poll_batch((0..count).map(event_at), |observed| {
        assert!(cursor < count);
        let (id, expected_mask) = event_at(cursor);
        if id == LISTENER {
            assert_eq!(observed, PollTarget::Listener);
        } else {
            assert_eq!(
                observed,
                PollTarget::Connection {
                    id,
                    mask: expected_mask
                }
            );
        }
        let failed = cursor == failed_visit;
        cursor += 1;
        if failed {
            Err(ErrorKind::InvalidData.into())
        } else {
            Ok(())
        }
    });
    if failed_visit < count {
        assert_eq!(result.unwrap_err().kind(), ErrorKind::InvalidData);
        assert_eq!(cursor, failed_visit + 1);
    } else {
        assert!(result.is_ok());
        assert_eq!(cursor, count);
    }
}

fn any_progress() -> DriveProgress {
    let phase = match kani::any::<u8>() {
        0 => DrivePhase::Closing,
        1 => DrivePhase::Serving,
        _ => DrivePhase::NeedsParse,
    };
    DriveProgress {
        wire_pending: kani::any(),
        request_pending: kani::any(),
        phase,
        response_remaining: kani::any(),
        output_pending: kani::any(),
    }
}

fn progress_order(state: DriveProgress) -> (usize, usize, usize, usize, usize) {
    let mode = match state.phase {
        DrivePhase::Closing => 0,
        DrivePhase::Serving => 1,
        DrivePhase::NeedsParse => 2,
    };
    (
        state.wire_pending,
        state.request_pending,
        mode,
        state.response_remaining,
        state.output_pending,
    )
}

fn any_snapshot() -> DriveSnapshot {
    DriveSnapshot {
        progress: any_progress(),
        tls_enabled: kani::any(),
        reply_active: kani::any(),
    }
}

fn check_action(snapshot: &DriveSnapshot, action: DriveAction) {
    let writing = snapshot.tls_enabled && snapshot.progress.output_pending > 0;
    let closing = snapshot.tls_enabled && snapshot.progress.phase == DrivePhase::Closing;
    let serving = !writing && !closing;
    let parsing = snapshot.progress.phase == DrivePhase::NeedsParse;
    let idle = serving && !snapshot.reply_active && !parsing;
    assert_eq!(action == DriveAction::WriteTls, writing);
    assert_eq!(action == DriveAction::Linger, closing && !writing);
    assert_eq!(
        action == DriveAction::Respond,
        serving && snapshot.reply_active
    );
    assert_eq!(
        action == DriveAction::ParseRequest,
        serving && !snapshot.reply_active && parsing
    );
    assert_eq!(
        action == DriveAction::ReceiveTls,
        idle && snapshot.tls_enabled
    );
    assert_eq!(
        action == DriveAction::WaitRead,
        idle && !snapshot.tls_enabled
    );
}

#[kani::proof]
fn iteration_dispatches_only_the_guarded_snapshot() {
    let older = any_progress();
    let first: bool = kani::any();
    let initial = (!first).then_some(older);
    let mut saved = initial;
    let snapshot = any_snapshot();
    let current = snapshot.progress;
    let permitted = first || progress_order(current) < progress_order(older);
    let outcome: u8 = kani::any();
    let mut called = false;
    let result = drive_iteration(&mut saved, snapshot, |action| {
        called = true;
        check_action(&snapshot, action);
        match outcome {
            0 => Ok(ControlFlow::Continue(())),
            1 => Ok(ControlFlow::Break(Interest::Read)),
            2 => Ok(ControlFlow::Break(Interest::Write)),
            _ => Err(ErrorKind::BrokenPipe.into()),
        }
    });
    assert_eq!(called, permitted);
    assert!(saved == if permitted { Some(current) } else { initial });
    if !permitted {
        assert!(matches!(result, Err(error) if error.kind() == ErrorKind::InvalidData));
    } else {
        match outcome {
            0 => assert!(matches!(result, Ok(ControlFlow::Continue(())))),
            1 => assert!(matches!(result, Ok(ControlFlow::Break(Interest::Read)))),
            2 => assert!(matches!(result, Ok(ControlFlow::Break(Interest::Write)))),
            _ => {
                assert!(matches!(result, Err(error) if error.kind() == ErrorKind::BrokenPipe));
            }
        }
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn drive_loop_stops_at_the_first_yield_or_failure() {
    let snapshots = [any_snapshot(), any_snapshot(), any_snapshot()];
    let outcomes: [u8; 3] = kani::any();
    let capture_fails: [bool; 3] = kani::any();
    kani::assume(outcomes[2] != 0);
    let captures = Cell::new(0);
    let mut operations = 0usize;
    let result = run_drive(
        &mut operations,
        |index| {
            captures.set(captures.get() + 1);
            if capture_fails[*index] {
                return Err(ErrorKind::UnexpectedEof.into());
            }
            Ok(snapshots[*index])
        },
        |index, guarded, action| {
            let outcome = outcomes[*index];
            assert_eq!(guarded, snapshots[*index]);
            check_action(&guarded, action);
            *index += 1;
            match outcome {
                0 => Ok(ControlFlow::Continue(())),
                1 => Ok(ControlFlow::Break(Interest::Read)),
                2 => Ok(ControlFlow::Break(Interest::Write)),
                _ => Err(ErrorKind::BrokenPipe.into()),
            }
        },
    );

    let mut performed = 0;
    for index in 0..3 {
        if capture_fails[index] {
            assert!(matches!(result, Err(error) if error.kind() == ErrorKind::UnexpectedEof));
        } else if index != 0
            && progress_order(snapshots[index].progress)
                >= progress_order(snapshots[index - 1].progress)
        {
            assert!(matches!(result, Err(error) if error.kind() == ErrorKind::InvalidData));
        } else {
            performed += 1;
            match outcomes[index] {
                0 => continue,
                1 => assert!(matches!(result, Ok(Interest::Read))),
                2 => assert!(matches!(result, Ok(Interest::Write))),
                _ => {
                    assert!(matches!(result, Err(error) if error.kind() == ErrorKind::BrokenPipe));
                }
            }
        }
        assert_eq!(captures.get(), index + 1);
        assert_eq!(operations, performed);
        return;
    }
    unreachable!("the last operation yields or fails");
}

#[kani::proof]
fn each_continuing_iteration_must_decrease_its_measure() {
    let previous = any_progress();
    let current = any_progress();
    let first: bool = kani::any();
    let original = (!first).then_some(previous);
    let mut saved = original;
    let result = check_drive_progress(&mut saved, current);
    let allowed = first || progress_order(current) < progress_order(previous);
    assert_eq!(result.is_ok(), allowed);
    assert!(saved == if allowed { Some(current) } else { original });
}

#[kani::proof]
fn the_measure_uses_pending_bytes_and_the_reply_cursor() {
    let wire: usize = kani::any();
    let request: usize = kani::any();
    let queued: usize = kani::any();
    let written: usize = kani::any();
    let close: bool = kani::any();
    kani::assume(written <= queued && queued <= RECORD_OUTPUT_CAP);
    let mut output = TlsOutput::default();
    assert!(output.queue(queued, close).is_ok());
    if written != 0 {
        let bytes = [0; RECORD_OUTPUT_CAP];
        assert!(matches!(
            output.write_once(&bytes, |_| Ok(written)),
            Ok(WriteStep::Progress(_))
        ));
    }
    let tls: bool = kani::any();
    let parse_pending: bool = kani::any();
    let has_reply: bool = kani::any();
    let header: usize = kani::any();
    let body: usize = kani::any();
    let sent: usize = kani::any();
    let reply = Reply {
        consumed: 1,
        header_len: header,
        body: 0..body,
        close: false,
    };
    let state = DriveProgress::capture(
        request,
        parse_pending,
        has_reply.then_some(&reply),
        sent,
        tls.then_some((wire, &output)),
    );
    let total = header as u128 + body as u128;
    let fits = !has_reply || (total <= usize::MAX as u128 && sent as u128 <= total);
    assert_eq!(state.is_ok(), fits);
    if let Ok(state) = state {
        let mode = if tls && close {
            0
        } else if parse_pending && !has_reply {
            2
        } else {
            1
        };
        let remaining = if has_reply {
            (total - sent as u128) as usize
        } else {
            0
        };
        assert_eq!(
            progress_order(state),
            (
                if tls { wire } else { 0 },
                request,
                mode,
                remaining,
                if tls { queued - written } else { 0 },
            )
        );
        let action = state.next_action(tls, has_reply);
        let ciphertext_pending = tls && written < queued;
        let shutdown = tls && close && written == queued;
        let application_ready = !ciphertext_pending && !shutdown;
        assert_eq!(action == DriveAction::WriteTls, ciphertext_pending);
        assert_eq!(action == DriveAction::Linger, shutdown);
        assert_eq!(
            action == DriveAction::Respond,
            application_ready && has_reply
        );
        assert_eq!(
            action == DriveAction::ParseRequest,
            application_ready && !has_reply && parse_pending
        );
        assert_eq!(
            action == DriveAction::ReceiveTls,
            application_ready && !has_reply && !parse_pending && tls
        );
        assert_eq!(
            action == DriveAction::WaitRead,
            application_ready && !has_reply && !parse_pending && !tls
        );
    }
}

#[kani::proof]
fn returning_from_http_parse_passes_the_next_iteration_guard() {
    let bytes = [0; REQUEST_CAP];
    let wire: usize = kani::any();
    let request: usize = kani::any();
    let header_len: usize = kani::any();
    let body_len: usize = kani::any();
    kani::assume(header_len <= 4096 && body_len <= 0x7fff_ffff);
    let tls: bool = kani::any();
    let output = TlsOutput::default();
    let tls_state = tls.then_some((wire, &output));
    let Ok(before) = DriveProgress::capture(request, true, None, 0, tls_state) else {
        panic!("the waiting parse has no reply cursor");
    };
    assert_eq!(before.next_action(tls, false), DriveAction::ParseRequest);
    let has_reply: bool = kani::any();
    let parse_failed: bool = kani::any();
    let consumed: usize = kani::any();
    kani::assume(!has_reply || (consumed != 0 && consumed <= request));
    let close: bool = kani::any();
    let mut parse_pending = true;
    let mut called = false;
    let result = parse_request_step(&bytes, request, &mut parse_pending, |input| {
        called = true;
        assert!(std::ptr::eq(input.as_ptr(), bytes.as_ptr()));
        assert_eq!(input.len(), request);
        if parse_failed {
            Err(ErrorKind::Other.into())
        } else {
            Ok(has_reply.then_some(Reply {
                consumed,
                header_len,
                body: 0..body_len,
                close,
            }))
        }
    });
    assert!(!parse_pending);
    assert_eq!(called, request <= REQUEST_CAP);
    if request > REQUEST_CAP {
        assert!(matches!(result, Err(ParseFailure::InvalidSpan)));
        assert_eq!(
            std::io::Error::from(result.unwrap_err()).kind(),
            ErrorKind::InvalidData
        );
        return;
    }
    if parse_failed {
        assert!(
            matches!(&result, Err(ParseFailure::Parser(error)) if error.kind() == ErrorKind::Other)
        );
        assert_eq!(
            std::io::Error::from(result.unwrap_err()).kind(),
            ErrorKind::Other
        );
        return;
    }
    if request == REQUEST_CAP && !has_reply {
        assert!(matches!(result, Err(ParseFailure::IncompleteAtCapacity)));
        assert_eq!(
            std::io::Error::from(result.unwrap_err()).kind(),
            ErrorKind::InvalidData
        );
        return;
    }
    let Ok(reply) = result else {
        panic!("a successful parser reported a reply or incomplete input");
    };
    assert_eq!(reply.is_some(), has_reply);
    if let Some(reply) = &reply {
        assert_eq!(reply.consumed, consumed);
        assert_eq!(reply.header_len, header_len);
        assert_eq!(reply.body, 0..body_len);
        assert_eq!(reply.close, close);
    }
    let Ok(after) = DriveProgress::capture(request, parse_pending, reply.as_ref(), 0, tls_state)
    else {
        panic!("the core returned a bounded reply");
    };
    let mut saved = Some(before);
    assert!(check_drive_progress(&mut saved, after).is_ok());
    let expected = if has_reply {
        DriveAction::Respond
    } else if tls {
        DriveAction::ReceiveTls
    } else {
        DriveAction::WaitRead
    };
    assert_eq!(after.next_action(tls, has_reply), expected);
}

#[kani::proof]
fn tls_write_preserves_ingress_and_selects_the_continuation() {
    let bytes = [0; RECORD_OUTPUT_CAP];
    let staged: usize = kani::any();
    let already_written: usize = kani::any();
    kani::assume(already_written <= staged && staged <= RECORD_OUTPUT_CAP);
    let closing: bool = kani::any();
    let mut output = TlsOutput::default();
    assert!(output.queue(staged, closing).is_ok());
    if already_written != 0 {
        assert!(matches!(
            output.write_once(&bytes, |_| Ok(already_written)),
            Ok(WriteStep::Progress(count)) if count.get() == already_written
        ));
    }

    let wire_pending: usize = kani::any();
    let request_pending: usize = kani::any();
    let has_reply: bool = kani::any();
    let parse_pending: bool = kani::any();
    let reply = Reply {
        consumed: 1,
        header_len: 1,
        body: 0..2,
        close: false,
    };
    let active = has_reply.then_some(&reply);
    let Ok(before) = DriveProgress::capture(
        request_pending,
        parse_pending,
        active,
        0,
        Some((wire_pending, &output)),
    ) else {
        panic!("the reply cursor is in bounds");
    };
    let pending = staged - already_written;
    assert_eq!(
        before.next_action(true, has_reply) == DriveAction::WriteTls,
        pending != 0
    );

    let kind: u8 = kani::any();
    let reported: usize = kani::any();
    let previous_activity: u64 = kani::any();
    let new_activity: u64 = kani::any();
    let mut activity = previous_activity;
    let mut called = false;
    let mut timed = false;
    let offered = output.pending_bytes(&bytes);
    let result = drive_tls_write(
        &mut output,
        &bytes,
        &mut activity,
        || {
            timed = true;
            new_activity
        },
        |span| {
            called = true;
            assert!(std::ptr::eq(span, &bytes[already_written..staged]));
            match kind {
                0 => Err(ErrorKind::WouldBlock.into()),
                1 => Err(ErrorKind::Interrupted.into()),
                2 => Err(ErrorKind::BrokenPipe.into()),
                _ => Ok(reported),
            }
        },
    );
    let observation = WriteObservation::from_result(
        offered,
        output.pending_bytes(&bytes),
        result.as_ref().copied(),
    );
    assert!(std::ptr::eq(
        observation.offered,
        &bytes[already_written..staged]
    ));
    match (result.as_ref(), observation.transfer) {
        (Ok(Transfer::Transferred(_)), TransferObservation::Transferred(sent)) => {
            assert!(std::ptr::eq(
                sent,
                &bytes[already_written..already_written + reported]
            ));
            assert!(std::ptr::eq(observation.remaining, &offered[reported..]));
        }
        (Ok(Transfer::Retry), TransferObservation::Retry) => {
            assert!(std::ptr::eq(observation.remaining, offered));
        }
        (Err(error), TransferObservation::Failed(observed)) => {
            assert!(std::ptr::eq(error, observed));
            assert!(std::ptr::eq(observation.remaining, offered));
        }
        _ => panic!("the write observation must preserve the result"),
    }

    assert_eq!(called, pending != 0);
    let advances = pending != 0 && kind > 2 && 0 < reported && reported <= pending;
    assert_eq!(
        activity,
        if advances {
            new_activity
        } else {
            previous_activity
        }
    );
    assert_eq!(timed, advances);
    assert_eq!(
        output.pending_len(),
        pending - if advances { reported } else { 0 }
    );
    assert_eq!(output.is_closing(), closing);
    let Ok(after) = DriveProgress::capture(
        request_pending,
        parse_pending,
        active,
        0,
        Some((wire_pending, &output)),
    ) else {
        panic!("a write leaves the reply cursor intact");
    };
    assert_eq!(after.wire_pending, before.wire_pending);
    assert_eq!(after.request_pending, before.request_pending);
    assert!(after.phase == before.phase);
    assert_eq!(after.response_remaining, before.response_remaining);
    assert_eq!(
        check_drive_progress(&mut Some(before), after).is_ok(),
        advances
    );
    if pending == 0 {
        assert!(matches!(result, Err(error) if error.kind() == ErrorKind::InvalidData));
    } else {
        match kind {
            0 | 1 => {
                assert!(matches!(result, Ok(Transfer::Retry)));
                assert!(after == before);
            }
            2 => assert!(matches!(result, Err(error) if error.kind() == ErrorKind::BrokenPipe)),
            _ if reported == 0 => {
                assert!(matches!(result, Err(error) if error.kind() == ErrorKind::WriteZero));
            }
            _ if advances => {
                assert!(
                    matches!(result, Ok(Transfer::Transferred(count)) if count.get() == reported)
                );
                let expected = if reported < pending {
                    DriveAction::WriteTls
                } else if closing {
                    DriveAction::Linger
                } else if has_reply {
                    DriveAction::Respond
                } else if parse_pending {
                    DriveAction::ParseRequest
                } else {
                    DriveAction::ReceiveTls
                };
                assert_eq!(after.next_action(true, has_reply), expected);
                if expected == DriveAction::WriteTls {
                    let retry = drive_tls_write(
                        &mut output,
                        &bytes,
                        &mut activity,
                        || unreachable!("a retry does not update activity"),
                        |span| {
                            assert!(std::ptr::eq(
                                span,
                                &bytes[already_written + reported..staged]
                            ));
                            Err(ErrorKind::WouldBlock.into())
                        },
                    );
                    assert!(matches!(retry, Ok(Transfer::Retry)));
                    assert_eq!(output.pending_len(), pending - reported);
                }
            }
            _ => assert!(matches!(result, Err(error) if error.kind() == ErrorKind::InvalidData)),
        }
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn tls_receive_applies_the_core_result_before_the_next_iteration() {
    const WIRE_CAP: usize = 32;
    const APP_CAP: usize = 16;
    let original: [u8; WIRE_CAP] = kani::any();
    let mut wire = original;
    let request_before: [u8; APP_CAP] = kani::any();
    let delivered_bytes: [u8; APP_CAP] = kani::any();
    let mut request = request_before;
    let request_base = request.as_ptr();
    let mut transmit = [0; RECORD_OUTPUT_CAP];
    let mut wire_len: usize = kani::any();
    let mut request_len: usize = kani::any();
    kani::assume(wire_len <= WIRE_CAP && request_len <= APP_CAP);
    let initial_wire = wire_len;
    let initial_request = request_len;
    let mut output = TlsOutput::default();
    let queued: usize = kani::any();
    kani::assume(queued <= RECORD_OUTPUT_CAP);
    let closing: bool = kani::any();
    assert!(output.queue(queued, closing).is_ok());
    let before = DriveProgress::capture(request_len, false, None, 0, Some((wire_len, &output)));
    assert!(before.is_ok());
    let available = queued == 0 && !closing;
    let words: [u32; 4] = kani::any();
    let input_error: bool = kani::any();
    let close_error: bool = kani::any();
    let close_len: usize = kani::any();
    let transmit_base = transmit.as_ptr();
    let mut gate = ReceiveGate::default();
    let mut input_called = false;
    let mut close_called = false;
    let result = process_tls_input(
        (&mut wire, &mut wire_len),
        (&mut request, &mut request_len),
        (&mut transmit, &mut output),
        &mut gate,
        |gate, pending, out, free| {
            input_called = true;
            assert_eq!(pending.len(), initial_wire);
            assert_eq!(free.len(), APP_CAP - initial_request);
            assert!(std::ptr::eq(
                free.as_ptr(),
                request_base.wrapping_add(initial_request)
            ));
            assert!(std::ptr::eq(out.as_ptr(), transmit_base));
            gate.input(pending.len(), free.len(), || {
                if input_error {
                    Err(ErrorKind::ConnectionAborted.into())
                } else {
                    // The native input contract writes only its reported
                    // application prefix within the offered destination.
                    if let Some(record) = Record::decode(words, pending.len(), free.len()) {
                        free[..record.app].copy_from_slice(&delivered_bytes[..record.app]);
                    }
                    Ok(words)
                }
            })
        },
        |_, out| {
            close_called = true;
            assert!(std::ptr::eq(out.as_ptr(), transmit_base));
            if close_error {
                Err(ErrorKind::Other.into())
            } else {
                Ok(close_len)
            }
        },
    );
    assert_eq!(input_called, available && initial_wire != 0);
    let decoded = Record::decode(words, initial_wire, APP_CAP - initial_request);
    let mut consumed = 0;
    let mut appended = 0;
    let mut output_len = queued;
    let mut terminal = closing;
    let mut expected_close = false;
    match decoded {
        _ if !available => assert!(matches!(result, Err(failure) if failure.committed.is_none()
            && failure.error.kind() == ErrorKind::InvalidData)),
        _ if initial_wire == 0 => assert!(matches!(result, Ok(ReceiveStep::EmptyInput))),
        _ if input_error => assert!(matches!(result, Err(failure) if failure.committed.is_none()
            && failure.error.kind() == ErrorKind::ConnectionAborted)),
        None => assert!(matches!(result, Err(failure) if failure.committed.is_none()
            && failure.error.kind() == ErrorKind::InvalidData)),
        Some(record) if record.consumed == 0 => {
            assert!(matches!(result, Ok(ReceiveStep::NeedMore)));
        }
        Some(record) => {
            consumed = record.consumed;
            appended = record.app;
            expected_close = record.disposition == Disposition::Shutdown && record.output == 0;
            if expected_close && (close_error || close_len > RECORD_OUTPUT_CAP) {
                let kind = if close_error {
                    ErrorKind::Other
                } else {
                    ErrorKind::InvalidData
                };
                assert!(
                    matches!(result, Err(failure) if failure.committed == Some(record)
                    && failure.error.kind() == kind)
                );
            } else {
                output_len = if expected_close {
                    close_len
                } else {
                    record.output
                };
                terminal = record.disposition != Disposition::Continue;
                assert_eq!(
                    result.ok(),
                    Some(ReceiveStep::Progress {
                        record,
                        queued: output_len,
                    })
                );
                let Ok(after) = DriveProgress::capture(
                    request_len,
                    appended != 0,
                    None,
                    0,
                    Some((wire_len, &output)),
                ) else {
                    panic!("a receive step has no reply cursor");
                };
                let Ok(before) = before else {
                    unreachable!();
                };
                assert!(check_drive_progress(&mut Some(before), after).is_ok());
                let next = if output_len != 0 {
                    DriveAction::WriteTls
                } else if terminal {
                    DriveAction::Linger
                } else if appended != 0 {
                    DriveAction::ParseRequest
                } else {
                    DriveAction::ReceiveTls
                };
                assert_eq!(after.next_action(true, false), next);
            }
        }
    }
    assert_eq!(close_called, expected_close);
    assert_eq!(wire_len, initial_wire - consumed);
    assert_eq!(request_len, initial_request + appended);
    assert_eq!(output.pending_len(), output_len);
    assert_eq!(output.is_closing(), terminal);
    let spans = ReceiveSpans::capture(
        (&wire, wire_len),
        (&request, initial_request, request_len),
        (&transmit, &output),
    );
    assert!(std::ptr::eq(spans.pending_wire, &wire[..wire_len]));
    assert!(std::ptr::eq(spans.pending_request, &request[..request_len]));
    assert!(std::ptr::eq(
        spans.application,
        &request[initial_request..request_len]
    ));
    assert!(std::ptr::eq(spans.output, &transmit[..output_len]));
    assert_eq!(spans.closing, terminal);
    let index: usize = kani::any();
    if index < wire_len {
        assert_eq!(wire[index], original[consumed + index]);
    }
    let index: usize = kani::any();
    if index < APP_CAP {
        let expected = if initial_request <= index && index < request_len {
            delivered_bytes[index - initial_request]
        } else {
            request_before[index]
        };
        assert_eq!(request[index], expected);
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn compatibility_ccs_leaves_the_next_input_ready_for_the_same_wake() {
    // Tls.Conn.input reports these words after accepting a complete compatibility CCS.
    const CCS_LEN: usize = 6;
    // Room for CCS, a 58-byte Finished and a trailing application prefix.
    const WIRE_SAMPLE_CAP: usize = 96;
    let original: [u8; WIRE_SAMPLE_CAP] = kani::any();
    let mut pending = original;
    let mut request = [0; REQUEST_CAP];
    let mut tx = [0; RECORD_OUTPUT_CAP];
    let mut wire_len: usize = kani::any();
    let mut request_len: usize = kani::any();
    kani::assume(CCS_LEN < wire_len && wire_len <= pending.len());
    kani::assume(request_len <= request.len());
    let old_wire_len = wire_len;
    let old_request_len = request_len;
    let mut output = TlsOutput::default();
    let mut gate = ReceiveGate::default();
    let mut previous = None;
    let Ok(before) = DriveProgress::capture(request_len, false, None, 0, Some((wire_len, &output)))
    else {
        panic!("could not capture the initial receive state");
    };
    assert!(check_drive_progress(&mut previous, before).is_ok());

    let Ok(ReceiveStep::Progress { record, queued: 0 }) = process_tls_input(
        (&mut pending, &mut wire_len),
        (&mut request, &mut request_len),
        (&mut tx, &mut output),
        &mut gate,
        |gate, wire, _, free| gate.input(wire.len(), free.len(), || Ok([CCS_LEN as u32, 0, 0, 0])),
        |_, _| unreachable!(),
    ) else {
        panic!("the complete compatibility record was lost");
    };
    let parse_pending = record.app != 0;
    assert!(!parse_pending);
    assert_eq!(record.consumed, CCS_LEN);

    let Ok(after) = DriveProgress::capture(
        request_len,
        parse_pending,
        None,
        0,
        Some((wire_len, &output)),
    ) else {
        panic!("could not capture the next receive state");
    };
    assert!(check_drive_progress(&mut previous, after).is_ok());
    assert!(matches!(
        output.write_once(&tx, |_| unreachable!()),
        Ok(WriteStep::Drained)
    ));
    assert_eq!(wire_len, old_wire_len - CCS_LEN);
    assert_eq!(request_len, old_request_len);

    let mut called = false;
    let index: usize = kani::any();
    let second = process_tls_input(
        (&mut pending, &mut wire_len),
        (&mut request, &mut request_len),
        (&mut tx, &mut output),
        &mut gate,
        |gate, wire, _, free| {
            gate.input(wire.len(), free.len(), || {
                called = true;
                assert_eq!(wire.len(), old_wire_len - CCS_LEN);
                assert_eq!(free.len(), REQUEST_CAP - old_request_len);
                if index < wire.len() {
                    assert_eq!(wire[index], original[CCS_LEN + index]);
                }
                Ok([0; 4])
            })
        },
        |_, _| unreachable!(),
    );
    assert!(called);
    assert!(matches!(second, Ok(ReceiveStep::NeedMore)));
}

#[kani::proof]
fn readiness_updates_only_a_live_socket() {
    let registered = if kani::any() {
        Interest::Read
    } else {
        Interest::Write
    };
    let requested = if kani::any() {
        Interest::Read
    } else {
        Interest::Write
    };
    let hung_up: bool = kani::any();
    let readable: bool = kani::any();
    let writable: bool = kani::any();
    let drive_failed: bool = kani::any();
    let register_failed: bool = kani::any();
    let mut connection = (registered, false);
    let mut registered_again = false;

    let outcome = dispatch_registered_socket(
        &mut connection,
        |connection| &mut connection.0,
        SocketReady {
            hung_up,
            readable,
            writable,
        },
        |connection, event_readable| {
            assert_eq!(connection.0, registered);
            assert_eq!(event_readable, registered == Interest::Read);
            connection.1 = true;
            if drive_failed {
                Err(ErrorKind::ConnectionReset.into())
            } else {
                Ok(requested)
            }
        },
        |connection, new| {
            assert_eq!(connection.0, registered);
            assert!(connection.1);
            assert_eq!(new, requested);
            registered_again = true;
            if register_failed {
                Err(ErrorKind::InvalidInput.into())
            } else {
                Ok(())
            }
        },
    );
    let matches = match registered {
        Interest::Read => readable,
        Interest::Write => writable,
    };
    let should_drive = !hung_up && matches;
    let needs_registration = should_drive && !drive_failed && requested != registered;
    assert_eq!(connection.1, should_drive);
    assert_eq!(registered_again, needs_registration);
    let expected = if hung_up {
        DispatchOutcome::Hangup
    } else if !matches {
        DispatchOutcome::Ignored
    } else if drive_failed {
        DispatchOutcome::DriveFailed
    } else if !needs_registration {
        DispatchOutcome::InterestUnchanged
    } else if register_failed {
        DispatchOutcome::RegistrationFailed(requested)
    } else {
        DispatchOutcome::InterestChanged(requested)
    };
    assert_eq!(outcome, expected);
    let interest = outcome.retained_interest(registered);
    assert_eq!(connection.0, interest.unwrap_or(registered));
    if !hung_up && !matches {
        assert_eq!(interest, Some(registered));
    } else {
        let survives = should_drive && !drive_failed && (!needs_registration || !register_failed);
        assert_eq!(interest, survives.then_some(requested));
    }
}

#[kani::proof]
fn sweep_and_expiry_use_exact_time_thresholds() {
    let now: ClockTime = kani::any();
    let previous: ClockTime = kani::any();
    let last_activity: ClockTime = kani::any();
    let lingering: bool = kani::any();
    let timeout = if lingering {
        2_000_000_000
    } else {
        15_000_000_000
    };
    assert_eq!(sweep_due(now, previous), now >= previous && now - previous >= 1_000_000_000);
    assert_eq!(
        live_after_idle(lingering, now, last_activity),
        now <= last_activity || now - last_activity <= timeout
    );
}

#[kani::proof]
fn half_closed_read_only_drains_or_reports_an_error() {
    let readable: bool = kani::any();
    let kind: u8 = kani::any();
    let count: usize = kani::any();
    let mut discarded = [0; LINGER_READ_CAP];
    let marker: u8 = kani::any();
    let sample: usize = kani::any();
    kani::assume(sample < LINGER_READ_CAP);
    let base = discarded.as_ptr();
    let mut called = false;
    let status = read_lingering(readable, &mut discarded, |span| {
        called = true;
        assert_eq!(span.len(), LINGER_READ_CAP);
        assert!(std::ptr::eq(span.as_ptr(), base));
        if kind >= 3 && sample < count {
            span[sample] = marker;
        }
        match kind {
            0 => Err(ErrorKind::WouldBlock.into()),
            1 => Err(ErrorKind::Interrupted.into()),
            2 => Err(ErrorKind::ConnectionReset.into()),
            _ => Ok(count),
        }
    });
    assert_eq!(called, readable);
    let observed = ReadObservation::from_linger(&discarded, status.as_ref().copied());
    assert_eq!(observed.capacity, LINGER_READ_CAP);
    let pending = observed.pending.unwrap();
    if !readable {
        assert!(matches!(status, Ok(None)));
        assert!(matches!(observed.transfer, TransferObservation::Skipped));
        assert!(pending.is_empty());
    } else if kind <= 1 {
        assert!(matches!(status, Ok(Some(Transfer::Retry))));
        assert!(matches!(observed.transfer, TransferObservation::Retry));
        assert!(pending.is_empty());
    } else if kind >= 3 && count > 0 && count <= LINGER_READ_CAP {
        assert!(matches!(status, Ok(Some(Transfer::Transferred(n))) if n.get() == count));
        assert!(std::ptr::eq(pending, &discarded[..count]));
        assert!(
            matches!(observed.transfer, TransferObservation::Transferred(bytes)
            if std::ptr::eq(bytes, pending))
        );
        if sample < count {
            assert_eq!(discarded[sample], marker);
        }
    } else {
        let expected = if kind == 2 {
            ErrorKind::ConnectionReset
        } else if count == 0 {
            ErrorKind::UnexpectedEof
        } else {
            ErrorKind::InvalidData
        };
        assert!(matches!(&status, Err(err) if err.kind() == expected));
        assert!(
            matches!(observed.transfer, TransferObservation::Failed(observed)
            if matches!(&status, Err(error) if std::ptr::eq(error, observed)))
        );
        assert!(pending.is_empty());
    }
}

#[kani::proof]
fn half_close_must_succeed_before_linger_is_registered() {
    let shutdown_ok: bool = kani::any();
    let register_ok: bool = kani::any();
    let registered = if kani::any() {
        Interest::Read
    } else {
        Interest::Write
    };
    let previous_activity: u64 = kani::any();
    let shutdown_activity: u64 = kani::any();
    let mut state = (false, previous_activity);
    let mut called_shutdown = false;
    let mut called_now = false;
    let mut called_register = false;
    let result = dispatch_socket_event(
        &mut state,
        registered,
        SocketReady {
            readable: true,
            writable: true,
            hung_up: false,
        },
        |(lingering, last), _| {
            let result = start_linger(
                lingering,
                last,
                || {
                    called_now = true;
                    shutdown_activity
                },
                || {
                    called_shutdown = true;
                    if shutdown_ok {
                        Ok(())
                    } else {
                        Err(ErrorKind::NotConnected.into())
                    }
                },
            );
            if !shutdown_ok {
                assert!(matches!(&result, Err(err) if err.kind() == ErrorKind::NotConnected));
            }
            result
        },
        |state, interest| {
            assert_eq!(*state, (true, shutdown_activity));
            assert_eq!(interest, Interest::Read);
            called_register = true;
            if register_ok {
                Ok(())
            } else {
                Err(ErrorKind::InvalidInput.into())
            }
        },
    );
    assert!(called_shutdown);
    assert_eq!(called_now, shutdown_ok);
    assert_eq!(
        called_register,
        shutdown_ok && registered == Interest::Write
    );
    assert_eq!(
        state,
        (
            shutdown_ok,
            if shutdown_ok {
                shutdown_activity
            } else {
                previous_activity
            }
        )
    );
    let expected = if !shutdown_ok {
        DispatchOutcome::DriveFailed
    } else if registered == Interest::Read {
        DispatchOutcome::InterestUnchanged
    } else if register_ok {
        DispatchOutcome::InterestChanged(Interest::Read)
    } else {
        DispatchOutcome::RegistrationFailed(Interest::Read)
    };
    assert_eq!(result, expected);
    assert_eq!(
        result.retained_interest(registered),
        (shutdown_ok && (registered == Interest::Read || register_ok)).then_some(Interest::Read)
    );
}

#[kani::proof]
fn admission_registers_read_before_constructing_a_connection() {
    struct Socket<'a> {
        token: u64,
        drops: &'a Cell<u8>,
    }
    impl Drop for Socket<'_> {
        fn drop(&mut self) {
            self.drops.set(self.drops.get() + 1);
        }
    }

    let live: usize = kani::any();
    let before: u64 = kani::any();
    let registered_ok: bool = kani::any();
    let socket_token: u64 = kani::any();
    let socket_drops = Cell::new(0);
    let socket = Socket {
        token: socket_token,
        drops: &socket_drops,
    };
    let mut next = before;
    let registration_calls = Cell::new(0);
    let mut constructed = false;
    let result = admit_socket(
        socket,
        live,
        &mut next,
        |offered, id, interest| {
            assert_eq!(offered.token, socket_token);
            assert_eq!(socket_drops.get(), 0);
            assert_eq!(id, before);
            assert_eq!(interest, Interest::Read);
            registration_calls.set(registration_calls.get() + 1);
            if registered_ok {
                Ok(())
            } else {
                Err(ErrorKind::InvalidInput.into())
            }
        },
        |accepted| {
            assert_eq!(registration_calls.get(), 1);
            assert!(registered_ok);
            assert_eq!(accepted.token, socket_token);
            assert_eq!(socket_drops.get(), 0);
            constructed = true;
            accepted
        },
    );
    let reserves = live < 4096 && before < u64::MAX;
    let admitted = reserves && registered_ok;
    assert_eq!(registration_calls.get(), u8::from(reserves));
    assert_eq!(constructed, admitted);
    assert_eq!(socket_drops.get(), u8::from(!admitted));
    if live >= 4096 {
        assert!(matches!(&result, Admission::AtCapacity));
        assert_eq!(next, before);
    } else if before == u64::MAX {
        assert!(matches!(&result, Admission::IdsExhausted));
        assert_eq!(next, before);
    } else {
        assert_eq!(next, before + 1);
        if registered_ok {
            assert!(
                matches!(&result, Admission::Registered { id, connection } if *id == before && connection.token == socket_token)
            );
            assert!(live + 1 <= 4096);
        } else {
            assert!(
                matches!(&result, Admission::RegistrationFailed { id, error }
                if *id == before && error.kind() == ErrorKind::InvalidInput)
            );
        }
    }
    drop(result);
    assert_eq!(socket_drops.get(), 1);
}
