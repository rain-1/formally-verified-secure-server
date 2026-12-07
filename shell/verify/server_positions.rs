use super::*;
use crate::connection::CloseObservation;
use crate::connection_events::DispatchOutcome;
use crate::socket_io::{ReceiveSpans, ReceiveStep, Retirement};
use crate::tls_input::NativeInputKind;

#[kani::proof]
fn reported_position_uses_checked_u128_successor() {
    let current: Option<u128> = kani::any();
    let expected = match current {
        Some(value) if value < u128::MAX => Some(value + 1),
        _ => None,
    };
    assert_eq!(next_position(current), expected);
}

#[kani::proof]
fn receive_keeps_the_position_socket_mask_and_abi_result() {
    check_native_call::<0>();
}

#[kani::proof]
fn http_keeps_the_position_socket_mask_and_abi_result() {
    check_native_call::<1>();
}

#[kani::proof]
fn seal_keeps_the_position_socket_mask_and_abi_result() {
    check_native_call::<2>();
}

#[kani::proof]
fn close_keeps_the_position_socket_mask_and_abi_result() {
    check_native_call::<3>();
}

#[kani::proof]
fn transport_only_observations_have_no_native_call() {
    check_native_call::<4>();
}

fn check_native_call<const OPERATION: u8>() {
    let id = kani::any();
    let mask = kani::any();
    let position = kani::any();
    let word = kani::any::<Option<u32>>();
    let call_present = kani::any::<bool>();
    let receive_kind = if kani::any() {
        NativeInputKind::Records
    } else {
        NativeInputKind::HybridHello
    };
    let input = NativeInputReport {
        kind: receive_kind,
        wire_len: kani::any(),
        app_capacity: kani::any(),
        words: kani::any(),
    };
    let http = NativeHttpReport {
        request_len: kani::any(),
        entry_count: kani::any(),
        blob_len: kani::any(),
        words: kani::any(),
    };
    let receive = Ok(ReceiveStep::NeedMore);
    let parsed = Ok(None);
    let sealed = Ok(());
    let retired = Ok(Retirement::Close);
    let closed = Ok(0);
    let shutdown = Ok(Interest::Read);
    let (operation, expected) = match OPERATION {
        0 => (
            DriveObservation::ReceiveTls {
                phase_before: 0,
                phase_after: 0,
                suite_before: None,
                suite_after: None,
                gate_open_before: true,
                gate_open_after: true,
                native: call_present.then_some(input),
                fallback_close_word: word,
                result: &receive,
                spans: ReceiveSpans {
                    pending_wire: &[],
                    pending_request: &[],
                    application: &[],
                    output: &[],
                    closing: false,
                },
            },
            call_present.then_some(NativeCall::Receive {
                input,
                fallback_close_word: word,
            }),
        ),
        1 => (
            DriveObservation::ParseRequest {
                request: Some(&[]),
                native: call_present.then_some(http),
                result: &parsed,
                selected: None,
            },
            call_present.then_some(NativeCall::Http(http)),
        ),
        2 => (
            DriveObservation::SealReply {
                plaintext: Some(&[]),
                native_word: word,
                result: &sealed,
                sent_before: 0,
                sent_after: 0,
                output: &[],
            },
            word.map(NativeCall::Seal),
        ),
        3 => (
            DriveObservation::RetireReply {
                consumed: 0,
                result: &retired,
                pending_request: &[],
                sent_after: 0,
                reply_active: false,
                close: call_present.then_some(CloseObservation {
                    native_word: word,
                    result: &closed,
                    output: &[],
                }),
            },
            if call_present {
                word.map(NativeCall::Close)
            } else {
                None
            },
        ),
        _ => (
            DriveObservation::HalfClose {
                result: &shutdown,
                lingering: true,
                last_activity: 0,
            },
            None,
        ),
    };
    let event = PositionedServerObservation::<()> {
        position,
        event: ServerObservation::Socket(SocketPollObservation::Wake {
            id,
            mask,
            observation: DispatchObservation::Drive(operation),
        }),
    };
    match (event.native_call(), expected) {
        (None, None) => (),
        (Some(receipt), Some(expected)) => {
            assert!(receipt.position == position && receipt.id == id && receipt.mask == mask);
            match (receipt.call, expected) {
                (
                    NativeCall::Receive {
                        input,
                        fallback_close_word,
                    },
                    NativeCall::Receive {
                        input: expected,
                        fallback_close_word: expected_close,
                    },
                ) => {
                    assert!(input.kind == expected.kind && input.wire_len == expected.wire_len);
                    assert!(
                        input.app_capacity == expected.app_capacity
                            && fallback_close_word == expected_close
                    );
                    let word_index: usize = kani::any();
                    kani::assume(word_index < input.words.len());
                    assert!(input.words[word_index] == expected.words[word_index]);
                }
                (NativeCall::Http(actual), NativeCall::Http(expected)) => {
                    assert!(
                        actual.request_len == expected.request_len
                            && actual.entry_count == expected.entry_count
                    );
                    assert!(actual.blob_len == expected.blob_len);
                    let word_index: usize = kani::any();
                    kani::assume(word_index < actual.words.len());
                    assert!(actual.words[word_index] == expected.words[word_index]);
                }
                (NativeCall::Seal(actual), NativeCall::Seal(expected))
                | (NativeCall::Close(actual), NativeCall::Close(expected)) => {
                    assert!(actual == expected)
                }
                _ => panic!("wrong ABI operation"),
            }
        }
        _ => panic!("wrong native call presence"),
    }

    let stop = PositionedServerObservation::<()> {
        position,
        event: ServerObservation::StopRequested,
    };
    assert!(stop.native_call().is_none());
    let complete = PositionedServerObservation::<()> {
        position,
        event: ServerObservation::Socket(SocketPollObservation::Wake {
            id,
            mask,
            observation: DispatchObservation::Complete {
                outcome: DispatchOutcome::Ignored,
                retained: None,
            },
        }),
    };
    assert!(complete.native_call().is_none());
}
