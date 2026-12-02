#![allow(dead_code)]

#[path = "../src/connection_events.rs"]
mod connection_events;
#[path = "../src/socket_io.rs"]
mod socket_io;
#[path = "../src/tls_input.rs"]
mod tls_input;

use connection_events::{
    dispatch_live_socket, socket_ready, DispatchOutcome, Interest, SocketDispatchReport,
};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
struct CollidingIds;

impl Hasher for CollidingIds {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, _: &[u8]) {}
}

#[kani::proof]
#[kani::unwind(5)]
fn dispatch_targets_only_the_current_connection_id() {
    let left = kani::any::<u64>();
    let right = kani::any::<u64>();
    let id = kani::any::<u64>();
    let mask = kani::any::<u32>();
    kani::assume(0 < left && 0 < right && left != right);
    let mut connections =
        HashMap::with_capacity_and_hasher(2, BuildHasherDefault::<CollidingIds>::default());
    let left_entry = (1u8, Interest::Read);
    let right_entry = (2u8, Interest::Write);
    connections.insert(left, left_entry);
    connections.insert(right, right_entry);

    let interest = if kani::any() {
        Interest::Read
    } else {
        Interest::Write
    };
    let outcome = match kani::any::<u8>() {
        0 => DispatchOutcome::Ignored,
        1 => DispatchOutcome::Hangup,
        2 => DispatchOutcome::DriveFailed,
        3 => DispatchOutcome::InterestChanged(interest),
        4 => DispatchOutcome::RegistrationFailed(interest),
        _ => DispatchOutcome::InterestUnchanged,
    };
    let present = id == left || id == right;
    let mut called = false;
    let observed = dispatch_live_socket(
        &mut connections,
        id,
        mask,
        |connection| connection.1,
        |connection, ready| {
            assert!(present && !called);
            assert_eq!(
                *connection,
                if id == left { left_entry } else { right_entry }
            );
            assert_eq!(ready, socket_ready(mask));
            called = true;
            connection.0 += 2;
            if let Some(watch) = outcome.retained_interest(connection.1) {
                connection.1 = watch;
            }
            outcome
        },
    );
    assert_eq!(called, present);
    let previous_interest = if id == left {
        left_entry.1
    } else {
        right_entry.1
    };
    let retained = if present {
        outcome.retained_interest(previous_interest)
    } else {
        None
    };
    let removed = present && outcome.removes_connection();
    assert_eq!(connections.len(), 2 - usize::from(removed));
    assert_eq!(
        observed,
        SocketDispatchReport {
            id,
            mask,
            live_before: 2,
            live_after: connections.len(),
            outcome: present.then_some(outcome),
            retained
        }
    );
    assert_eq!(
        connections.get(&left).copied(),
        if id == left {
            retained.map(|watch| (3, watch))
        } else {
            Some(left_entry)
        }
    );
    assert_eq!(
        connections.get(&right).copied(),
        if id == right {
            retained.map(|watch| (4, watch))
        } else {
            Some(right_entry)
        }
    );
    if removed {
        assert_eq!(
            dispatch_live_socket(
                &mut connections,
                id,
                mask,
                |_| unreachable!("a stale ID has no watch"),
                |_, _| unreachable!("a stale ID cannot drive a connection")
            )
            .outcome,
            None,
        );
    }
    kani::cover!(
        !present && id != 0,
        "an event can reference a missing client ID"
    );
    kani::cover!(removed, "removing a connection makes its ID stale");
}
