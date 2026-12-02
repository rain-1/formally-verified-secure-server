use super::snapshot_proof::NoIo;
use super::*;
use crate::core::{HttpCall, HTTP_CALL, HTTP_CALLED};
use std::ptr;

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(crate::core::Lib_Memzero0_memzero0, crate::core::model_wipe)]
#[kani::stub(crate::core::Http_Server_handle, crate::core::model_http_handle)]
fn parse_action_observes_and_installs_the_native_reply() {
    let request_len: usize = kani::any();
    kani::assume(request_len <= REQUEST_CAP + 1);
    // A symbolic probe checks any byte of the reported header. The fixture
    // provides a real, disjoint site table and blob to the native wrapper.
    let entries = [0; 8];
    let blob: [u8; 64] = kani::any();
    let site = Site {
        entries: &entries,
        blob: &blob,
    };
    let mut connection = Connection {
        socket: NoIo,
        last: 0,
        request: [0; REQUEST_CAP],
        request_len,
        header: [0; HEADER_CAP],
        reply: None,
        sent: 0,
        lingering: false,
        tls: None,
        interest: Interest::Read,
    };
    let call = HttpCall {
        request: (connection.request.as_ptr(), request_len),
        entries: (entries.as_ptr(), entries.len()),
        blob: (blob.as_ptr(), blob.len()),
        header: connection.header.as_ptr(),
        probe: kani::any(),
        marker: kani::any(),
        words: kani::any(),
    };
    kani::assume(call.probe < HEADER_CAP);
    unsafe { HTTP_CALL = Some(call) };

    let [status, used, head, start, length, close, ..] = call.words;
    let (used, head, start, length) = (
        used as usize,
        head as usize,
        start as usize,
        length as usize,
    );
    let end = start as u64 + length as u64;
    let valid = status == 1
        && used > 0
        && used <= request_len
        && head <= HEADER_CAP
        && end <= blob.len() as u64;
    let check_reply = |reply: &Reply| {
        assert_eq!(reply.consumed, used);
        assert_eq!(reply.header_len, head);
        assert_eq!(reply.body, start..end as usize);
        assert_eq!(reply.close, close != 0);
    };
    let mut parse_pending = true;
    let mut observed = false;
    let action = connection.parse_request(&site, &mut parse_pending, &mut |event| {
        let DriveObservation::ParseRequest {
            request,
            native,
            result,
            selected,
        } = event
        else {
            unreachable!("parse reports its own action");
        };
        assert!(!observed);
        observed = true;
        let invalid_span = request_len > REQUEST_CAP;
        assert_eq!(unsafe { HTTP_CALLED }, !invalid_span);
        if invalid_span {
            assert!(request.is_none());
            assert!(native.is_none());
            assert!(matches!(result, Err(ParseFailure::InvalidSpan)));
        } else {
            crate::core::assert_http_call_report(native.unwrap(), call);
            let request = request.unwrap();
            assert!(ptr::eq(request.as_ptr(), call.request.0));
            assert_eq!(request.len(), request_len);
            if status == 0 && request_len == REQUEST_CAP {
                assert!(matches!(result, Err(ParseFailure::IncompleteAtCapacity)));
            } else if status == 0 {
                assert!(matches!(result, Ok(None)));
            } else if valid {
                let Ok(Some(reply)) = result else {
                    unreachable!("the native report is in bounds");
                };
                check_reply(reply);
                let (header, body) = selected.unwrap();
                assert!(ptr::eq(header.as_ptr(), call.header));
                assert_eq!(header.len(), head);
                assert!(ptr::eq(body, &site.blob[start..end as usize]));
                if call.probe < head {
                    assert_eq!(header[call.probe], call.marker);
                }
                return;
            } else {
                assert!(matches!(result, Err(ParseFailure::Parser(error))
                    if error.kind() == io::ErrorKind::InvalidData));
            }
        }
        assert!(selected.is_none());
    });
    assert!(observed);
    assert!(!parse_pending);
    if request_len <= REQUEST_CAP && valid {
        assert!(action.is_ok());
        check_reply(connection.reply.as_ref().unwrap());
    } else {
        assert!(connection.reply.is_none());
        if status == 0 && request_len < REQUEST_CAP {
            assert!(action.is_ok());
        } else {
            assert!(action.is_err());
        }
    }
    kani::cover!(request_len < REQUEST_CAP && status == 0);
    kani::cover!(request_len == REQUEST_CAP && status == 0);
    kani::cover!(request_len > REQUEST_CAP);
    kani::cover!(request_len <= REQUEST_CAP && valid && head > 0 && length > 0);
    kani::cover!(request_len <= REQUEST_CAP && status == 1 && !valid);
}
