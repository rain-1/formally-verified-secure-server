use std::io;
use std::io::IoSlice;
use std::num::NonZeroUsize;
use std::ops::Range;

use crate::tls_input::{receive_pending, Disposition, Record, RECORD_OUTPUT_CAP, REQUEST_CAP};

pub const LINGER_READ_CAP: usize = 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transfer {
    Retry,
    Transferred(NonZeroUsize),
}

#[derive(Debug)]
#[allow(dead_code)] // The verification caller inspects the borrowed result.
pub enum TransferObservation<'a> {
    Skipped,
    Retry,
    Transferred(&'a [u8]),
    Failed(&'a io::Error),
}

impl<'a> TransferObservation<'a> {
    pub fn from_result(
        result: Result<Option<Transfer>, &'a io::Error>,
        bytes: impl FnOnce(usize) -> &'a [u8],
    ) -> Self {
        match result {
            Ok(None) => Self::Skipped,
            Ok(Some(Transfer::Retry)) => Self::Retry,
            Ok(Some(Transfer::Transferred(count))) => Self::Transferred(bytes(count.get())),
            Err(error) => Self::Failed(error),
        }
    }
}

#[derive(Debug)]
#[allow(dead_code)] // The verification caller inspects the checked read span.
pub struct ReadObservation<'a> {
    pub capacity: usize,
    pub pending: Option<&'a [u8]>,
    pub transfer: TransferObservation<'a>,
}

impl<'a> ReadObservation<'a> {
    pub fn from_linger(
        discarded: &'a [u8; LINGER_READ_CAP],
        result: Result<Option<Transfer>, &'a io::Error>,
    ) -> Self {
        let filled = match result {
            Ok(Some(Transfer::Transferred(count))) => count.get(),
            _ => 0,
        };
        Self::from_result(discarded, filled, result)
    }

    pub fn from_result(
        buffer: &'a [u8],
        filled: usize,
        result: Result<Option<Transfer>, &'a io::Error>,
    ) -> Self {
        Self {
            capacity: buffer.len(),
            pending: buffer.get(..filled),
            transfer: TransferObservation::from_result(result, |count| {
                &buffer[filled - count..filled]
            }),
        }
    }
}

#[derive(Debug)]
#[allow(dead_code)] // The verification caller inspects both spans of the queue.
pub struct WriteObservation<'a> {
    pub offered: &'a [u8],
    pub remaining: &'a [u8],
    pub transfer: TransferObservation<'a>,
}

impl<'a> WriteObservation<'a> {
    pub fn from_result(
        offered: &'a [u8],
        remaining: &'a [u8],
        result: Result<Transfer, &'a io::Error>,
    ) -> Self {
        Self {
            offered,
            remaining,
            transfer: TransferObservation::from_result(result.map(Some), |count| &offered[..count]),
        }
    }
}

fn nonblocking(result: io::Result<usize>, empty: io::ErrorKind) -> io::Result<Transfer> {
    match result {
        Ok(n) => NonZeroUsize::new(n)
            .map(Transfer::Transferred)
            .ok_or_else(|| empty.into()),
        Err(err)
            if matches!(
                err.kind(),
                io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
            ) =>
        {
            Ok(Transfer::Retry)
        }
        Err(err) => Err(err),
    }
}

pub fn read_once(
    buffer: &mut [u8],
    filled: &mut usize,
    read: impl FnOnce(&mut [u8]) -> io::Result<usize>,
) -> io::Result<Transfer> {
    if *filled >= buffer.len() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let free = &mut buffer[*filled..];
    let result = nonblocking(read(free), io::ErrorKind::UnexpectedEof)?;
    let Transfer::Transferred(count) = result else {
        return Ok(result);
    };
    if count.get() > free.len() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    *filled += count.get();
    Ok(result)
}

pub fn read_lingering(
    readable: bool,
    discarded: &mut [u8; LINGER_READ_CAP],
    read: impl FnOnce(&mut [u8]) -> io::Result<usize>,
) -> io::Result<Option<Transfer>> {
    if readable {
        let mut filled = 0;
        read_once(discarded, &mut filled, read).map(Some)
    } else {
        Ok(None)
    }
}

pub fn response_offsets(header_len: usize, body_len: usize, sent: usize) -> Option<(usize, usize)> {
    let header = sent.min(header_len);
    let body = sent - header;
    (body <= body_len).then_some((header, body))
}

pub fn write_response_once(
    head: &[u8],
    body: &[u8],
    sent: &mut usize,
    write: impl FnOnce(&[IoSlice<'_>]) -> io::Result<usize>,
) -> io::Result<bool> {
    let parts = [IoSlice::new(head), IoSlice::new(body)];
    let Transfer::Transferred(count) = nonblocking(write(&parts), io::ErrorKind::WriteZero)? else {
        return Ok(false);
    };
    let count = count.get();
    if count.saturating_sub(head.len()) > body.len() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    *sent = sent.checked_add(count).ok_or(io::ErrorKind::InvalidData)?;
    Ok(true)
}

#[derive(Debug)]
pub struct Reply {
    pub consumed: usize,
    pub header_len: usize,
    pub body: Range<usize>,
    pub close: bool,
}

impl Reply {
    pub fn remaining<'a>(
        &self,
        header: &'a [u8],
        blob: &'a [u8],
        sent: usize,
    ) -> io::Result<(&'a [u8], &'a [u8])> {
        let invalid = || io::Error::from(io::ErrorKind::InvalidData);
        let head = header.get(..self.header_len).ok_or_else(invalid)?;
        let body = blob.get(self.body.clone()).ok_or_else(invalid)?;
        let (head_offset, body_offset) =
            response_offsets(head.len(), body.len(), sent).ok_or_else(invalid)?;
        Ok((&head[head_offset..], &body[body_offset..]))
    }
}

#[derive(Debug)]
pub enum ParseFailure {
    InvalidSpan,
    IncompleteAtCapacity,
    Parser(io::Error),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NativeHttpReport {
    pub request_len: u32,
    pub entry_count: u32,
    pub blob_len: u32,
    pub words: [u32; 10],
}

impl From<ParseFailure> for io::Error {
    fn from(failure: ParseFailure) -> Self {
        match failure {
            ParseFailure::InvalidSpan | ParseFailure::IncompleteAtCapacity => {
                io::ErrorKind::InvalidData.into()
            }
            ParseFailure::Parser(error) => error,
        }
    }
}

pub fn parse_request_step(
    request: &[u8; REQUEST_CAP],
    request_len: usize,
    parse_pending: &mut bool,
    parse: impl FnOnce(&[u8]) -> io::Result<Option<Reply>>,
) -> Result<Option<Reply>, ParseFailure> {
    *parse_pending = false;
    let input = request
        .get(..request_len)
        .ok_or(ParseFailure::InvalidSpan)?;
    let reply = parse(input).map_err(ParseFailure::Parser)?;
    if reply.is_none() && request_len == REQUEST_CAP {
        return Err(ParseFailure::IncompleteAtCapacity);
    }
    Ok(reply)
}

#[derive(Debug, PartialEq, Eq)]
pub enum Retirement {
    Pending,
    KeepAlive,
    Close,
}

pub fn retire_reply(
    active: &mut Option<Reply>,
    sent: &mut usize,
    request: &mut [u8],
    request_len: &mut usize,
    tls_output: Option<&TlsOutput>,
) -> io::Result<Retirement> {
    let Some(reply) = active.as_ref() else {
        return Ok(Retirement::Pending);
    };
    let ends = (reply.header_len, reply.body.len());
    let offsets = response_offsets(ends.0, ends.1, *sent).ok_or(io::ErrorKind::InvalidData)?;
    if offsets != ends || tls_output.is_some_and(|output| !output.can_stage()) {
        return Ok(Retirement::Pending);
    }
    if reply.consumed == 0 || reply.consumed > *request_len || *request_len > request.len() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let retirement = if reply.close {
        Retirement::Close
    } else {
        request.copy_within(reply.consumed..*request_len, 0);
        *request_len -= reply.consumed;
        Retirement::KeepAlive
    };
    *active = None;
    *sent = 0;
    Ok(retirement)
}

#[derive(Default)]
pub struct TlsOutput {
    pending: Range<usize>,
    close_after_tx: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum WriteStep {
    Progress(NonZeroUsize),
    Blocked,
    Drained,
    Shutdown,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ReceiveStep {
    EmptyInput,
    NeedMore,
    Progress { record: Record, queued: usize },
}

#[derive(Debug)]
#[allow(dead_code)] // The verification caller checks the committed spans.
pub struct ReceiveSpans<'a> {
    pub pending_wire: &'a [u8],
    pub pending_request: &'a [u8],
    pub application: &'a [u8],
    pub output: &'a [u8],
    pub closing: bool,
}

impl<'a> ReceiveSpans<'a> {
    pub fn capture(
        (wire, wire_len): (&'a [u8], usize),
        (request, old_len, len): (&'a [u8], usize, usize),
        (transmit, output): (&'a [u8; RECORD_OUTPUT_CAP], &TlsOutput),
    ) -> Self {
        Self {
            pending_wire: wire.get(..wire_len).unwrap_or_default(),
            pending_request: request.get(..len).unwrap_or_default(),
            application: request.get(old_len..len).unwrap_or_default(),
            output: output.pending_bytes(transmit),
            closing: output.is_closing(),
        }
    }
}

#[derive(Debug)]
pub struct ReceiveFailure {
    pub committed: Option<Record>,
    pub error: io::Error,
}

impl From<io::Error> for ReceiveFailure {
    fn from(error: io::Error) -> Self {
        Self {
            committed: None,
            error,
        }
    }
}

impl From<ReceiveFailure> for io::Error {
    fn from(failure: ReceiveFailure) -> Self {
        failure.error
    }
}

pub fn process_tls_input<S>(
    (wire, wire_len): (&mut [u8], &mut usize),
    (request, request_len): (&mut [u8], &mut usize),
    (transmit, output): (&mut [u8; RECORD_OUTPUT_CAP], &mut TlsOutput),
    state: &mut S,
    input: impl FnOnce(&mut S, &[u8], &mut [u8; RECORD_OUTPUT_CAP], &mut [u8]) -> io::Result<Record>,
    close: impl FnOnce(&mut S, &mut [u8; RECORD_OUTPUT_CAP]) -> io::Result<usize>,
) -> Result<ReceiveStep, ReceiveFailure> {
    if !output.can_stage() {
        return Err(io::Error::from(io::ErrorKind::InvalidData).into());
    }
    if *wire_len == 0 {
        return Ok(ReceiveStep::EmptyInput);
    }
    let Some(record) = receive_pending(wire, wire_len, request, request_len, |pending, free| {
        input(state, pending, transmit, free)
    })?
    else {
        return Ok(ReceiveStep::NeedMore);
    };
    // receive_pending already committed the core's counts. Preserve that
    // result if producing or queuing the terminal output fails.
    let after_input = |error| ReceiveFailure {
        committed: Some(record),
        error,
    };
    let length = match record.disposition {
        Disposition::Shutdown if record.output == 0 => {
            output.stage_close(transmit, |wire| close(state, wire))
        }
        _ => output
            .queue(record.output, record.disposition != Disposition::Continue)
            .map(|()| record.output),
    }
    .map_err(after_input)?;
    Ok(ReceiveStep::Progress {
        record,
        queued: length,
    })
}

impl TlsOutput {
    pub fn pending_len(&self) -> usize {
        self.pending.len()
    }

    pub fn pending_bytes<'a>(&self, buffer: &'a [u8; RECORD_OUTPUT_CAP]) -> &'a [u8] {
        &buffer[self.pending.clone()]
    }

    pub fn is_closing(&self) -> bool {
        self.close_after_tx
    }

    fn can_stage(&self) -> bool {
        self.pending.is_empty() && !self.close_after_tx
    }

    pub fn queue(&mut self, length: usize, close_after_tx: bool) -> io::Result<()> {
        if !self.can_stage() || length > RECORD_OUTPUT_CAP {
            return Err(io::ErrorKind::InvalidData.into());
        }
        self.pending = 0..length;
        self.close_after_tx = close_after_tx;
        Ok(())
    }

    pub fn stage_close(
        &mut self,
        wire: &mut [u8; RECORD_OUTPUT_CAP],
        close: impl FnOnce(&mut [u8; RECORD_OUTPUT_CAP]) -> io::Result<usize>,
    ) -> io::Result<usize> {
        if !self.can_stage() {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let length = close(wire)?;
        self.queue(length, true)?;
        Ok(length)
    }

    pub fn stage_application(
        &mut self,
        wire: &mut [u8; RECORD_OUTPUT_CAP],
        scratch: &mut [u8],
        head: &[u8],
        body: &[u8],
        sent: &mut usize,
        seal: impl FnOnce(&[u8], &mut [u8; RECORD_OUTPUT_CAP]) -> io::Result<usize>,
    ) -> io::Result<()> {
        if !self.can_stage() || head.len() > scratch.len() {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let take = (scratch.len() - head.len()).min(body.len());
        let len = head.len() + take;
        if len == 0 {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let next = sent.checked_add(len).ok_or(io::ErrorKind::InvalidData)?;
        let (header, body_space) = scratch[..len].split_at_mut(head.len());
        header.copy_from_slice(head);
        body_space.copy_from_slice(&body[..take]);
        let length = seal(&scratch[..len], wire)?;
        if length == 0 {
            return Err(io::ErrorKind::InvalidData.into());
        }
        self.queue(length, false)?;
        *sent = next;
        Ok(())
    }

    pub fn write_once(
        &mut self,
        buffer: &[u8; RECORD_OUTPUT_CAP],
        write: impl FnOnce(&[u8]) -> io::Result<usize>,
    ) -> io::Result<WriteStep> {
        if self.pending.is_empty() {
            return Ok(if self.close_after_tx {
                WriteStep::Shutdown
            } else {
                WriteStep::Drained
            });
        }
        let pending = self.pending_bytes(buffer);
        let Transfer::Transferred(written) = nonblocking(write(pending), io::ErrorKind::WriteZero)?
        else {
            return Ok(WriteStep::Blocked);
        };
        if written.get() > pending.len() {
            return Err(io::ErrorKind::InvalidData.into());
        }
        self.pending.start += written.get();
        Ok(WriteStep::Progress(written))
    }
}
