use std::io;

pub const REQUEST_CAP: usize = 8192;
pub const RECORD_INPUT_CAP: usize = 16700;
pub const RECORD_OUTPUT_CAP: usize = 20480;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeInputKind {
    Records,
    HybridHello,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NativeInputReport {
    pub kind: NativeInputKind,
    pub wire_len: usize,
    pub app_capacity: usize,
    // Consumed wire, native output, delivered application bytes, disposition.
    pub words: [u32; 4],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disposition {
    Continue,
    Fatal,
    Shutdown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    pub consumed: usize,
    pub output: usize,
    pub app: usize,
    pub disposition: Disposition,
}

impl Record {
    pub fn decode(words: [u32; 4], input_len: usize, app_cap: usize) -> Option<Self> {
        let [consumed, output, app, status] = words;
        let disposition = match status {
            0 => Disposition::Continue,
            1 => Disposition::Fatal,
            2 => Disposition::Shutdown,
            _ => return None,
        };
        let (consumed, output, app) = (consumed as usize, output as usize, app as usize);
        if consumed > input_len || output > RECORD_OUTPUT_CAP || app > app_cap {
            return None;
        }
        if consumed == 0 && (output != 0 || app != 0 || disposition != Disposition::Continue) {
            return None;
        }
        if disposition != Disposition::Continue && app != 0 {
            return None;
        }
        Some(Self {
            consumed,
            output,
            app,
            disposition,
        })
    }

    // Use the same input span and request capacity passed to the core.
    pub fn consume(&self, pending: &mut [u8], request_len: &mut usize) -> usize {
        pending.copy_within(self.consumed.., 0);
        *request_len += self.app;
        pending.len() - self.consumed
    }
}

// The input callback decodes the core result against the spans it receives.
pub fn receive_pending(
    wire: &mut [u8],
    wire_len: &mut usize,
    request: &mut [u8],
    request_len: &mut usize,
    input: impl FnOnce(&[u8], &mut [u8]) -> io::Result<Record>,
) -> io::Result<Option<Record>> {
    if *wire_len == 0 {
        return Ok(None);
    }
    let pending = wire
        .get_mut(..*wire_len)
        .ok_or(io::ErrorKind::InvalidData)?;
    let free = request
        .get_mut(*request_len..)
        .ok_or(io::ErrorKind::InvalidData)?;
    let record = input(pending, free)?;
    if record.consumed == 0 {
        return Ok(None);
    }
    *wire_len = record.consume(pending, request_len);
    Ok(Some(record))
}

#[derive(Default)]
pub struct ReceiveGate {
    stopped: bool,
}

impl ReceiveGate {
    pub(crate) fn is_open(&self) -> bool {
        !self.stopped
    }

    pub fn input(
        &mut self,
        input_len: usize,
        app_cap: usize,
        call_core: impl FnOnce() -> io::Result<[u32; 4]>,
    ) -> io::Result<Record> {
        if self.stopped {
            return Err(io::ErrorKind::ConnectionAborted.into());
        }
        let invalid = || {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid result from verified core",
            )
        };
        let result = if input_len > RECORD_INPUT_CAP || app_cap > REQUEST_CAP {
            Err(invalid())
        } else {
            call_core()
                .and_then(|words| Record::decode(words, input_len, app_cap).ok_or_else(invalid))
        };
        self.stopped =
            !matches!(&result, Ok(record) if record.disposition == Disposition::Continue);
        result
    }
}
