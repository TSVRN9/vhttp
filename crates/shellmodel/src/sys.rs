//! The constants, specs and small lemmas of shell's `sys` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::theorem::MAX_RECV;

verus! {

/// One `getrandom`'s buffer: at most 256 bytes are never cut short (getrandom(2)).
pub const RAND_CHUNK: usize = 256;

/// One call, with its arguments and what came back.
#[allow(inconsistent_fields)]
pub ghost enum Call {
    Args(Seq<Seq<u8>>),
    Open { path: Seq<u8>, fd: i64 },
    Read { fd: i32, got: Seq<u8> },
    /// A `read` whose result is no length of its buffer: an errno.
    ReadErr { fd: i32, r: i64 },
    Close { fd: i32 },
    Write { fd: i32, d: Seq<u8> },
    Socket { domain: i32, fd: i64 },
    SetOpt { fd: i32, level: i32, name: i32, val: i32, r: i64 },
    Bind { fd: i32, sa: Seq<u8>, r: i64 },
    SigAction { sig: u64, r: (i64, u64) },
    SigBlock { mask: u64, r: i64 },
    SignalFd { mask: u64, fd: i64 },
    Wait { fd: i32, sig: i32, timeout: Option<(i64, i64)>, r: (i64, i16, i16) },
    Recv { fd: i32, sa: Seq<u8>, ctl: Seq<u8>, d: Seq<u8> },
    /// A `recvmsg` whose results are no lengths of its buffers: an errno.
    RecvErr { fd: i32, r: i64 },
    Send { fd: i32, sa: Seq<u8>, ctl: Seq<u8>, d: Seq<u8>, r: i64 },
    Clock { r: (i64, i64) },
    Random { got: Seq<u8> },
    RandomErr { r: i64 },
}

} // verus!
