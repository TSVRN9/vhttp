//! What the unverified adapter may rely on (catalog C9): Verus checks a callee's `requires` only at calls in verified code, and a
//! trait's `ensures` only in an impl it verifies, and `crates/os` is neither. So this module makes the adapter's one call into
//! verified code with an arbitrary argument, and implements its trait with arbitrary results. It verifies only while `program`
//! has no `requires` and `Sys` no `ensures`. That the adapter calls and implements nothing else is read off
//! tools/ct-driver/expected-forward.txt (ctmir::fwd). Nothing calls this module.
use crate::sys::{Sys, CHUNK, CTL_MAX, RAND_CHUNK, SA_MAX};
use crate::theorem::MAX_RECV;
use vstd::prelude::*;

verus! {

/// `os`'s `main`'s call.
pub fn calls<S: Sys>(s: S) {
    let _ = crate::host::program(s);
}

/// An OS that answers anything: its fields are whatever its maker chose. Only `exit`, which has no result, is `S`'s.
pub struct Any<S> {
    pub s: S,
    pub argv: Vec<Vec<u8>>,
    pub r: i64,
    pub n: (usize, usize),
    pub sig: (i64, u64),
    pub ready: (i64, i16, i16),
    pub now: (i64, i64),
    pub chunk: [u8; CHUNK],
    pub buf: [u8; MAX_RECV],
    pub sa: [u8; SA_MAX],
    pub ctl: [u8; CTL_MAX],
    pub rand: [u8; RAND_CHUNK],
}

impl<S: Sys> Sys for Any<S> {
    fn args(&mut self) -> (r: Vec<Vec<u8>>) {
        let mut v = Vec::new();
        core::mem::swap(&mut v, &mut self.argv);
        v
    }

    fn open(&mut self, _path: &Vec<u8>) -> (r: i64) { self.r }

    fn read(&mut self, _fd: i32, buf: &mut [u8; CHUNK]) -> (r: i64) {
        *buf = self.chunk;
        self.r
    }

    fn close_fd(&mut self, _fd: i32) -> (r: i64) { self.r }

    fn write(&mut self, _fd: i32, _d: &[u8]) -> (r: i64) { self.r }

    fn socket(&mut self, _domain: i32) -> (r: i64) { self.r }

    fn setsockopt(&mut self, _fd: i32, _level: i32, _name: i32, _val: i32) -> (r: i64) { self.r }

    fn bind(&mut self, _fd: i32, _sa: &[u8; SA_MAX], _len: usize) -> (r: i64) { self.r }

    fn sigaction(&mut self, _sig: u64) -> (r: (i64, u64)) { self.sig }

    fn sigblock(&mut self, _mask: u64) -> (r: i64) { self.r }

    fn signalfd(&mut self, _mask: u64) -> (r: i64) { self.r }

    fn wait(&mut self, _fd: i32, _sig: i32, _timeout: Option<(i64, i64)>) -> (r: (i64, i16, i16)) { self.ready }

    fn recvmsg(&mut self, _fd: i32, buf: &mut [u8; MAX_RECV], sa: &mut [u8; SA_MAX], ctl: &mut [u8; CTL_MAX]) -> (r: (i64, usize, usize)) {
        *buf = self.buf;
        *sa = self.sa;
        *ctl = self.ctl;
        (self.r, self.n.0, self.n.1)
    }

    fn sendmsg(&mut self, _fd: i32, _d: &[u8], _sa: &[u8; SA_MAX], _sn: usize, _ctl: &[u8; CTL_MAX], _cn: usize) -> (r: i64) { self.r }

    fn clock(&mut self) -> (r: (i64, i64)) { self.now }

    fn getrandom(&mut self, buf: &mut [u8; RAND_CHUNK]) -> (r: i64) {
        *buf = self.rand;
        self.r
    }

    fn exit(&mut self, code: i32) -> ! { self.s.exit(code) }
}

} // verus!
