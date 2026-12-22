//! What the unverified adapter may rely on (catalog C9): Verus checks a callee's `requires` only at calls in verified code, and a
//! trait's `ensures` only in an impl it verifies, and `crates/os` is neither. So this module makes the adapter's one call into
//! verified code with an arbitrary argument, and implements its trait with arbitrary results. It verifies only while the fn
//! has no `requires` and the trait neither a `requires` nor an `ensures`. Which fns the adapter calls and which methods it
//! implements is read off tools/ct-driver/expected-forward.txt (ctmir::fwd). Nothing calls this module.
use crate::sys::{Sys, CHUNK, CTL_MAX, RAND_CHUNK, SA_MAX};
use crate::theorem::MAX_RECV;
use vstd::prelude::*;

verus! {

/// `os`'s `main`'s call.
pub fn calls<S: Sys>(s: S) {
    let _ = crate::host::program(s);
}

/// Every method, whatever the state and the arguments.
pub fn methods<S: Sys>(
    s: &mut S, a: i32, b: i32, c: i32, e: i32, m: u64, n: usize, k: usize, t: Option<(i64, i64)>, path: &Vec<u8>, d: &[u8],
    chunk: &mut [u8; CHUNK], buf: &mut [u8; MAX_RECV], sa: &mut [u8; SA_MAX], ctl: &mut [u8; CTL_MAX], rand: &mut [u8; RAND_CHUNK],
) {
    let _ = s.args();
    let _ = s.open(path);
    let _ = s.read(a, chunk);
    let _ = s.close_fd(a);
    let _ = s.write(a, d);
    let _ = s.socket(a);
    let _ = s.setsockopt(a, b, c, e);
    let _ = s.bind(a, sa, n);
    let _ = s.sigaction(m);
    let _ = s.sigblock(m);
    let _ = s.signalfd(m);
    let _ = s.wait(a, b, t);
    let _ = s.recvmsg(a, buf, sa, ctl);
    let _ = s.sendmsg(a, d, sa, n, ctl, k);
    let _ = s.clock();
    let _ = s.getrandom(rand);
    s.exit(a);
}

/// An OS that answers anything: its fields are whatever its maker chose.
pub struct Any {
    pub args: Vec<Vec<u8>>,
    pub r: i64,
    pub act: (i64, u64),
    pub woke: (i64, i16, i16),
    pub got: (i64, usize, usize),
    pub now: (i64, i64),
    pub chunk: [u8; CHUNK],
    pub buf: [u8; MAX_RECV],
    pub sa: [u8; SA_MAX],
    pub ctl: [u8; CTL_MAX],
    pub rand: [u8; RAND_CHUNK],
}

impl Sys for Any {
    fn args(&mut self) -> (r: Vec<Vec<u8>>) {
        let mut v = Vec::new();
        core::mem::swap(&mut v, &mut self.args);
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

    fn sigaction(&mut self, _sig: u64) -> (r: (i64, u64)) { self.act }

    fn sigblock(&mut self, _mask: u64) -> (r: i64) { self.r }

    fn signalfd(&mut self, _mask: u64) -> (r: i64) { self.r }

    fn wait(&mut self, _fd: i32, _sig: i32, _timeout: Option<(i64, i64)>) -> (r: (i64, i16, i16)) { self.woke }

    fn recvmsg(&mut self, _fd: i32, buf: &mut [u8; MAX_RECV], sa: &mut [u8; SA_MAX], ctl: &mut [u8; CTL_MAX]) -> (r: (
        i64,
        usize,
        usize,
    )) {
        *buf = self.buf;
        *sa = self.sa;
        *ctl = self.ctl;
        self.got
    }

    fn sendmsg(&mut self, _fd: i32, _d: &[u8], _sa: &[u8; SA_MAX], _sn: usize, _ctl: &[u8; CTL_MAX], _cn: usize) -> (r: i64) {
        self.r
    }

    fn clock(&mut self) -> (r: (i64, i64)) { self.now }

    fn getrandom(&mut self, buf: &mut [u8; RAND_CHUNK]) -> (r: i64) {
        *buf = self.rand;
        self.r
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn exit(&mut self, _code: i32) -> ! {
        loop {
        }
    }
}

} // verus!
