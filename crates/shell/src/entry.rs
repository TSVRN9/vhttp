//! What the unverified adapter may rely on (catalog C9): Verus checks a callee's `requires` only at calls in verified code, and a
//! trait's `ensures` only in an impl it verifies, and `crates/os` is neither. So this module makes the adapter's calls into
//! verified code with arbitrary arguments, and implements its trait with arbitrary results. It verifies only while the fns
//! have no `requires` and the trait no `ensures`. Which fns the adapter calls and which methods it implements is read off
//! tools/ct-driver/expected-forward.txt (ctmir::fwd). Nothing calls this module.
use crate::io::{Io, RAND_POOL};
use crate::server::{Server, ServerConfig};
use crate::theorem::{Addr, MAX_RECV};
use crate::units::Units;
use vstd::prelude::*;

verus! {

/// `os::start`'s and `os`'s `main`'s calls.
pub fn calls<'a, U: Units<'a>, I: Io>(
    argv: &[Vec<u8>], args: &[Vec<u8>], files: &[Vec<u8>], df: bool, io: &mut I, cfg: &'a mut Option<ServerConfig>, s: Server<'a, U>,
) {
    let _ = loader::load::listen(argv);
    let _ = Server::<'a, U>::boot(args, files, df, io, cfg);
    crate::run(s, io);
}

/// The adapter calls `clock` itself, from `recv`; the other methods stand with it.
pub fn methods<I: Io>(io: &mut I, buf: &mut [u8; MAX_RECV], wait: Option<u64>, d: &[u8], to: Addr, pool: &mut [u8; RAND_POOL]) {
    let _ = io.recv(buf, wait);
    let _ = io.send(d, to);
    let _ = io.clock();
    io.random(pool);
    io.log(d);
}

/// An OS that answers anything: its fields are whatever its maker chose.
pub struct Any {
    pub buf: [u8; MAX_RECV],
    pub got: Option<(usize, Addr)>,
    pub sent: bool,
    pub now: u64,
    pub pool: [u8; RAND_POOL],
}

impl Io for Any {
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], _wait_until: Option<u64>) -> (r: Option<(usize, Addr)>) {
        *buf = self.buf;
        self.got
    }

    fn send(&mut self, _d: &[u8], _to: Addr) -> (r: bool) { self.sent }

    fn clock(&mut self) -> (r: u64) { self.now }

    fn random(&mut self, out: &mut [u8; RAND_POOL]) { *out = self.pool; }

    fn log(&mut self, _line: &[u8]) {}
}

} // verus!
