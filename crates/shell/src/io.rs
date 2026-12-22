//! The IO boundary (design §5.2). `shell::host::Host` implements it over the system calls, and says of each method which
//! calls it made; a test implements it without any. No method has a requires; the ensures
//! say that the process stays the one that began and that `got` and `sent` list its datagrams, and nothing of the values
//! returned but that a datagram fits the buffer, so the turn holds for any of them; every fact the theorem needs is enforced
//! in verified code (`turn` clamps the clock, `recv`'s length is checked against the buffer, every `Io` call is
//! recorded in the history). Every argument is owned, `Copy`, or a buffer owned by the call (rule 2), so no method can
//! reach verified state.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::host::Began;
#[cfg(verus_keep_ghost)]
use crate::wire::{came, went, Came, Went};
use crate::theorem::{Addr, MAX_RECV};
use quic::conn::RAND_LEN;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecRand;
use tls::codes::TLS_RAND_LEN;

verus! {

/// The bytes one `random` call fills: the three connection pools and the TLS random of `quictls`' `Rand`, then
/// `DRAW_K` 8-byte spares a unit redraws colliding CID ranges from (SCT-R10).
pub const RAND_POOL: usize = crate::theorem::SPARE_OFF + 8 * crate::theorem::DRAW_K;

pub trait Io {
    /// What the process behind it began with (`shell::host::Host::since`).
    spec fn origin(&self) -> Began;

    /// Every datagram it was given to send so far, with its result.
    spec fn sent(&self) -> Seq<Went>;

    /// Every datagram it returned so far.
    spec fn got(&self) -> Seq<Came>;

    /// One datagram into `buf`, waiting at most until `wait_until` (µs on `clock`'s scale; `None`: no deadline), with
    /// its length and sender; `None` when nothing arrived.
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>) -> (r: Option<(usize, Addr)>)
        ensures
            final(self).origin() == old(self).origin(),
            r matches Some((len, from)) ==> len <= MAX_RECV && final(self).got() == old(self).got().push(
                came(from, final(buf)@.take(len as int)),
            ),
            r is None ==> final(self).got() == old(self).got(),
            final(self).sent() == old(self).sent(),
    ;

    /// Sends `d` to `to`; the result is recorded and trusted for nothing: a failed send is a lost datagram.
    fn send(&mut self, d: &[u8], to: Addr) -> (r: bool)
        ensures
            final(self).origin() == old(self).origin(),
            final(self).got() == old(self).got(),
            final(self).sent() == old(self).sent().push(went(to, d@, r)),
    ;

    /// The time in µs; any value is accepted (`turn` makes it monotone).
    fn clock(&mut self) -> (r: u64)
        ensures
            final(self).origin() == old(self).origin(),
            final(self).got() == old(self).got(),
            final(self).sent() == old(self).sent(),
    ;

    /// Fresh random bytes; any bytes are accepted (§5.5).
    fn random(&mut self, out: &mut [u8; RAND_POOL])
        ensures
            final(self).origin() == old(self).origin(),
            final(self).got() == old(self).got(),
            final(self).sent() == old(self).sent(),
    ;

    /// Whether the operator has asked the server to stop; once it has, always.
    fn stopped(&mut self) -> (r: bool)
        ensures
            final(self).origin() == old(self).origin(),
            final(self).got() == old(self).got(),
            final(self).sent() == old(self).sent(),
    ;

    /// From now on no `recv` waits past `t` (µs on `clock`'s scale).
    fn wake_by(&mut self, t: u64)
        ensures
            final(self).origin() == old(self).origin(),
            final(self).got() == old(self).got(),
            final(self).sent() == old(self).sent(),
    ;

    /// One log line (§11.2 aud-prod). Output only: it returns nothing and no verified state reads what the OS does with
    /// it, so it is not an `Ev` and the theorem does not mention it.
    fn log(&mut self, line: &[u8])
        ensures
            final(self).origin() == old(self).origin(),
            final(self).got() == old(self).got(),
            final(self).sent() == old(self).sent(),
    ;
}

/// The pool `random` filled, split the way `quictls::glue::Rand` is (today's `crates/server` layout): the
/// connection's, the refeed's, the completion's, then TLS's.
pub open spec fn rand_of(p: Seq<u8>) -> SpecRand {
    SpecRand {
        conn: p.subrange(0, RAND_LEN as int),
        refeed: p.subrange(RAND_LEN as int, 2 * RAND_LEN as int),
        complete: p.subrange(2 * RAND_LEN as int, 3 * RAND_LEN as int),
        tls: p.subrange(3 * RAND_LEN as int, 3 * RAND_LEN as int + TLS_RAND_LEN as int),
    }
}

} // verus!
