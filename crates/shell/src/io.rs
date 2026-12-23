//! The IO boundary (design §5.2). `shell::host::Host` implements it over the system calls, and says of each method which
//! calls it made; a test implements it without any. No method requires more than the budget its own work takes; the ensures
//! say that the process stays the one that began and that `seen` lists its datagrams, clock reads, pools and waits, and nothing of the values
//! returned but that a datagram fits the buffer, so the turn holds for any of them; every fact the theorem needs is enforced
//! in verified code (`turn` clamps the clock, `recv`'s length is checked against the buffer, every `Io` call is
//! recorded in the history). Every argument is owned, `Copy`, or a buffer owned by the call (rule 2), so no method can
//! reach verified state.
use byteq::budget::Budget;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::host::Began;
#[cfg(verus_keep_ghost)]
use crate::wire::{came, went, Seen};
use crate::theorem::{Addr, MAX_RECV};
use quic::conn::RAND_LEN;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecRand;
use tls::codes::TLS_RAND_LEN;

verus! {

/// The bytes one `random` call fills: the three connection pools and the TLS random of `quictls`' `Rand`, then
/// `DRAW_K` 8-byte spares a unit redraws colliding CID ranges from (SCT-R10).
pub const RAND_POOL: usize = crate::theorem::SPARE_OFF + 8 * crate::theorem::DRAW_K;

/// The same process behind it, and a stop once asked for stays so.
pub open spec fn kept<I: Io>(a: I, b: I) -> bool {
    &&& b.origin() == a.origin()
    &&& a.asked() ==> b.asked()
}

/// The ticks one `recv` may take: two compares of a control header.
pub const X_RECV: u64 = 40;

/// The ticks one `random` may take: one a byte of the pool, and one a call to the kernel.
pub const X_RANDOM: u64 = 2 * RAND_POOL as u64;

pub trait Io {
    /// What the process behind it began with (`shell::host::Host::since`).
    spec fn origin(&self) -> Began;

    /// The operator asked for the stop.
    spec fn asked(&self) -> bool;

    /// Every datagram, clock read, random pool and wait that went through it so far.
    spec fn seen(&self) -> Seen;

    /// The one method that waits: one datagram into `buf`, waiting at most until `wait_until` (µs on `clock`'s scale; `None`: no deadline), with
    /// its length and sender; `None` when nothing arrived.
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(
        usize,
        Addr,
    )>)
        requires
            old(b).n() >= X_RECV,
        ensures
            old(b).n() - final(b).n() <= X_RECV,
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            // it asked once, and says so
            r matches Some((len, from)) ==> len <= MAX_RECV && final(self).seen() == old(self).seen().came(
                came(from, final(buf)@.take(len as int)),
            ).asked(final(self).seen().asks.last()),
            r is None ==> final(self).seen() == old(self).seen().asked(final(self).seen().asks.last()),
            final(self).seen().asks.last().got == (r is Some),
            final(self).seen().asks.last().after == old(self).seen().reads.len(),
            wait_until matches Some(t) ==> final(self).seen().asks.last().by_time(t),
    ;

    /// Sends `d` to `to`; the result is recorded and trusted for nothing: a failed send is a lost datagram.
    fn send(&mut self, d: &[u8], to: Addr) -> (r: bool)
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen().went(went(to, d@, r)),
    ;

    /// The time in µs; any value is accepted (`turn` makes it monotone).
    fn clock(&mut self) -> (r: u64)
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen().read(r),
    ;

    /// Fresh random bytes; any bytes are accepted (§5.5).
    fn random(&mut self, out: &mut [u8; RAND_POOL], Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= X_RANDOM,
        ensures
            0 <= old(b).n() - final(b).n() <= X_RANDOM,
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen().drew(final(out)@),
    ;

    /// Whether the operator has asked the server to stop; once it has, always.
    fn stopped(&mut self) -> (r: bool)
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen(),
            r ==> final(self).asked(),
    ;

    /// From now on no `recv` waits past `t` (µs on `clock`'s scale).
    fn wake_by(&mut self, t: u64)
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen(),
    ;

    /// One log line (§11.2 aud-prod). Output only: it returns nothing and no verified state reads what the OS does with
    /// it, so it is not an `Ev` and the theorem does not mention it.
    fn log(&mut self, line: &[u8])
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen(),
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
