//! The IO boundary (design §5.2). `shell::host::Host` implements it over the system calls, and says of each method which
//! calls it made; a test implements it without any. `recv` and `send` ask that
//! the server be on course (`crate::course`), so that the master statement holds of a server that never ends; the ensures
//! say that the process stays the one that began and that `seen` lists its datagrams, clock reads, pools and waits, and nothing of the values
//! returned but that a datagram fits the buffer, so the turn holds for any of them; every fact the theorem needs is enforced
//! in verified code (`turn` clamps the clock, `recv`'s length is checked against the buffer, every `Io` call is
//! recorded in the history). Every argument is owned, `Copy`, or a buffer owned by the call (rule 2), so no method can
//! reach verified state.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::course::{most_sent, on_course, underway};
#[cfg(verus_keep_ghost)]
use crate::host::Began;
#[cfg(verus_keep_ghost)]
use crate::wire::{came, went, Seen};
use crate::theorem::{Addr, MAX_RECV};
use quic::conn::RAND_LEN;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecRand;
use crate::theorem::{DRAW_K, SPARE_OFF};
use byteq::wipe::*;

verus! {

/// The bytes of a pool that go out in the clear or name what does: the three connection pools and the ServerHello random of
/// `quictls`' `Rand`, then `DRAW_K` 8-byte spares a unit redraws colliding CID ranges from (SCT-R10).
pub const OPEN_LEN: usize = SPARE_OFF + 8 * DRAW_K;

/// The bytes of a pool that are secret: the ECDHE scalar and the signature's salt; at boot, the keys.
pub const SEC_LEN: usize = 64;

pub const RAND_POOL: usize = OPEN_LEN + SEC_LEN;

/// One pool of random bytes, public and secret ones apart: two arrays filled by two draws, so that what the kernel is
/// asked for tells which bytes must stay secret (docs/carryovers.tsv sc-ct-taint-sem).
pub struct Pool {
    pub open: [u8; OPEN_LEN],
    pub sec: [u8; SEC_LEN],
}

impl View for Pool {
    type V = Seq<u8>;

    open spec fn view(&self) -> Seq<u8> {
        self.open@ + self.sec@
    }
}

impl Pool {
    pub fn zero() -> (r: Self)
        ensures
            r.open@ == zeroed(OPEN_LEN as nat) && r.sec@ == zeroed(SEC_LEN as nat),
    {
        let r = Pool { open: [0; OPEN_LEN], sec: [0; SEC_LEN] };
        assert(r.open@ =~= zeroed(OPEN_LEN as nat) && r.sec@ =~= zeroed(SEC_LEN as nat));
        r
    }

    /// Zeroed when the turn is done with it (tr-43).
    pub fn wipe(&mut self)
        ensures
            final(self)@ == zeroed(RAND_POOL as nat),
    {
        wipe515(&mut self.open);
        wipe64(&mut self.sec);
        assert(self@ =~= zeroed(RAND_POOL as nat));
    }
}

/// One draw (`Io::random`): two pools, the first for a turn's timer, the second for its other unit. One `Rand` event holds
/// both, the first's bytes and then the second's.
pub const RAND_DRAW: usize = 2 * RAND_POOL;

/// The same process behind it, and a stop once asked for stays so.
pub open spec fn kept<I: Io>(a: I, b: I) -> bool {
    &&& b.origin() == a.origin()
    &&& a.asked() ==> b.asked()
}

pub trait Io {
    /// What the process behind it began with (`shell::host::Host::since`).
    spec fn origin(&self) -> Began;

    /// The operator asked for the stop.
    spec fn asked(&self) -> bool;

    /// Every datagram, clock read, random pool and wait that went through it so far.
    spec fn seen(&self) -> Seen;

    /// The one method that waits: one datagram into `buf`, waiting at most until `wait_until` (µs on `clock`'s scale; `None`: no deadline), with
    /// its length and sender; `None` when nothing arrived.
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>) -> (r: Option<(usize, Addr)>)
        requires
            on_course(old(self).origin(), old(self).seen()),
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            // it asked once, and says so; the operator may have asked for the stop, before the datagram was taken from the socket
            r matches Some((len, from)) ==> len <= MAX_RECV && final(self).seen() == old(self).seen().signalled(final(self).seen().rang(old(self).seen())).came(
                came(from, final(buf)@.take(len as int)),
            ).asked(final(self).seen().asks.last()),
            r is None ==> final(self).seen() == old(self).seen().signalled(final(self).seen().rang(old(self).seen())).asked(final(self).seen().asks.last()),
            final(self).seen().asks.last().got == (r is Some),
            final(self).seen().asks.last().after == old(self).seen().reads.len(),
            wait_until matches Some(t) ==> final(self).seen().asks.last().by_time(t),
    ;

    /// Sends `d` to `to`; the result is recorded and trusted for nothing: a failed send is a lost datagram.
    fn send(&mut self, d: &[u8], to: Addr) -> (r: bool)
        requires
            underway(old(self).origin(), old(self).seen(), (most_sent() - 1) as nat),
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen().went(went(to, d@, r)),
    ;

    /// The time in µs; any value but the last of `u64` is accepted (`turn` makes it monotone). No deadline can be set past that one, so a
    /// timer due then would stay due: a clock that got there stands one before it (`host::micros`).
    fn clock(&mut self) -> (r: u64)
        ensures
            r < u64::MAX,
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen().read(r),
    ;

    /// Fresh random bytes; any bytes are accepted (§5.5).
    fn random(&mut self, out: &mut Pool, more: &mut Pool)
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen().drew(final(out)@ + final(more)@),
    ;

    /// Whether the operator has asked the server to stop; once it has, always.
    fn stopped(&mut self) -> (r: bool)
        ensures
            final(self).origin() == old(self).origin(),
            old(self).asked() ==> final(self).asked(),
            final(self).seen() == old(self).seen(),
            r ==> final(self).asked() && final(self).seen().stop_told(),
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
/// connection's, the refeed's, the completion's, then TLS's: its ServerHello random, and the secret bytes.
pub open spec fn rand_of(p: Seq<u8>) -> SpecRand {
    SpecRand {
        conn: p.subrange(0, RAND_LEN as int),
        refeed: p.subrange(RAND_LEN as int, 2 * RAND_LEN as int),
        complete: p.subrange(2 * RAND_LEN as int, 3 * RAND_LEN as int),
        tls: p.subrange(3 * RAND_LEN as int, SPARE_OFF as int) + p.subrange(OPEN_LEN as int, RAND_POOL as int),
    }
}

/// The two pools of one draw (`Io::random`): a turn's timer runs on the first, its work on the second.
pub open spec fn first_of(bytes: Seq<u8>) -> Seq<u8> {
    bytes.subrange(0, RAND_POOL as int)
}

pub open spec fn second_of(bytes: Seq<u8>) -> Seq<u8> {
    bytes.subrange(RAND_POOL as int, RAND_DRAW as int)
}

} // verus!
