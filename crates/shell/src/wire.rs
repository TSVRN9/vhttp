//! The history against the system calls: the datagrams a history records received and sent, its clock reads and its random
//! pools (`got_of`, `sent_of`, `reads_of`, `pools_of`), and what the calls gave and took (`seen_by`), each in order and all in one order (`order`). `Io` carries both through the turns (`carried`), so what
//! the theorem says of the history it says of the kernel's calls.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::compose::dispatch_hist;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::host::{joined, micros, random_calls, Strs};
#[allow(unused_imports)]
use crate::io::{OPEN_LEN, SEC_LEN};
#[allow(unused_imports)]
use crate::order::Did;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::order::*;
#[allow(unused_imports)]
use crate::sockaddr::*;
#[allow(unused_imports)]
use crate::sys::{Call, RAND_CHUNK};
#[allow(unused_imports)]
use crate::theorem::{Addr, Ev};

verus! {

/// A datagram given to `sendmsg`: the peer's socket address, the control message that names the server's own address, the
/// bytes, and whether the call took them all.
pub ghost struct Went {
    pub sa: Seq<u8>,
    pub ctl: Seq<u8>,
    pub d: Seq<u8>,
    pub ok: bool,
}

/// A datagram `recvmsg` gave: the peer's address and link, the server's own address it came to, the bytes.
pub ghost struct Came {
    pub peer: Seq<u8>,
    pub link: Seq<u8>,
    pub local: Seq<u8>,
    pub d: Seq<u8>,
}

pub open spec fn went(to: Addr, d: Seq<u8>, ok: bool) -> Went {
    Went { sa: sockaddr_bytes(to.b@, to.link@), ctl: ctl_bytes(to.b@[0] == 4, to.local@), d, ok }
}

pub open spec fn came(from: Addr, d: Seq<u8>) -> Came {
    Came { peer: from.b@, link: from.link@, local: from.local@, d }
}

/// The datagrams a history records sent, in order.
#[verifier::opaque]
pub open spec fn sent_of(h: Seq<Ev>) -> Seq<Went>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        match h.last() {
            Ev::Sent { to, bytes, ok, .. } => sent_of(h.drop_last()).push(went(to, bytes, ok)),
            _ => sent_of(h.drop_last()),
        }
    }
}

/// The datagrams a history records received, in order.
#[verifier::opaque]
pub open spec fn got_of(h: Seq<Ev>) -> Seq<Came>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        match h.last() {
            Ev::Recv { from, bytes, .. } => got_of(h.drop_last()).push(came(from, bytes)),
            _ => got_of(h.drop_last()),
        }
    }
}

/// The clock's values a history records, before they are made monotone, in order.
#[verifier::opaque]
pub open spec fn reads_of(h: Seq<Ev>) -> Seq<u64>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        match h.last() {
            Ev::Clock { read, .. } => reads_of(h.drop_last()).push(read),
            _ => reads_of(h.drop_last()),
        }
    }
}

/// The random pools a history records, in order.
#[verifier::opaque]
pub open spec fn pools_of(h: Seq<Ev>) -> Seq<Seq<u8>>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        match h.last() {
            Ev::Rand { bytes } => pools_of(h.drop_last()).push(bytes),
            _ => pools_of(h.drop_last()),
        }
    }
}

/// The datagrams the calls `l` sent, in order: every `sendmsg`.
#[verifier::opaque]
pub open spec fn sends(l: Seq<Call>) -> Seq<Went>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else {
        match l.last() {
            Call::Send { sa, ctl, d, r, .. } => sends(l.drop_last()).push(Went { sa, ctl, d, ok: r == d.len() }),
            _ => sends(l.drop_last()),
        }
    }
}

/// The datagram one call gave: a `recvmsg`'s whose addresses are IPv4 or IPv6 ones. The socket is a UDP socket that
/// asks for the server's own address (`started`), so another shape is the kernel's fault, and dropped.
pub open spec fn came_by(c: Call) -> Option<Came> {
    match c {
        Call::Recv { sa, ctl, d, .. } => match (sockaddr_addr(sa), ctl_local(ctl)) {
            (Some((peer, link)), Some(local)) => Some(Came { peer, link, local, d }),
            _ => None,
        },
        _ => None,
    }
}

/// The datagrams the calls `l` gave, in order.
#[verifier::opaque]
pub open spec fn gets(l: Seq<Call>) -> Seq<Came>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else {
        match came_by(l.last()) {
            Some(x) => gets(l.drop_last()).push(x),
            None => gets(l.drop_last()),
        }
    }
}

/// The times the calls `l` read for the server, in order: every `clock_gettime` but one right before a wait with a
/// limit, which only turns a deadline into that limit (`waited`).
#[verifier::opaque]
pub open spec fn reads(l: Seq<Call>) -> Seq<u64>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else {
        let p = l.drop_last();
        match l.last() {
            Call::Clock { r } => reads(p).push(micros(r.0, r.1) as u64),
            Call::Wait { timeout: Some(_), .. } if p.len() > 0 && p.last() is Clock => reads(p.drop_last()),
            _ => reads(p),
        }
    }
}

/// The calls of one draw's public bytes, and of the draw: one more, for its secret bytes.
pub const DRAWS_OPEN: usize = (2 * OPEN_LEN + RAND_CHUNK - 1) / RAND_CHUNK;

pub const DRAWS: usize = DRAWS_OPEN + 1;

/// The two pools the results `got` of one draw's calls make, the first's bytes and then the second's. The first calls' bytes
/// are the public parts of both, the last call's the secret parts; each byte of a pool is one the kernel gave, and has one
/// place.
pub open spec fn draw_of(got: Strs) -> Seq<u8> {
    let (o, s) = (joined(got.drop_last()), got.last());
    (o.subrange(0, OPEN_LEN as int) + s.subrange(0, SEC_LEN as int)) + (o.subrange(OPEN_LEN as int, 2 * OPEN_LEN) + s.subrange(
        SEC_LEN as int,
        2 * SEC_LEN,
    ))
}

/// `l` ends with a whole draw's calls.
pub open spec fn drawn(l: Seq<Call>) -> bool {
    &&& l.len() >= DRAWS
    &&& forall|i: int| l.len() - DRAWS <= i < l.len() ==> #[trigger] l[i] is Random
}

/// The random pools the calls `l` drew, in order: `DRAWS` results of `getrandom` in a row make one (`draw_of`).
#[verifier::opaque]
pub open spec fn pools(l: Seq<Call>) -> Seq<Seq<u8>>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else if drawn(l) {
        let n = l.len() - DRAWS;
        pools(l.take(n)).push(draw_of(Seq::new(DRAWS as nat, |i: int| l[n + i]->Random_got)))
    } else {
        pools(l.drop_last())
    }
}

/// One time the server asked its socket for a datagram: how long it could wait, and whether a datagram came.
pub ghost struct Ask {
    /// The clock read right before and the most µs waited from then on; `None`: no limit.
    pub limit: Option<(nat, int)>,
    /// How many times the server had read the clock by then (`reads`): each turn reads it once, so this names the turn.
    pub after: nat,
    pub got: bool,
}

impl Ask {
    /// It could wait: its limit was not zero.
    pub open spec fn sleeps(self) -> bool {
        !(self.limit matches Some((_, d)) && d <= 0)
    }

    /// It waited no longer than until `t`, and not at all when `t` was past.
    pub open spec fn by_time(self, t: u64) -> bool {
        self.limit matches Some((at, d)) && at + d <= if t > at { t as int } else { at as int }
    }
}

/// The µs of a wait's limit, rounded up.
pub open spec fn wait_us(w: (i64, i64)) -> int {
    w.0 * 1_000_000 + (w.1 + 999) / 1000
}

/// The limit of a wait after the calls `p`, with the clock read right before it; without such a read (`waited`: there is one) it
/// counts as none.
pub open spec fn limit_of(p: Seq<Call>, timeout: Option<(i64, i64)>) -> Option<(nat, int)> {
    match timeout {
        Some(w) if p.len() > 0 && p.last() is Clock => Some((micros(p.last()->Clock_r.0, p.last()->Clock_r.1) as nat, wait_us(w))),
        _ => None,
    }
}

/// The times the calls `l` asked the socket, in order: every wait, and whether a `recvmsg` after it gave a datagram.
#[verifier::opaque]
pub open spec fn asks(l: Seq<Call>) -> Seq<Ask>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else {
        let p = l.drop_last();
        match l.last() {
            Call::Wait { timeout, .. } => asks(p).push(Ask { limit: limit_of(p, timeout), after: reads(l).len(), got: false }),
            c => if came_by(c) is Some && asks(p).len() > 0 {
                asks(p).drop_last().push(Ask { got: true, ..asks(p).last() })
            } else {
                asks(p)
            },
        }
    }
}

/// One more call.
pub proof fn lemma_asks_push(l: Seq<Call>, c: Call)
    ensures
        asks(l.push(c)) == match c {
            Call::Wait { timeout, .. } => asks(l).push(Ask { limit: limit_of(l, timeout), after: reads(l.push(c)).len(), got: false }),
            _ => if came_by(c) is Some && asks(l).len() > 0 {
                asks(l).drop_last().push(Ask { got: true, ..asks(l).last() })
            } else {
                asks(l)
            },
        },
{
    reveal_with_fuel(asks, 2);
    assert(l.push(c).drop_last() =~= l);
}

/// One more call that asks for nothing.
pub broadcast proof fn lemma_asks_skip(l: Seq<Call>, c: Call)
    requires
        !(c is Wait) && !(c is Recv),
    ensures
        #[trigger] asks(l.push(c)) == asks(l),
{
    lemma_asks_push(l, c);
}

/// What the calls `l` moved, read and drew, the times they asked, and all of it in the order the calls were made. `sig` is the stop signals' descriptor.
pub open spec fn seen_by(l: Seq<Call>, sig: i32) -> Seen {
    Seen { sent: sends(l), got: gets(l), reads: reads(l), pools: pools(l), asks: asks(l), acts: acts(l, sig) }
}

/// One more event.
pub broadcast proof fn lemma_sent_push(h: Seq<Ev>, e: Ev)
    ensures
        #[trigger] sent_of(h.push(e)) == match e {
            Ev::Sent { to, bytes, ok, .. } => sent_of(h).push(went(to, bytes, ok)),
            _ => sent_of(h),
        },
{
    reveal_with_fuel(sent_of, 2);
    reveal_with_fuel(got_of, 2);
    assert(h.push(e).drop_last() =~= h);
}

pub broadcast proof fn lemma_got_push(h: Seq<Ev>, e: Ev)
    ensures
        #[trigger] got_of(h.push(e)) == match e {
            Ev::Recv { from, bytes, .. } => got_of(h).push(came(from, bytes)),
            _ => got_of(h),
        },
{
    reveal_with_fuel(sent_of, 2);
    reveal_with_fuel(got_of, 2);
    assert(h.push(e).drop_last() =~= h);
}

pub proof fn lemma_reads_push(h: Seq<Ev>, e: Ev)
    ensures
        reads_of(h.push(e)) == match e {
            Ev::Clock { read, .. } => reads_of(h).push(read),
            _ => reads_of(h),
        },
{
    reveal_with_fuel(reads_of, 2);
    assert(h.push(e).drop_last() =~= h);
}

pub proof fn lemma_pools_push(h: Seq<Ev>, e: Ev)
    ensures
        pools_of(h.push(e)) == match e {
            Ev::Rand { bytes } => pools_of(h).push(bytes),
            _ => pools_of(h),
        },
{
    reveal_with_fuel(pools_of, 2);
    assert(h.push(e).drop_last() =~= h);
}

/// One more call.
pub broadcast proof fn lemma_sends_push(l: Seq<Call>, c: Call)
    ensures
        #[trigger] sends(l.push(c)) == match c {
            Call::Send { sa, ctl, d, r, .. } => sends(l).push(Went { sa, ctl, d, ok: r == d.len() }),
            _ => sends(l),
        },
{
    reveal_with_fuel(sends, 2);
    reveal_with_fuel(gets, 2);
    assert(l.push(c).drop_last() =~= l);
}

pub broadcast proof fn lemma_gets_push(l: Seq<Call>, c: Call)
    ensures
        #[trigger] gets(l.push(c)) == match came_by(c) {
            Some(x) => gets(l).push(x),
            None => gets(l),
        },
{
    reveal_with_fuel(sends, 2);
    reveal_with_fuel(gets, 2);
    assert(l.push(c).drop_last() =~= l);
}

/// One more call that is no clock read, no wait and no draw.
pub broadcast proof fn lemma_seen_push(l: Seq<Call>, c: Call)
    requires
        !(c is Clock) && !(c is Random) && !(c matches Call::Wait { timeout: Some(_), .. }),
    ensures
        #[trigger] reads(l.push(c)) == reads(l),
        pools(l.push(c)) == pools(l),
{
    reveal_with_fuel(reads, 2);
    assert(l.push(c).drop_last() =~= l);
    lemma_pools_skip(l, c);
}

pub broadcast proof fn lemma_pools_skip(l: Seq<Call>, c: Call)
    requires
        !(c is Random),
    ensures
        #[trigger] pools(l.push(c)) == pools(l),
{
    reveal_with_fuel(pools, 2);
    assert(l.push(c).drop_last() =~= l);
    assert(l.push(c)[l.len() as int] == c);
}

/// One more clock read.
pub broadcast proof fn lemma_reads_clock(l: Seq<Call>, r: (i64, i64))
    ensures
        #[trigger] reads(l.push(Call::Clock { r })) == reads(l).push(micros(r.0, r.1) as u64),
{
    reveal_with_fuel(reads, 2);
    assert(l.push(Call::Clock { r }).drop_last() =~= l);
}

/// A clock read and the wait it is for are no read of the server's.
pub proof fn lemma_reads_wait(l: Seq<Call>, r: (i64, i64), w: Call)
    requires
        w matches Call::Wait { timeout: Some(_), .. },
    ensures
        reads(l.push(Call::Clock { r }).push(w)) == reads(l),
{
    let m = l.push(Call::Clock { r });
    reveal_with_fuel(reads, 2);
    assert(m.push(w).drop_last() =~= m);
    assert(m.drop_last() =~= l);
}

/// A pool's draws make one pool more.
pub proof fn lemma_pools_drawn(l: Seq<Call>, got: Strs)
    requires
        got.len() == DRAWS,
    ensures
        pools(random_calls(l, got)) == pools(l).push(draw_of(got)),
        reads(random_calls(l, got)) == reads(l),
        asks(random_calls(l, got)) == asks(l),
{
    let m = random_calls(l, got);
    let n = m.len() - DRAWS;
    reveal_with_fuel(pools, 2);
    assert forall|i: int| n <= i < m.len() implies #[trigger] m[i] is Random by {
        assert(m[i] == Call::Random { got: got[i - n] });
    }
    assert(m.take(n) =~= l);
    assert(Seq::new(DRAWS as nat, |i: int| m[n + i]->Random_got) =~= got);
    lemma_reads_drawn(l, got);
}

proof fn lemma_reads_drawn(l: Seq<Call>, got: Strs)
    ensures
        reads(random_calls(l, got)) == reads(l),
        asks(random_calls(l, got)) == asks(l),
    decreases got.len(),
{
    let m = random_calls(l, got);
    if got.len() == 0 {
        assert(m =~= l);
    } else {
        reveal_with_fuel(reads, 2);
        reveal_with_fuel(asks, 2);
        assert(m.drop_last() =~= random_calls(l, got.drop_last()));
        assert(m.last() == Call::Random { got: got.last() });
        lemma_reads_drawn(l, got.drop_last());
    }
}

pub broadcast group group_wire {
    lemma_seen_push,
    lemma_pools_skip,
    lemma_reads_clock,
    lemma_asks_skip,
    lemma_acts_push,
    lemma_sent_push,
    lemma_got_push,
    lemma_sends_push,
    lemma_gets_push,
}

/// What went through an `Io`: the datagrams each way, the clock's values, the random pools and the times it was asked for a
/// datagram, each in order; and `acts`, all of them but the asks in the one order they were done in, with the operator's stop.
pub ghost struct Seen {
    pub sent: Seq<Went>,
    pub got: Seq<Came>,
    pub reads: Seq<u64>,
    pub pools: Seq<Seq<u8>>,
    pub asks: Seq<Ask>,
    pub acts: Seq<Did>,
}

/// Datagrams sent, as acts.
pub open spec fn wents(s: Seq<Went>) -> Seq<Did> {
    s.map_values(|x: Went| Did::Went(x))
}

impl Seen {
    pub open spec fn none() -> Seen {
        Seen { sent: Seq::empty(), got: Seq::empty(), reads: Seq::empty(), pools: Seq::empty(), asks: Seq::empty(), acts: Seq::empty() }
    }

    pub open spec fn went(self, x: Went) -> Seen {
        Seen { sent: self.sent.push(x), acts: self.acts.push(Did::Went(x)), ..self }
    }

    pub open spec fn came(self, x: Came) -> Seen {
        Seen { got: self.got.push(x), acts: self.acts.push(Did::Came(x)), ..self }
    }

    pub open spec fn asked(self, a: Ask) -> Seen {
        Seen { asks: self.asks.push(a), ..self }
    }

    pub open spec fn read(self, t: u64) -> Seen {
        Seen { reads: self.reads.push(t), acts: self.acts.push(Did::Read(t)), ..self }
    }

    pub open spec fn drew(self, p: Seq<u8>) -> Seen {
        Seen { pools: self.pools.push(p), acts: self.acts.push(Did::Drew(p)), ..self }
    }

    /// The operator asked for the stop now, if `t`.
    pub open spec fn signalled(self, t: bool) -> Seen {
        if t {
            Seen { acts: self.acts.push(Did::Told), ..self }
        } else {
            self
        }
    }

    /// The operator asked for the stop.
    pub open spec fn stop_told(self) -> bool {
        self.acts.contains(Did::Told)
    }

    /// The first thing since `old` is that the operator asked for the stop.
    pub open spec fn rang(self, old: Seen) -> bool {
        self.acts.len() > old.acts.len() && self.acts[old.acts.len() as int] is Told
    }

    /// Only datagrams were sent since `old`.
    pub open spec fn only_sent(self, old: Seen) -> bool {
        &&& self == (Seen { sent: self.sent, acts: self.acts, ..old })
        &&& old.sent.len() <= self.sent.len() && self.sent.take(old.sent.len() as int) == old.sent
        &&& self.acts == old.acts + wents(self.sent.skip(old.sent.len() as int))
    }
}

/// Nothing was sent.
pub proof fn lemma_only_none(a: Seen)
    ensures
        a.only_sent(a),
{
    assert(a.sent.take(a.sent.len() as int) =~= a.sent);
    assert(a.acts + wents(a.sent.skip(a.sent.len() as int)) =~= a.acts);
}

/// One more datagram sent.
pub proof fn lemma_only_push(a: Seen, b: Seen, x: Went)
    requires
        b.only_sent(a),
    ensures
        b.went(x).only_sent(a),
{
    let (c, n) = (b.went(x), a.sent.len() as int);
    assert(c.sent.take(n) =~= b.sent.take(n));
    assert(c.sent.skip(n) =~= b.sent.skip(n).push(x));
    assert(wents(c.sent.skip(n)) =~= wents(b.sent.skip(n)).push(Did::Went(x)));
    assert(c.acts =~= a.acts + wents(c.sent.skip(n)));
}

/// What went through is what the history `h` lists, in the one order it was done in (`order::follows`), with `w` received since and not yet in it.
#[verifier::opaque]
pub open spec fn tallies(io: Seen, h: Seq<Ev>, w: Seq<Came>) -> bool {
    &&& io.sent == sent_of(h)
    &&& io.got == got_of(h) + w
    &&& io.reads == reads_of(h)
    &&& io.pools == pools_of(h)
    &&& follows(io.acts, h, w)
}

/// The event `e` on both sides: `b` is `a` with it.
pub open spec fn seen_with(a: Seen, e: Ev, b: Seen) -> bool {
    match e {
        Ev::Sent { .. } | Ev::Recv { .. } => false,
        Ev::Clock { read, .. } => b == a.read(read),
        Ev::Rand { bytes } => b == a.drew(bytes),
        Ev::Stop => b == a && a.stop_told(),
        _ => b == a,
    }
}

/// An observation, recorded.
pub proof fn lemma_tally_seen(a: Seen, h: Seq<Ev>, e: Ev, b: Seen)
    requires
        seen_with(a, e, b),
    ensures
        forall|w: Seq<Came>| #[trigger] tallies(a, h, w) ==> tallies(b, h.push(e), w),
{
    reveal(tallies);
    lemma_sent_push(h, e);
    lemma_got_push(h, e);
    lemma_reads_push(h, e);
    lemma_pools_push(h, e);
    assert forall|w: Seq<Came>| #[trigger] tallies(a, h, w) implies tallies(b, h.push(e), w) by {
        if as_did(e) is Some {
            lemma_follows_both(a.acts, h, w, e);
        } else {
            lemma_follows_event(a.acts, h, w, e);
        }
    }
}

/// One ask of the socket by a server that held nothing: the operator's stop, if `t`, and the datagram that came, if one did.
pub proof fn lemma_tally_asked(a: Seen, h: Seq<Ev>, t: bool, x: Option<Came>, q: Ask)
    requires
        tallies(a, h, Seq::empty()),
    ensures
        x matches Some(x) ==> tallies(a.signalled(t).came(x).asked(q), h, seq![x]),
        x is None ==> tallies(a.signalled(t).asked(q), h, Seq::empty()),
{
    reveal(tallies);
    let none = Seq::<Came>::empty();
    if t {
        lemma_follows_told(a.acts, h, none);
    }
    if let Some(x) = x {
        lemma_follows_came(a.signalled(t).acts, h, x);
        assert(a.got.push(x) =~= got_of(h) + seq![x]);
    }
}

/// The datagrams `h` records sent from place `n` on.
pub open spec fn sent_from(h: Seq<Ev>, n: int) -> Seq<Went> {
    Seq::new((h.len() - n) as nat, |i: int| went(h[n + i]->Sent_to, h[n + i]->Sent_bytes, h[n + i]->Sent_ok))
}

/// A history that ends in datagrams sent, against acts that do.
proof fn lemma_follows_sent(m: Seq<Did>, h: Seq<Ev>, n: int, w: Seq<Came>)
    requires
        0 <= n <= h.len(),
        forall|i: int| n <= i < h.len() ==> #[trigger] h[i] is Sent,
    ensures
        sent_of(h) == sent_of(h.take(n)) + sent_from(h, n),
        follows(m, h.take(n), w) ==> follows(m + wents(sent_from(h, n)), h, w),
    decreases h.len() - n,
{
    if n == h.len() {
        assert(h.take(n) =~= h);
        assert(sent_of(h) + sent_from(h, n) =~= sent_of(h));
        assert(m + wents(sent_from(h, n)) =~= m);
    } else {
        let g = h.drop_last();
        let e = h.last();
        assert(e == h[h.len() - 1]);
        assert(g.take(n) =~= h.take(n));
        assert(g.push(e) =~= h);
        lemma_follows_sent(m, g, n, w);
        lemma_sent_push(g, e);
        let x = went(e->Sent_to, e->Sent_bytes, e->Sent_ok);
        assert(sent_from(h, n) =~= sent_from(g, n).push(x));
        assert(sent_of(h.take(n)) + sent_from(h, n) =~= (sent_of(h.take(n)) + sent_from(g, n)).push(x));
        assert(m + wents(sent_from(h, n)) =~= (m + wents(sent_from(g, n))).push(Did::Went(x)));
        if follows(m, h.take(n), w) {
            lemma_follows_both(m + wents(sent_from(g, n)), g, w, e);
        }
    }
}

/// The acts of `b`, which only sent since `a`, and a history that records what it sent.
proof fn lemma_order_sent(a: Seen, b: Seen, h0: Seq<Ev>, h1: Seq<Ev>)
    requires
        a.sent == sent_of(h0),
        b.sent == sent_of(h1),
        b.only_sent(a),
        h0.len() <= h1.len(),
        h1.take(h0.len() as int) == h0,
        forall|i: int| h0.len() <= i < h1.len() ==> #[trigger] h1[i] is Sent,
    ensures
        forall|w: Seq<Came>| follows(a.acts, h0, w) ==> #[trigger] follows(b.acts, h1, w),
{
    let n = h0.len() as int;
    lemma_follows_sent(a.acts, h1, n, Seq::empty());
    assert(b.sent.skip(a.sent.len() as int) =~= sent_from(h1, n));
    assert forall|w: Seq<Came>| follows(a.acts, h0, w) implies #[trigger] follows(b.acts, h1, w) by {
        lemma_follows_sent(a.acts, h1, n, w);
    }
}

/// Datagrams sent, all of them recorded.
pub proof fn lemma_tally_sent(a: Seen, b: Seen, h0: Seq<Ev>, h1: Seq<Ev>)
    requires
        a.sent == sent_of(h0) ==> b.sent == sent_of(h1),
        b.only_sent(a),
        h0.len() <= h1.len(),
        h1.take(h0.len() as int) == h0,
        forall|i: int| h0.len() <= i < h1.len() ==> #[trigger] h1[i] is Sent,
    ensures
        forall|w: Seq<Came>| #[trigger] tallies(a, h0, w) ==> tallies(b, h1, w),
{
    reveal(tallies);
    lemma_got_none(h1, h0.len() as int);
    lemma_seen_none(h1, h0.len() as int);
    if a.sent == sent_of(h0) {
        lemma_order_sent(a, b, h0, h1);
    }
}

/// The datagram that waited is in the history now, with what was sent for it.
pub proof fn lemma_tally_taken(a: Seen, b: Seen, h0: Seq<Ev>, h1: Seq<Ev>, now: u64, from: Addr, d: Seq<u8>)
    requires
        a.sent == sent_of(h0) ==> b.sent == sent_of(h1),
        b.only_sent(a),
        dispatch_hist(h0, Ev::Recv { now, from, bytes: d }, h1),
        tallies(a, h0, seq![came(from, d)]),
    ensures
        tallies(b, h1, Seq::empty()),
{
    let e = Ev::Recv { now, from, bytes: d };
    let n = h0.len() as int;
    let m = h0.push(e);
    reveal(tallies);
    assert forall|i: int| n + 1 <= i < h1.len() implies #[trigger] h1[i] is Sent by {
        assert(h1.last() == h1[i]);
    }
    lemma_seen_none(h1, n + 1);
    lemma_got_none(h1, n + 1);
    lemma_got_push(h0, e);
    lemma_reads_push(h0, e);
    lemma_pools_push(h0, e);
    assert(got_of(h0) + seq![came(from, d)] =~= got_of(h1) + Seq::<Came>::empty());
    lemma_sent_push(h0, e);
    lemma_follows_taken(a.acts, h0, e);
    assert(h1.take(n + 1) =~= m);
    lemma_order_sent(a, b, m, h1);
}

/// Events that are neither clock reads nor pools leave both as they are.
pub proof fn lemma_seen_none(h: Seq<Ev>, n: int)
    requires
        0 <= n <= h.len(),
        forall|i: int| n <= i < h.len() ==> !((#[trigger] h[i]) is Clock) && !(h[i] is Rand),
    ensures
        reads_of(h) == reads_of(h.take(n)),
        pools_of(h) == pools_of(h.take(n)),
    decreases h.len() - n,
{
    reveal(reads_of);
    reveal(pools_of);
    if n == h.len() {
        assert(h.take(n) =~= h);
    } else {
        assert(h.drop_last().take(n) =~= h.take(n));
        assert(h.last() == h[h.len() - 1]);
        lemma_seen_none(h.drop_last(), n);
    }
}

/// Events that send nothing leave `sent_of` as it is.
pub proof fn lemma_sent_none(h: Seq<Ev>, n: int)
    requires
        0 <= n <= h.len(),
        forall|i: int| n <= i < h.len() ==> !((#[trigger] h[i]) is Sent),
    ensures
        sent_of(h) == sent_of(h.take(n)),
    decreases h.len() - n,
{
    reveal(sent_of);
    if n == h.len() {
        assert(h.take(n) =~= h);
    } else {
        assert(h.drop_last().take(n) =~= h.take(n));
        assert(h.last() == h[h.len() - 1]);
        lemma_sent_none(h.drop_last(), n);
    }
}

/// Events that receive nothing leave `got_of` as it is.
pub proof fn lemma_got_none(h: Seq<Ev>, n: int)
    requires
        0 <= n <= h.len(),
        forall|i: int| n <= i < h.len() ==> !((#[trigger] h[i]) is Recv),
    ensures
        got_of(h) == got_of(h.take(n)),
    decreases h.len() - n,
{
    reveal(got_of);
    if n == h.len() {
        assert(h.take(n) =~= h);
    } else {
        assert(h.drop_last().take(n) =~= h.take(n));
        assert(h.last() == h[h.len() - 1]);
        lemma_got_none(h.drop_last(), n);
    }
}

/// A history without a datagram.
pub proof fn lemma_no_dgrams(h: Seq<Ev>)
    requires
        forall|i: int| 0 <= i < h.len() ==> !((#[trigger] h[i]) is Sent) && !(h[i] is Recv),
    ensures
        sent_of(h) == Seq::<Went>::empty(),
        got_of(h) == Seq::<Came>::empty(),
{
    reveal(sent_of);
    reveal(got_of);
    lemma_sent_none(h, 0);
    lemma_got_none(h, 0);
    assert(h.take(0) =~= Seq::<Ev>::empty());
}

/// Boot's history: one pool drawn.
pub proof fn lemma_tally_boot(a: Ev, b: Ev, p: Seq<u8>)
    requires
        a is Start && b is DfRequested,
    ensures
        tallies(Seen::none().drew(p), seq![a, b, Ev::Rand { bytes: p }], Seq::empty()),
{
    let h = seq![a, b, Ev::Rand { bytes: p }];
    let e = Seq::<Ev>::empty();
    lemma_no_dgrams(h);
    assert(h =~= e.push(a).push(b).push(Ev::Rand { bytes: p }));
    lemma_reads_push(e, a);
    lemma_reads_push(e.push(a), b);
    lemma_reads_push(e.push(a).push(b), Ev::Rand { bytes: p });
    lemma_pools_push(e, a);
    lemma_pools_push(e.push(a), b);
    lemma_pools_push(e.push(a).push(b), Ev::Rand { bytes: p });
    reveal(tallies);
    reveal(reads_of);
    reveal(pools_of);
    assert(Seq::<Came>::empty() + Seq::<Came>::empty() =~= Seq::<Came>::empty());
    let none = Seq::<Did>::empty();
    assert(follows(none, e, Seq::empty())) by {
        reveal(follows);
    }
    lemma_follows_event(none, e, Seq::empty(), a);
    lemma_follows_event(none, e.push(a), Seq::empty(), b);
    lemma_follows_both(none, e.push(a).push(b), Seq::empty(), Ev::Rand { bytes: p });
}

/// A call that is none of a turn's: no datagram, clock read, wait or draw.
pub open spec fn still(c: Call) -> bool {
    !(c is Send) && !(c is Recv) && !(c is Clock) && !(c is Wait) && !(c is Random)
}

/// Calls of start-up alone.
pub proof fn lemma_no_wire(l: Seq<Call>, sig: i32)
    requires
        forall|i: int| 0 <= i < l.len() ==> #[trigger] still(l[i]),
    ensures
        seen_by(l, sig) == Seen::none(),
    decreases l.len(),
{
    reveal(sends);
    reveal(gets);
    reveal(reads);
    reveal(pools);
    reveal(asks);
    lemma_acts_still(l, sig);
    if l.len() > 0 {
        assert(l.last() == l[l.len() - 1]);
        assert forall|i: int| 0 <= i < l.drop_last().len() implies #[trigger] still(l.drop_last()[i]) by {
            assert(l.drop_last()[i] == l[i]);
        }
        assert(still(l[l.len() - 1]));
        assert(!drawn(l));
        lemma_no_wire(l.drop_last(), sig);
    }
}

} // verus!
