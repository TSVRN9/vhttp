//! The history against the system calls: the datagrams a history records received and sent (`got_of`, `sent_of`) and the
//! ones the calls gave and took (`gets`, `sends`), each in order. `Io` carries both through the turns (`carried`), so what
//! the theorem says of the history it says of the kernel's calls.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::sockaddr::*;
#[allow(unused_imports)]
use crate::sys::Call;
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

pub broadcast group group_wire {
    lemma_sent_push,
    lemma_got_push,
    lemma_sends_push,
    lemma_gets_push,
}

/// `sent` and `got` are what the history `h` lists, with `w` received since and not yet in it.
#[verifier::opaque]
pub open spec fn tallies(sent: Seq<Went>, got: Seq<Came>, h: Seq<Ev>, w: Seq<Came>) -> bool {
    &&& sent == sent_of(h)
    &&& got == got_of(h) + w
}

/// Two events that are no datagrams.
pub proof fn lemma_tally_quiet(h: Seq<Ev>, a: Ev, b: Ev)
    requires
        !(a is Sent) && !(a is Recv) && !(b is Sent) && !(b is Recv),
    ensures
        forall|s: Seq<Went>, g: Seq<Came>, w: Seq<Came>| #[trigger]
            tallies(s, g, h, w) ==> tallies(s, g, h.push(a).push(b), w),
{
    reveal(tallies);
    lemma_sent_push(h, a);
    lemma_sent_push(h.push(a), b);
    lemma_got_push(h, a);
    lemma_got_push(h.push(a), b);
}

pub proof fn lemma_tally_quiet_one(h: Seq<Ev>, a: Ev)
    requires
        !(a is Sent) && !(a is Recv),
    ensures
        forall|s: Seq<Went>, g: Seq<Came>, w: Seq<Came>| #[trigger]
            tallies(s, g, h, w) ==> tallies(s, g, h.push(a), w),
{
    reveal(tallies);
    lemma_sent_push(h, a);
    lemma_got_push(h, a);
}

/// Datagrams sent, all of them recorded.
pub proof fn lemma_tally_sent(s0: Seq<Went>, s1: Seq<Went>, h0: Seq<Ev>, h1: Seq<Ev>)
    requires
        s0 == sent_of(h0) ==> s1 == sent_of(h1),
        h0.len() <= h1.len(),
        h1.take(h0.len() as int) == h0,
        forall|i: int| h0.len() <= i < h1.len() ==> #[trigger] h1[i] is Sent,
    ensures
        forall|g: Seq<Came>, w: Seq<Came>| #[trigger] tallies(s0, g, h0, w) ==> tallies(s1, g, h1, w),
{
    reveal(tallies);
    lemma_got_none(h1, h0.len() as int);
}

/// The datagram that waited is in the history now, with what was sent for it.
pub proof fn lemma_tally_taken(s0: Seq<Went>, s1: Seq<Went>, g: Seq<Came>, h0: Seq<Ev>, h1: Seq<Ev>, x: Came)
    requires
        s0 == sent_of(h0) ==> s1 == sent_of(h1),
        got_of(h1) == got_of(h0).push(x),
        tallies(s0, g, h0, seq![x]),
    ensures
        tallies(s1, g, h1, Seq::empty()),
{
    reveal(tallies);
    assert(got_of(h0) + seq![x] =~= got_of(h1) + Seq::<Came>::empty());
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
        tallies(Seq::empty(), Seq::empty(), h, Seq::empty()),
{
    reveal(tallies);
    reveal(sent_of);
    reveal(got_of);
    lemma_sent_none(h, 0);
    lemma_got_none(h, 0);
    assert(h.take(0) =~= Seq::<Ev>::empty());
}

/// Calls among which there is no datagram.
pub proof fn lemma_no_wire(l: Seq<Call>)
    requires
        forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is Send) && !(l[i] is Recv),
    ensures
        sends(l) == Seq::<Went>::empty(),
        gets(l) == Seq::<Came>::empty(),
    decreases l.len(),
{
    reveal(sends);
    reveal(gets);
    if l.len() > 0 {
        assert(l.last() == l[l.len() - 1]);
        assert forall|i: int| 0 <= i < l.drop_last().len() implies !((#[trigger] l.drop_last()[i]) is Send) && !(
        l.drop_last()[i] is Recv) by {
            assert(l.drop_last()[i] == l[i]);
        }
        lemma_no_wire(l.drop_last());
    }
}

} // verus!
