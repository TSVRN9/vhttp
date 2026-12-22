//! What moves a path's history (`api_spec::path_run`), op by op: a datagram received (`paths_heard`), a timeout
//! (`PathWhy::Timer`), a datagram sent (`paths_sent`). Each event an op adds has its cause in what the op was given or
//! gave, and no other op adds one. With `path_ran` these are RFC 9000 §8 and §9 over the connection's whole life.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amp::{recv_sum, AmpEv};
#[cfg(verus_keep_ghost)]
use crate::conn::{rx_frame, RxCx, RxRecEv};
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::path::{kept, Paths};
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;

verus! {

/// Path `q`'s history; empty before the connection has the path.
pub open spec fn tr(p: Paths, q: PathId) -> Seq<AmpEv> {
    if p.ever(q) {
        p.amp_trace(q)
    } else {
        Seq::empty()
    }
}

/// `b` goes on from `a`.
pub open spec fn tr_grew(a: Seq<AmpEv>, b: Seq<AmpEv>) -> bool {
    a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

/// Nothing happened to any path.
#[verifier::opaque]
pub open spec fn tr_same(a: Paths, b: Paths) -> bool {
    &&& forall|q: PathId| #[trigger] b.ever(q) == a.ever(q)
    &&& forall|q: PathId| #[trigger] tr(b, q) == tr(a, q)
}

pub broadcast proof fn lemma_tr_refl(a: Paths)
    ensures
        #[trigger] tr_same(a, a),
{
    reveal(tr_same);
}

pub proof fn lemma_tr_trans(a: Paths, b: Paths, c: Paths)
    requires
        tr_same(a, b),
        tr_same(b, c),
    ensures
        tr_same(a, c),
{
    reveal(tr_same);
    assert forall|q: PathId| #[trigger] c.ever(q) == a.ever(q) by {
        assert(b.ever(q) == a.ever(q));
    }
    assert forall|q: PathId| #[trigger] tr(c, q) == tr(a, q) by {
        assert(tr(b, q) == tr(a, q));
    }
}

/// An edit of path `id` that leaves its trace alone.
pub proof fn lemma_tr_edit(a: Paths, b: Paths, id: PathId)
    requires
        kept(a, b, id),
        b.amp_trace(id) == a.amp_trace(id),
    ensures
        tr_same(a, b),
{
    reveal(tr_same);
    assert forall|q: PathId| #[trigger] tr(b, q) == tr(a, q) by {
        if q != id {
            assert(b.path(q) == a.path(q));
        }
    }
}

/// Only what is not a path's moved (the active path).
pub proof fn lemma_tr_table(a: Paths, b: Paths)
    requires
        b.ids() == a.ids(),
        b.retired_spec() == a.retired_spec(),
        forall|q: PathId| #[trigger] b.path(q) == a.path(q),
    ensures
        tr_same(a, b),
{
    reveal(tr_same);
    assert forall|q: PathId| #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.path(q) == a.path(q));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
//# frame so that it can associate the peer's response with the
//# corresponding PATH_CHALLENGE.
/// `d` is one of the four challenge draws of the call's random bytes.
pub open spec fn drawn(rand: Seq<u8>, d: [u8; 8]) -> bool {
    exists|i: int| 0 <= i < 4 && d@ == #[trigger] rand.subrange(96 + 8 * i, 104 + 8 * i)
}

/// What an op's step on the paths answers to.
pub enum PathWhy {
    /// A packet processed: it may start validations.
    Packet,
    /// A PATH_RESPONSE with this data.
    Response([u8; 8]),
    /// The timer, this being the PTO.
    Timer(u64),
}

/// Event `e` of a step at `now`, for the reason `w`.
pub open spec fn why_ok(w: PathWhy, e: AmpEv, now: u64, rand: Seq<u8>) -> bool {
    match e {
        AmpEv::Started { data, now: t } => t == now && drawn(rand, data) && !(w is Timer),
        AmpEv::Answered(x) => w == PathWhy::Response(x),
        AmpEv::Expired { now: t, pto_us } => t == now && w == PathWhy::Timer(pto_us),
        _ => false,
    }
}

/// From `a` to `b` no path came or went, and each event is `w`'s.
#[verifier::opaque]
pub open spec fn paths_step(a: Paths, b: Paths, w: PathWhy, now: u64, rand: Seq<u8>) -> bool {
    &&& forall|q: PathId| #[trigger] b.ever(q) == a.ever(q)
    &&& forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q))
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> why_ok(w, #[trigger] tr(b, q)[n], now, rand)
}

pub proof fn lemma_step_same(a: Paths, b: Paths, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        tr_same(a, b),
    ensures
        paths_step(a, b, w, now, rand),
{
    reveal(paths_step);
    reveal(tr_same);
}

/// One event `e` on `id`.
pub proof fn lemma_step_one(a: Paths, b: Paths, id: PathId, e: AmpEv, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        a.has(id),
        kept(a, b, id),
        b.amp_trace(id) == a.amp_trace(id).push(e),
        why_ok(w, e, now, rand),
    ensures
        paths_step(a, b, w, now, rand),
{
    reveal(paths_step);
    assert forall|q: PathId| q != id implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.path(q) == a.path(q));
    }
}

pub proof fn lemma_step_trans(a: Paths, b: Paths, c: Paths, w1: PathWhy, w2: PathWhy, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        paths_step(a, b, w1, now, rand),
        paths_step(b, c, w2, now, rand),
        w1 == w || w1 is Packet && !(w is Timer),
        w2 == w || w2 is Packet && !(w is Timer),
    ensures
        paths_step(a, c, w, now, rand),
{
    reveal(paths_step);
    assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(c, q)) by {
        assert(tr_grew(tr(a, q), tr(b, q)));
        assert(tr_grew(tr(b, q), tr(c, q)));
        assert forall|i: int| 0 <= i < tr(a, q).len() implies #[trigger] tr(c, q)[i] == tr(a, q)[i] by {
            assert(tr(b, q)[i] == tr(a, q)[i]);
        }
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() implies why_ok(w, #[trigger] tr(c, q)[n], now, rand) by {
        assert(tr_grew(tr(b, q), tr(c, q)));
        if n < tr(b, q).len() {
            assert(tr(c, q)[n] == tr(b, q)[n]);
        }
    }
    assert forall|q: PathId| #[trigger] c.ever(q) == a.ever(q) by {
        assert(b.ever(q) == a.ever(q));
    }
}

// ---- A datagram received.

/// The data of the PATH_CHALLENGEs that arrived, in order.
pub open spec fn chals(t: Seq<AmpEv>) -> Seq<Seq<u8>>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        match t.last() {
            AmpEv::Challenged(x) => chals(t.drop_last()).push(x@),
            _ => chals(t.drop_last()),
        }
    }
}

/// The data of the PATH_CHALLENGE frames among the events `evs`.
pub open spec fn ev_chals(evs: Seq<RxRecEv>, packets: Seq<SpecPlain>) -> Seq<Seq<u8>>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        match evs.last() {
            RxRecEv::Challenge(i, j) => match rx_frame(packets, i, j) {
                Some(SpecFrame::PathChallenge(x)) => ev_chals(evs.drop_last(), packets).push(x),
                _ => ev_chals(evs.drop_last(), packets),
            },
            _ => ev_chals(evs.drop_last(), packets),
        }
    }
}

/// Event `e` of path `q` has its cause in the datagram `cx`, whose packets' work was `evs`; `hs` is the handshake's path.
pub open spec fn path_ev_ok(e: AmpEv, q: PathId, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx) -> bool {
    match e {
        AmpEv::Recv(n) => q == cx.path && n == cx.len,
        // Which frame, `paths_heard` says.
        AmpEv::Challenged(_) => q == cx.path,
        AmpEv::Answered(x) => exists|i: nat, j: nat| #[trigger] rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@)),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
        //# Once an
        //# endpoint has successfully processed a Handshake packet from the peer,
        //# it can consider the peer address to have been validated.
        AmpEv::Validated => q == hs && exists|i: nat| #[trigger] evs.contains(RxRecEv::Burst(i)) && i < cx.packets.len()
            && cx.packets[i as int].kind is Handshake,
        AmpEv::Started { data, now } => now == cx.now && drawn(cx.rand, data),
        AmpEv::Sent(_) | AmpEv::Echoed(_) | AmpEv::Asked { .. } | AmpEv::Expired { .. } => false,
    }
}

/// The paths' step over the datagram `cx`, `evs` its packets' work. Each event has its cause there; the challenges that
/// arrived are those of the PATH_CHALLENGE frames processed, each once, in order; and the datagram's bytes count once,
/// for its own path (`first`: its count is part of the step; else only a path new to the connection counts it).
#[verifier::opaque]
pub open spec fn paths_heard(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool) -> bool {
    &&& forall|q: PathId| #[trigger] a.ever(q) ==> b.ever(q)
    &&& forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q))
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> path_ev_ok(#[trigger] tr(b, q)[n], q, evs, hs, cx)
    &&& chals(tr(b, cx.path)) == chals(tr(a, cx.path)) + ev_chals(evs, cx.packets)
    &&& forall|q: PathId| recv_sum(#[trigger] tr(b, q)) <= recv_sum(tr(a, q)) + if q == cx.path && (first || !a.ever(q)) {
        cx.len
    } else {
        0
    }
}

pub proof fn lemma_ev_chals_cat(e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, packets: Seq<SpecPlain>)
    ensures
        ev_chals(e1 + e2, packets) == ev_chals(e1, packets) + ev_chals(e2, packets),
    decreases e2.len(),
{
    if e2.len() == 0 {
        assert(e1 + e2 =~= e1);
        assert(ev_chals(e1, packets) + ev_chals(e2, packets) =~= ev_chals(e1, packets));
    } else {
        let e = e1 + e2;
        assert(e.drop_last() =~= e1 + e2.drop_last());
        assert(e.last() == e2.last());
        lemma_ev_chals_cat(e1, e2.drop_last(), packets);
        let (x, y) = (ev_chals(e1, packets), ev_chals(e2.drop_last(), packets));
        assert forall|d: Seq<u8>| (x + y).push(d) == x + #[trigger] y.push(d) by {
            assert((x + y).push(d) =~= x + y.push(d));
        }
    }
}

/// Events that are no PATH_CHALLENGE's hold none.
pub proof fn lemma_ev_chals_none(evs: Seq<RxRecEv>, packets: Seq<SpecPlain>)
    requires
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Challenge),
    ensures
        ev_chals(evs, packets) == Seq::<Seq<u8>>::empty(),
    decreases evs.len(),
{
    if evs.len() > 0 {
        assert(!(evs[evs.len() - 1] is Challenge));
        assert forall|x: int| 0 <= x < evs.drop_last().len() implies !(#[trigger] evs.drop_last()[x] is Challenge) by {
            assert(evs[x] == evs.drop_last()[x]);
        }
        lemma_ev_chals_none(evs.drop_last(), packets);
    }
}

/// A trace that goes on with neither a challenge nor a datagram received counts as many of both.
proof fn lemma_grew_quiet(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        tr_grew(a, b),
        forall|n: int| a.len() <= n < b.len() ==> !(#[trigger] b[n] is Challenged) && !(b[n] is Recv),
    ensures
        chals(b) == chals(a),
        recv_sum(b) == recv_sum(a),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        assert(!(b[b.len() - 1] is Challenged));
        let d = b.drop_last();
        assert forall|n: int| a.len() <= n < d.len() implies !(#[trigger] d[n] is Challenged) && !(d[n] is Recv) by {
            assert(b[n] == d[n]);
        }
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] d[i] == a[i] by {
            assert(b[i] == a[i]);
        }
        lemma_grew_quiet(a, d);
    }
}

pub proof fn lemma_heard_same(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool)
    requires
        tr_same(a, b),
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Challenge),
    ensures
        paths_heard(a, b, evs, hs, cx, first),
{
    reveal(paths_heard);
    reveal(tr_same);
    lemma_ev_chals_none(evs, cx.packets);
    assert(chals(tr(a, cx.path)) + Seq::<Seq<u8>>::empty() =~= chals(tr(a, cx.path)));
}

/// A step for a packet (`paths_step`) is the datagram's; for a PATH_RESPONSE, if it is one of its frames.
pub proof fn lemma_heard_step(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, w: PathWhy, i: nat, j: nat)
    requires
        paths_step(a, b, w, cx.now, cx.rand),
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Challenge),
        w is Packet || (w matches PathWhy::Response(x) && rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@))),
    ensures
        paths_heard(a, b, evs, hs, cx, false),
{
    reveal(paths_step);
    reveal(paths_heard);
    lemma_ev_chals_none(evs, cx.packets);
    assert forall|q: PathId| #![trigger tr(b, q)] chals(tr(b, q)) == chals(tr(a, q)) && recv_sum(tr(b, q)) == recv_sum(tr(a, q)) by {
        assert forall|n: int| tr(a, q).len() <= n < tr(b, q).len() implies !(#[trigger] tr(b, q)[n] is Challenged) && !(tr(b, q)[n] is Recv) by {
            assert(why_ok(w, tr(b, q)[n], cx.now, cx.rand));
        }
        lemma_grew_quiet(tr(a, q), tr(b, q));
    }
    assert(chals(tr(b, cx.path)) == chals(tr(a, cx.path)));
    assert(chals(tr(a, cx.path)) + Seq::<Seq<u8>>::empty() =~= chals(tr(a, cx.path)));
}

/// One event `e` on `id`, with the packets' work `evs`.
pub proof fn lemma_heard_one(a: Paths, b: Paths, id: PathId, e: AmpEv, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool)
    requires
        tr(b, id) == tr(a, id).push(e),
        b.ever(id),
        forall|q: PathId| q != id ==> #[trigger] b.ever(q) == a.ever(q),
        forall|q: PathId| q != id ==> #[trigger] b.path(q) == a.path(q),
        path_ev_ok(e, id, evs, hs, cx),
        e is Recv ==> first || !a.ever(id),
        ev_chals(evs, cx.packets) == if e is Challenged {
            seq![e->Challenged_0@]
        } else {
            Seq::empty()
        },
    ensures
        paths_heard(a, b, evs, hs, cx, first),
{
    reveal(paths_heard);
    let (t, u) = (tr(a, id), tr(b, id));
    assert forall|q: PathId| q != id implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.path(q) == a.path(q));
    }
    assert(u.drop_last() =~= t);
    assert(chals(t) + Seq::<Seq<u8>>::empty() =~= chals(t));
    if let AmpEv::Challenged(x) = e {
        assert(chals(t) + seq![x@] =~= chals(t).push(x@));
    }
    assert(chals(u) == chals(t) + ev_chals(evs, cx.packets) || id != cx.path);
    assert(recv_sum(u) == recv_sum(t) + if e is Recv { e->Recv_0 } else { 0 });
}

pub proof fn lemma_heard_cat(a: Paths, b: Paths, c: Paths, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool)
    requires
        paths_heard(a, b, e1, hs, cx, first),
        paths_heard(b, c, e2, hs, cx, false),
        first ==> a.ever(cx.path) || !b.ever(cx.path),
    ensures
        paths_heard(a, c, e1 + e2, hs, cx, first),
{
    reveal(paths_heard);
    let e = e1 + e2;
    crate::conn::lemma_contains_cat(e1, e2);
    lemma_ev_chals_cat(e1, e2, cx.packets);
    assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(c, q)) by {
        assert(tr_grew(tr(a, q), tr(b, q)));
        assert(tr_grew(tr(b, q), tr(c, q)));
        assert forall|i: int| 0 <= i < tr(a, q).len() implies #[trigger] tr(c, q)[i] == tr(a, q)[i] by {
            assert(tr(b, q)[i] == tr(a, q)[i]);
        }
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() implies path_ev_ok(#[trigger] tr(c, q)[n], q, e, hs, cx) by {
        assert(tr_grew(tr(b, q), tr(c, q)));
        let v = tr(c, q)[n];
        if n < tr(b, q).len() {
            assert(v == tr(b, q)[n]);
            assert(path_ev_ok(tr(b, q)[n], q, e1, hs, cx));
            if v is Validated {
                let i = choose|i: nat| #[trigger] e1.contains(RxRecEv::Burst(i)) && i < cx.packets.len() && cx.packets[i as int].kind is Handshake;
                assert(e.contains(RxRecEv::Burst(i)));
            }
        } else {
            assert(path_ev_ok(v, q, e2, hs, cx));
            if v is Validated {
                let i = choose|i: nat| #[trigger] e2.contains(RxRecEv::Burst(i)) && i < cx.packets.len() && cx.packets[i as int].kind is Handshake;
                assert(e.contains(RxRecEv::Burst(i)));
            }
        }
    }
    let (x, y, z) = (chals(tr(a, cx.path)), ev_chals(e1, cx.packets), ev_chals(e2, cx.packets));
    assert(x + y + z =~= x + (y + z));
    assert forall|q: PathId| recv_sum(#[trigger] tr(c, q)) <= recv_sum(tr(a, q)) + if q == cx.path && (first || !a.ever(q)) {
        cx.len
    } else {
        0
    } by {
        assert(recv_sum(tr(b, q)) <= recv_sum(tr(a, q)) + if q == cx.path && (first || !a.ever(q)) { cx.len } else { 0 });
        if q == cx.path && !b.ever(q) {
            assert(!a.ever(q));
        }
    }
}

/// The step read with more of the packets' work, which holds no challenge.
pub proof fn lemma_heard_more(a: Paths, b: Paths, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool)
    requires
        paths_heard(a, b, e1, hs, cx, first),
        forall|x: int| 0 <= x < e2.len() ==> !(#[trigger] e2[x] is Challenge),
        first ==> a.ever(cx.path) || !b.ever(cx.path),
    ensures
        paths_heard(a, b, e1 + e2, hs, cx, first),
{
    lemma_tr_refl(b);
    lemma_heard_same(b, b, e2, hs, cx, false);
    lemma_heard_cat(a, b, b, e1, e2, hs, cx, first);
}

/// One event `e` more on `id`, caused by the work already counted.
pub proof fn lemma_heard_then(a: Paths, b: Paths, c: Paths, id: PathId, e: AmpEv, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool)
    requires
        paths_heard(a, b, evs, hs, cx, first),
        b.ever(id),
        c.ever(id),
        c.amp_trace(id) == b.amp_trace(id).push(e),
        forall|q: PathId| #[trigger] c.ever(q) == b.ever(q),
        forall|q: PathId| q != id ==> #[trigger] c.path(q) == b.path(q),
        path_ev_ok(e, id, evs, hs, cx),
        !(e is Recv) && !(e is Challenged),
    ensures
        paths_heard(a, c, evs, hs, cx, first),
{
    reveal(paths_heard);
    let (t, u) = (tr(b, id), tr(c, id));
    assert(u.drop_last() =~= t);
    assert forall|q: PathId| q != id implies #[trigger] tr(c, q) == tr(b, q) by {
        assert(c.path(q) == b.path(q));
    }
    assert(tr_grew(tr(a, id), t));
    assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(c, q)) by {
        assert(tr_grew(tr(a, q), tr(b, q)));
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() implies path_ev_ok(#[trigger] tr(c, q)[n], q, evs, hs, cx) by {
        if n < tr(b, q).len() {
            assert(tr(c, q)[n] == tr(b, q)[n]);
        }
    }
    assert forall|q: PathId| recv_sum(#[trigger] tr(c, q)) == recv_sum(tr(b, q)) by {}
}

// ---- A datagram sent.

/// The data of the responses sent.
pub open spec fn echoes(t: Seq<AmpEv>) -> Seq<Seq<u8>>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        match t.last() {
            AmpEv::Echoed(x) => echoes(t.drop_last()).push(x@),
            _ => echoes(t.drop_last()),
        }
    }
}

/// The data of the challenges sent.
pub open spec fn asks(t: Seq<AmpEv>) -> Seq<Seq<u8>>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        match t.last() {
            AmpEv::Asked { data, .. } => asks(t.drop_last()).push(data@),
            _ => asks(t.drop_last()),
        }
    }
}

} // verus!
