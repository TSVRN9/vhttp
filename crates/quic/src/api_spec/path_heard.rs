//! What moves a path's history (`api_spec::path_run`), op by op: a datagram received (`paths_heard`), a timeout
//! (`PathWhy::Timer`), a datagram sent (`paths_sent`). Each event an op adds has its cause in what the op was given or
//! gave, and no other op adds one. With `path_ran` these are RFC 9000 §8 and §9 over the connection's whole life.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amp::{recv_sum, AmpEv};
#[cfg(verus_keep_ghost)]
use super::conn_paths::path_unprobed;
#[cfg(verus_keep_ghost)]
use super::path_run::{val_run, PathVal};
#[cfg(verus_keep_ghost)]
use super::path_met::started_free;
#[cfg(verus_keep_ghost)]
use crate::conn::{rx_frame, RxCx, RxRecEv};
#[cfg(verus_keep_ghost)]
use crate::conn::{path_frames_of, sent_entries};
#[cfg(verus_keep_ghost)]
use crate::datagram::{out_datagram_len, PathId, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::path::{kept, recent, sent_elsewhere, Paths, SpecPath};
#[cfg(verus_keep_ghost)]
use super::chals_by::asked_data;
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

/// RFC 9000 §14.2: from `a` to `b` nothing was sent, and a path that showed it takes 1200 bytes still has.
pub open spec fn sizes_kept(a: Paths, b: Paths) -> bool {
    forall|q: PathId| a.has(q) && #[trigger] b.has(q) ==> crate::conn::size_kept(a.path(q), b.path(q))
}

/// ... of any stretch of the histories that has no send (`why_ok`).
pub proof fn lemma_sizes_traced(a: Paths, b: Paths)
    requires
        a.wf(),
        b.wf(),
        forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q)),
        forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> !(#[trigger] tr(b, q)[n] is Asked),
    ensures
        sizes_kept(a, b),
{
    assert forall|q: PathId| a.has(q) && #[trigger] b.has(q) implies crate::conn::size_kept(a.path(q), b.path(q)) by {
        a.lemma_wf();
        b.lemma_wf();
        assert(a.ever(q) && b.ever(q));
        assert(tr(a, q) == a.path(q).amp_trace && tr(b, q) == b.path(q).amp_trace);
        assert(crate::path::path_ok(a.path(q)) && crate::path::path_ok(b.path(q)));
        assert(tr_grew(tr(a, q), tr(b, q)));
        super::path_run::lemma_sizes_grew(a.path(q), b.path(q));
    }
}

/// No path of `b` has sent data among its newest that it had not in `a`, where `a` held it: from `a` to `b` no
/// challenge was sent.
pub open spec fn claims_kept(a: Paths, b: Paths) -> bool {
    forall|q: PathId, d: [u8; 8]| b.has(q) && #[trigger] recent(b.path(q), d) ==> a.has(q) && recent(a.path(q), d)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
//# frame so that it can associate the peer's response with the
//# corresponding PATH_CHALLENGE.
/// Each answer that a history gained from `a` to `b` has data that no other path had sent among its newest (`sole_taker`).
pub open spec fn answers_alone(a: Paths, b: Paths) -> bool {
    forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && (#[trigger] tr(b, q)[n]) is Answered
        ==> !crate::path::sent_elsewhere(b, q, tr(b, q)[n]->Answered_0)
}

/// Two stretches in which the answers were alone, the second sending nothing.
pub proof fn lemma_alone_cat(a: Paths, b: Paths, c: Paths)
    requires
        answers_alone(a, b),
        answers_alone(b, c),
        claims_kept(b, c),
        forall|r: PathId| tr_grew(tr(b, r), #[trigger] tr(c, r)),
    ensures
        answers_alone(a, c),
{
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() && (#[trigger] tr(c, q)[n]) is Answered implies !sent_elsewhere(c, q,
        tr(c, q)[n]->Answered_0) by {
        assert(tr_grew(tr(b, q), tr(c, q)));
        if n < tr(b, q).len() {
            assert(tr(c, q)[n] == tr(b, q)[n]);
            let d = tr(c, q)[n]->Answered_0;
            if sent_elsewhere(c, q, d) {
                let r = choose|r: PathId| r != q && #[trigger] c.has(r) && recent(c.path(r), d);
                assert(b.has(r));
                assert(sent_elsewhere(b, q, d));
            }
        }
    }
}

/// Tables whose paths gained no challenge sent keep the claims: what a path sent is its history's.
pub proof fn lemma_traced_claims(a: Paths, b: Paths)
    requires
        a.wf(),
        b.wf(),
        forall|q: PathId| #[trigger] b.has(q) ==> asked_data(b.amp_trace(q)).len() == 0 || a.has(q) && asked_data(b.amp_trace(q)) == asked_data(a.amp_trace(q)),
    ensures
        claims_kept(a, b),
{
    a.lemma_wf();
    b.lemma_wf();
    assert forall|q: PathId, d: [u8; 8]| b.has(q) && #[trigger] recent(b.path(q), d) implies a.has(q) && recent(a.path(q), d) by {
        assert(crate::path::path_ok(b.path(q)));
        crate::path::lemma_recent_sent(b.path(q), d);
        assert(b.amp_trace(q) == b.path(q).amp_trace);
        assert(a.has(q) && asked_data(b.amp_trace(q)) == asked_data(a.amp_trace(q)));
        assert(crate::path::path_ok(a.path(q)));
        assert(a.amp_trace(q) == a.path(q).amp_trace);
        crate::path::lemma_recent_sent(a.path(q), d);
    }
}

/// An event that is no challenge sent adds none.
pub proof fn lemma_asked_skip(t: Seq<AmpEv>, e: AmpEv)
    requires
        !(e is Asked),
    ensures
        asked_data(t.push(e)) == asked_data(t),
{
    assert(t.push(e).drop_last() =~= t);
    assert(asked_data(t) + Seq::<Seq<u8>>::empty() =~= asked_data(t));
}

/// One event that is no challenge sent, on a path held before or with none sent yet, keeps the claims.
pub proof fn lemma_one_claims(a: Paths, b: Paths, id: PathId, e: AmpEv)
    requires
        a.wf(),
        b.wf(),
        !(e is Asked),
        b.amp_trace(id) == a.amp_trace(id).push(e),
        a.has(id) || asked_data(a.amp_trace(id)).len() == 0,
        forall|q: PathId| q != id && #[trigger] b.has(q) ==> a.has(q) && b.path(q) == a.path(q),
    ensures
        claims_kept(a, b),
{
    lemma_asked_skip(a.amp_trace(id), e);
    assert forall|q: PathId| #[trigger] b.has(q) implies asked_data(b.amp_trace(q)).len() == 0 || a.has(q) && asked_data(b.amp_trace(q)) == asked_data(
        a.amp_trace(q)) by {
        if q != id {
            assert(b.path(q) == a.path(q));
        }
    }
    lemma_traced_claims(a, b);
}

/// An edit of path `id` that sent nothing keeps the claims.
pub proof fn lemma_edit_claims(a: Paths, b: Paths, id: PathId)
    requires
        a.wf(),
        b.wf(),
        kept(a, b, id),
        asked_data(b.amp_trace(id)) == asked_data(a.amp_trace(id)),
    ensures
        claims_kept(a, b),
{
    assert forall|q: PathId| #[trigger] b.has(q) implies asked_data(b.amp_trace(q)).len() == 0 || a.has(q) && asked_data(b.amp_trace(q)) == asked_data(
        a.amp_trace(q)) by {
        assert(b.ids() == a.ids());
        if q != id {
            assert(b.path(q) == a.path(q));
        }
    }
    lemma_traced_claims(a, b);
}

/// Nothing happened to any path.
#[verifier::opaque]
pub open spec fn tr_same(a: Paths, b: Paths) -> bool {
    &&& claims_kept(a, b)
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
        a.wf(),
        b.wf(),
    ensures
        tr_same(a, b),
{
    reveal(tr_same);
    lemma_edit_claims(a, b, id);
    assert forall|q: PathId| #[trigger] tr(b, q) == tr(a, q) by {
        if q != id {
            assert(b.path(q) == a.path(q));
        }
    }
}

/// The peer used our ID `x` on `path`, and nothing else happened to any path.
#[verifier::opaque]
pub open spec fn used_on(a: Paths, b: Paths, path: PathId, x: Seq<u8>) -> bool {
    &&& claims_kept(a, b)
    &&& forall|q: PathId| #[trigger] b.ever(q) == a.ever(q)
    &&& forall|q: PathId| #[trigger] tr(b, q) == if q == path { tr(a, q).push(AmpEv::Used(x)) } else { tr(a, q) }
}

/// The edit of `path` that records the ID, then one that leaves every history alone.
pub proof fn lemma_used_then(a: Paths, b: Paths, c: Paths, path: PathId, x: Seq<u8>)
    requires
        a.has(path),
        kept(a, b, path),
        b.amp_trace(path) == a.amp_trace(path).push(AmpEv::Used(x)),
        a.wf(),
        b.wf(),
        tr_same(b, c),
    ensures
        used_on(a, c, path, x),
{
    reveal(tr_same);
    reveal(used_on);
    lemma_asked_skip(a.amp_trace(path), AmpEv::Used(x));
    lemma_edit_claims(a, b, path);
    assert forall|q: PathId| #[trigger] c.ever(q) == a.ever(q) by {
        assert(b.ever(q) == a.ever(q));
    }
    assert forall|q: PathId| #[trigger] tr(c, q) == if q == path { tr(a, q).push(AmpEv::Used(x)) } else { tr(a, q) } by {
        assert(tr(c, q) == tr(b, q));
        if q != path {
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
    assert forall|q: PathId, d: [u8; 8]| b.has(q) && #[trigger] recent(b.path(q), d) implies a.has(q) && recent(a.path(q), d) by {
        assert(b.path(q) == a.path(q));
    }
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
        // (the timer's challenge is held to its draw by `conn_paths::conn_timer_chals`, which the timer's step gives)
        AmpEv::Started { data, now: t } => t == now && (w is Timer || drawn(rand, data)),
        AmpEv::Answered(x) => w == PathWhy::Response(x),
        AmpEv::Expired { now: t, pto_us } => t == now && w == PathWhy::Timer(pto_us),
        _ => false,
    }
}

/// No path answers for data that it did not, and one validated still is.
pub open spec fn chals_held(a: Paths, b: Paths) -> bool {
    forall|q: PathId| crate::conn::chal_same(#[trigger] crate::conn::known_path(a, q), crate::conn::known_path(b, q))
}

/// No path of `a` had a timed challenge replaced on the way to `b` (RFC 9000 §8.2.4: it is given up first).
pub open spec fn timer_free(a: Paths, b: Paths) -> bool {
    forall|q: PathId| started_free(tr(a, q), #[trigger] tr(b, q))
}

/// Histories that did not move started nothing.
pub proof fn lemma_free_same(a: Paths, b: Paths)
    requires
        tr_same(a, b),
    ensures
        timer_free(a, b),
{
    reveal(tr_same);
    assert forall|q: PathId| started_free(tr(a, q), #[trigger] tr(b, q)) by {
        assert(tr(b, q) == tr(a, q));
    }
}

/// From `a` to `b` no path came or went, and each event is `w`'s. The timer only abandons (RFC 9000 §8.2.4: `chals_held`), and what it
/// starts, it starts over no timed challenge (`timer_free`).
#[verifier::opaque]
pub open spec fn paths_step(a: Paths, b: Paths, w: PathWhy, now: u64, rand: Seq<u8>) -> bool {
    &&& forall|q: PathId| #[trigger] b.ever(q) == a.ever(q)
    &&& forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q))
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> why_ok(w, #[trigger] tr(b, q)[n], now, rand)
    &&& w is Timer ==> chals_held(a, b) && timer_free(a, b)
    &&& claims_kept(a, b)
    &&& answers_alone(a, b)
}

pub proof fn lemma_step_same(a: Paths, b: Paths, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        tr_same(a, b),
        w is Timer ==> chals_held(a, b),
    ensures
        paths_step(a, b, w, now, rand),
{
    reveal(paths_step);
    reveal(tr_same);
    assert(timer_free(a, b)) by {
        assert forall|q: PathId| started_free(tr(a, q), #[trigger] tr(b, q)) by {
            assert(tr(b, q) == tr(a, q));
        }
    }
}

/// What a packet could start, the timer may (RFC 9000 §8.2.1's second validation).
pub proof fn lemma_step_timed(a: Paths, b: Paths, pto_us: u64, now: u64, rand: Seq<u8>, rand2: Seq<u8>)
    requires
        paths_step(a, b, PathWhy::Packet, now, rand),
        // a challenge drawn now is owed, not sent: no path answers for data that it did not
        chals_held(a, b),
        timer_free(a, b),
    ensures
        paths_step(a, b, PathWhy::Timer(pto_us), now, rand2),
{
    reveal(paths_step);
    let w = PathWhy::Timer(pto_us);
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() implies why_ok(w, #[trigger] tr(b, q)[n], now, rand2) by {
        assert(why_ok(PathWhy::Packet, tr(b, q)[n], now, rand));
    }
}

/// One event `e` on `id`.
pub proof fn lemma_step_one(a: Paths, b: Paths, id: PathId, e: AmpEv, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        a.has(id),
        kept(a, b, id),
        b.amp_trace(id) == a.amp_trace(id).push(e),
        why_ok(w, e, now, rand),
        w is Timer ==> crate::conn::chal_same(a.path(id), b.path(id)) && !(e is Started),
        e matches AmpEv::Answered(x) ==> !sent_elsewhere(b, id, x),
        !(e is Asked),
        a.wf(),
        b.wf(),
    ensures
        paths_step(a, b, w, now, rand),
{
    reveal(paths_step);
    assert forall|q: PathId| q != id implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.path(q) == a.path(q));
    }
    lemma_asked_skip(a.amp_trace(id), e);
    lemma_edit_claims(a, b, id);
    assert(answers_alone(a, b)) by {
        assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && (#[trigger] tr(b, q)[n]) is Answered implies !sent_elsewhere(b, q,
            tr(b, q)[n]->Answered_0) by {
            assert(q == id);
            assert(a.ever(id));
            assert(tr(b, id) == tr(a, id).push(e));
        }
    }
    if w is Timer {
        assert forall|q: PathId| started_free(tr(a, q), #[trigger] tr(b, q)) by {
            if q == id {
                assert(a.ever(id));
                assert(tr(b, id) == tr(a, id).push(e));
                assert forall|n: int| tr(a, q).len() <= n < tr(b, q).len() implies !((#[trigger] tr(b, q)[n]) is Started) by {
                    assert(tr(b, q)[n] == e);
                }
            } else {
                assert(tr(b, q) == tr(a, q));
            }
        }
        assert forall|q: PathId| crate::conn::chal_same(#[trigger] crate::conn::known_path(a, q), crate::conn::known_path(b, q)) by {
            if q != id {
                assert(b.path(q) == a.path(q));
            }
        }
    }
}

pub proof fn lemma_step_trans(a: Paths, b: Paths, c: Paths, w1: PathWhy, w2: PathWhy, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        paths_step(a, b, w1, now, rand),
        paths_step(b, c, w2, now, rand),
        // a packet may start what the timer may not: it keeps no `chals_held`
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
    if w is Timer {
        assert forall|q: PathId| started_free(tr(a, q), #[trigger] tr(c, q)) by {
            assert(tr_grew(tr(a, q), tr(b, q)) && tr_grew(tr(b, q), tr(c, q)));
            assert(started_free(tr(a, q), tr(b, q)) && started_free(tr(b, q), tr(c, q)));
            assert forall|e: int| tr(a, q).len() <= e < tr(c, q).len() && (#[trigger] tr(c, q)[e]) is Started implies val_run(tr(c, q).take(e)).owed
                || val_run(tr(c, q).take(e)).challenge is None by {
                if e < tr(b, q).len() {
                    assert(tr(c, q)[e] == tr(b, q)[e]);
                    assert(tr(c, q).take(e) =~= tr(b, q).take(e));
                }
            }
        }
    }
    assert forall|q: PathId| #[trigger] c.ever(q) == a.ever(q) by {
        assert(b.ever(q) == a.ever(q));
    }
    assert forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] recent(c.path(q), d) implies a.has(q) && recent(a.path(q), d) by {
        assert(b.has(q) && recent(b.path(q), d));
    }
    assert forall|q: PathId| tr_grew(tr(b, q), #[trigger] tr(c, q)) by {}
    lemma_alone_cat(a, b, c);
    if w is Timer {
        assert forall|q: PathId| crate::conn::chal_same(#[trigger] crate::conn::known_path(a, q), crate::conn::known_path(c, q)) by {
            assert(crate::conn::chal_same(crate::conn::known_path(a, q), crate::conn::known_path(b, q)));
            assert(crate::conn::chal_same(crate::conn::known_path(b, q), crate::conn::known_path(c, q)));
        }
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

/// Packet `i` was processed: recorded (`Burst`), or it ended the connection, and the Initial space went with it (RFC 9001 §4.9.1).
pub open spec fn handshake_done(evs: Seq<RxRecEv>, i: nat) -> bool {
    evs.contains(RxRecEv::Burst(i)) || evs.contains(RxRecEv::DiscardInitial(i))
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
        AmpEv::Validated => q == hs && exists|i: nat| #[trigger] handshake_done(evs, i) && i < cx.packets.len()
            && cx.packets[i as int].kind is Handshake,
        AmpEv::Used(x) => q == cx.path && exists|i: int| 0 <= i < cx.packets.len() && (#[trigger] cx.packets[i]).dcid == x,
        AmpEv::Started { data, now } => now == cx.now && drawn(cx.rand, data),
        AmpEv::Sent(_) | AmpEv::Echoed(_) | AmpEv::Asked { .. } | AmpEv::Expired { .. } => false,
    }
}

/// `q`'s history gained the answer `x` to its challenge from `a` to `b`.
pub open spec fn answered_since(a: Paths, b: Paths, q: PathId, x: [u8; 8]) -> bool {
    exists|n: int| tr(a, q).len() <= n < tr(b, q).len() && #[trigger] tr(b, q)[n] == AmpEv::Answered(x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values
/// Each reset (`RxRecEv::Validated`) is of a path whose own history gained the answer that its PATH_RESPONSE frame carries.
pub open spec fn resets_answered(a: Paths, b: Paths, evs: Seq<RxRecEv>, packets: Seq<SpecPlain>) -> bool {
    forall|y: int| 0 <= y < evs.len() ==> ((#[trigger] evs[y]) matches RxRecEv::Validated(q, i, j)
        ==> exists|x: [u8; 8]| rx_frame(packets, i, j) == Some(SpecFrame::PathResponse(x@)) && #[trigger] answered_since(a, b, q, x))
}

proof fn lemma_answered_wider(a: Paths, b: Paths, c: Paths, d: Paths, q: PathId, x: [u8; 8])
    requires
        answered_since(b, c, q, x),
        tr(a, q).len() <= tr(b, q).len(),
        tr_grew(tr(c, q), tr(d, q)),
    ensures
        answered_since(a, d, q, x),
{
    let n = choose|n: int| tr(b, q).len() <= n < tr(c, q).len() && #[trigger] tr(c, q)[n] == AmpEv::Answered(x);
    assert(tr(d, q)[n] == tr(c, q)[n]);
}

/// An answer recorded stays so through a later step.
pub proof fn lemma_answered_step(a: Paths, b: Paths, c: Paths, q: PathId, x: [u8; 8], w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        answered_since(a, b, q, x),
        paths_step(b, c, w, now, rand),
    ensures
        answered_since(a, c, q, x),
{
    reveal(paths_step);
    assert(tr_grew(tr(b, q), tr(c, q)));
    let n = choose|n: int| tr(a, q).len() <= n < tr(b, q).len() && #[trigger] tr(b, q)[n] == AmpEv::Answered(x);
    assert(tr(c, q)[n] == tr(b, q)[n]);
}

/// The reset of `q` for the answer `x`, frame `j` of packet `i`.
pub proof fn lemma_heard_validated(a: Paths, b: Paths, q: PathId, hs: PathId, cx: RxCx, i: nat, j: nat, x: [u8; 8])
    requires
        paths_step(a, b, PathWhy::Response(x), cx.now, cx.rand),
        answered_since(a, b, q, x),
        rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@)),
    ensures
        paths_heard(a, b, seq![RxRecEv::Validated(q, i, j)], hs, cx, false),
{
    let e = seq![RxRecEv::Validated(q, i, j)];
    lemma_heard_step(a, b, Seq::empty(), hs, cx, PathWhy::Response(x), i, j);
    reveal(paths_heard);
    assert(e.last() == RxRecEv::Validated(q, i, j));
    assert(e.drop_last() =~= Seq::<RxRecEv>::empty());
    assert(ev_chals(e, cx.packets) == ev_chals(Seq::<RxRecEv>::empty(), cx.packets));
    assert forall|p: PathId, n: int| tr(a, p).len() <= n < tr(b, p).len() implies path_ev_ok(#[trigger] tr(b, p)[n], p, e, hs, cx) by {
        assert(path_ev_ok(tr(b, p)[n], p, Seq::empty(), hs, cx));
    }
    assert forall|y: int| 0 <= y < e.len() implies ((#[trigger] e[y]) matches RxRecEv::Validated(p, i2, j2)
        ==> exists|d: [u8; 8]| rx_frame(cx.packets, i2, j2) == Some(SpecFrame::PathResponse(d@)) && #[trigger] answered_since(a, b, p, d)) by {
        assert(y == 0);
        assert(e[y] == RxRecEv::Validated(q, i, j));
        if let RxRecEv::Validated(p, i2, j2) = e[y] {
            assert(p == q && i2 == i && j2 == j);
            assert(rx_frame(cx.packets, i2, j2) == Some(SpecFrame::PathResponse(x@)));
            assert(answered_since(a, b, p, x));
        }
    }
    assert(resets_answered(a, b, e, cx.packets));
}

/// A reset of a path whose own history gained nothing over the datagram is refused.
proof fn lemma_reset_other_path_rejects(a: Paths, b: Paths, evs: Seq<RxRecEv>, y: int, q: PathId, i: nat, j: nat, hs: PathId, cx: RxCx, first: bool)
    requires
        0 <= y < evs.len(),
        evs[y] == RxRecEv::Validated(q, i, j),
        tr(b, q) == tr(a, q),
    ensures
        !paths_heard(a, b, evs, hs, cx, first),
{
    reveal(paths_heard);
    if paths_heard(a, b, evs, hs, cx, first) {
        assert(resets_answered(a, b, evs, cx.packets));
        assert(evs[y] is Validated);
    }
}

/// The paths' step over the datagram `cx`, `evs` its packets' work. Each event has its cause there; the challenges that
/// arrived are those of the PATH_CHALLENGE frames processed, each once, in order; and the datagram's bytes count once,
/// for its own path (`first`: its count is part of the step; else only a path new to the connection counts it), and not on one retired.
#[verifier::opaque]
pub open spec fn paths_heard(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool) -> bool {
    &&& forall|q: PathId| #[trigger] a.ever(q) ==> b.ever(q)
    &&& forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q))
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> path_ev_ok(#[trigger] tr(b, q)[n], q, evs, hs, cx)
    &&& chals(tr(b, cx.path)) == chals(tr(a, cx.path)) + ev_chals(evs, cx.packets)
    &&& forall|q: PathId| recv_sum(#[trigger] tr(b, q)) <= recv_sum(tr(a, q)) + if q == cx.path && (first && a.has(q) || !a.ever(q)) {
        cx.len
    } else {
        0
    }
    &&& resets_answered(a, b, evs, cx.packets)
    &&& claims_kept(a, b)
    &&& answers_alone(a, b)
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

/// A move in the middle of the events is neither a challenge nor a datagram's record: the paths' history reads it not.
pub proof fn lemma_heard_inserted(a: Paths, b: Paths, e: Seq<RxRecEv>, n: int, i: nat, j: nat, hs: PathId, cx: RxCx)
    requires
        0 <= n <= e.len(),
        paths_heard(a, b, e, hs, cx, false),
    ensures
        paths_heard(a, b, e.take(n).push(RxRecEv::Moved(i, j)) + e.skip(n), hs, cx, false),
{
    reveal(paths_heard);
    let mv = RxRecEv::Moved(i, j);
    let e2 = e.take(n).push(mv) + e.skip(n);
    assert(e =~= e.take(n) + e.skip(n));
    assert(e2 =~= e.take(n) + seq![mv] + e.skip(n));
    lemma_ev_chals_cat(e.take(n), e.skip(n), cx.packets);
    lemma_ev_chals_cat(e.take(n) + seq![mv], e.skip(n), cx.packets);
    lemma_ev_chals_cat(e.take(n), seq![mv], cx.packets);
    assert forall|x: int| 0 <= x < seq![mv].len() implies !(#[trigger] seq![mv][x] is Challenge) by {}
    lemma_ev_chals_none(seq![mv], cx.packets);
    assert(ev_chals(e2, cx.packets) =~= ev_chals(e, cx.packets));
    assert forall|v: RxRecEv| #[trigger] e.contains(v) implies e2.contains(v) by {
        let y = choose|y: int| 0 <= y < e.len() && e[y] == v;
        if y < n {
            assert(e2[y] == v);
        } else {
            assert(e2[y + 1] == v);
        }
    }
    assert forall|q: PathId, m: int| tr(a, q).len() <= m < tr(b, q).len() implies path_ev_ok(#[trigger] tr(b, q)[m], q, e2, hs, cx) by {
        let ev = tr(b, q)[m];
        assert(path_ev_ok(ev, q, e, hs, cx));
        if ev is Validated {
            let h = choose|h: nat| #[trigger] handshake_done(e, h) && h < cx.packets.len() && cx.packets[h as int].kind is Handshake;
            assert(handshake_done(e2, h));
        }
    }
    assert(resets_answered(a, b, e2, cx.packets)) by {
        assert forall|y: int| 0 <= y < e2.len() implies ((#[trigger] e2[y]) matches RxRecEv::Validated(q, vi, vj)
            ==> exists|x: [u8; 8]| rx_frame(cx.packets, vi, vj) == Some(SpecFrame::PathResponse(x@)) && #[trigger] answered_since(a, b, q, x)) by {
            if y != n {
                let y0 = if y < n { y } else { y - 1 };
                assert(e2[y] == e[y0]);
            }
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
pub proof fn lemma_grew_quiet(a: Seq<AmpEv>, b: Seq<AmpEv>)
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
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Validated),
    ensures
        paths_heard(a, b, evs, hs, cx, first),
{
    reveal(paths_heard);
    reveal(tr_same);
    lemma_ev_chals_none(evs, cx.packets);
    assert(answers_alone(a, b)) by {
        assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && (#[trigger] tr(b, q)[n]) is Answered implies !sent_elsewhere(b, q,
            tr(b, q)[n]->Answered_0) by {
            assert(tr(b, q) == tr(a, q));
        }
    }
    assert(chals(tr(a, cx.path)) + Seq::<Seq<u8>>::empty() =~= chals(tr(a, cx.path)));
}

/// Packet `i` came under the ID it names.
pub proof fn lemma_heard_used(a: Paths, b: Paths, hs: PathId, cx: RxCx, i: int)
    requires
        0 <= i < cx.packets.len(),
        used_on(a, b, cx.path, cx.packets[i].dcid),
    ensures
        paths_heard(a, b, Seq::empty(), hs, cx, false),
{
    reveal(used_on);
    reveal(paths_heard);
    lemma_ev_chals_none(Seq::empty(), cx.packets);
    let e = AmpEv::Used(cx.packets[i].dcid);
    assert(path_ev_ok(e, cx.path, Seq::empty(), hs, cx));
    let (t, u) = (tr(a, cx.path), tr(b, cx.path));
    assert(u.drop_last() =~= t);
    assert(chals(t) + Seq::<Seq<u8>>::empty() =~= chals(t));
    assert forall|q: PathId| recv_sum(#[trigger] tr(b, q)) == recv_sum(tr(a, q)) by {}
    assert(answers_alone(a, b)) by {
        assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && (#[trigger] tr(b, q)[n]) is Answered implies !sent_elsewhere(b, q,
            tr(b, q)[n]->Answered_0) by {
            assert(q == cx.path);
            assert(tr(b, q)[n] == e);
        }
    }
}

/// A step for a packet (`paths_step`) is the datagram's; for a PATH_RESPONSE, if it is one of its frames.
pub proof fn lemma_heard_step(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, w: PathWhy, i: nat, j: nat)
    requires
        paths_step(a, b, w, cx.now, cx.rand),
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Challenge),
        w is Packet || (w matches PathWhy::Response(x) && rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@))),
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Validated),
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
        forall|q: PathId| q != id && b.ever(q) ==> #[trigger] b.path(q) == a.path(q),
        path_ev_ok(e, id, evs, hs, cx),
        claims_kept(a, b),
        e matches AmpEv::Answered(x) ==> !sent_elsewhere(b, id, x),
        e is Recv ==> first && a.has(id) || !a.ever(id),
        ev_chals(evs, cx.packets) == if e is Challenged {
            seq![e->Challenged_0@]
        } else {
            Seq::empty()
        },
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Validated),
    ensures
        paths_heard(a, b, evs, hs, cx, first),
{
    reveal(paths_heard);
    let (t, u) = (tr(a, id), tr(b, id));
    assert forall|q: PathId| q != id implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.ever(q) == a.ever(q));
    }
    assert(u.drop_last() =~= t);
    assert(chals(t) + Seq::<Seq<u8>>::empty() =~= chals(t));
    if let AmpEv::Challenged(x) = e {
        assert(chals(t) + seq![x@] =~= chals(t).push(x@));
    }
    assert(chals(u) == chals(t) + ev_chals(evs, cx.packets) || id != cx.path);
    assert(recv_sum(u) == recv_sum(t) + if e is Recv { e->Recv_0 } else { 0 });
    assert(answers_alone(a, b)) by {
        assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && (#[trigger] tr(b, q)[n]) is Answered implies !sent_elsewhere(b, q,
            tr(b, q)[n]->Answered_0) by {
            assert(q == id);
            assert(tr(b, q)[n] == e);
        }
    }
}

/// A move of the connection is no frame of the paths: the events with it read as without.
pub proof fn lemma_heard_moved(a: Paths, b: Paths, evs: Seq<RxRecEv>, g: RxRecEv, hs: PathId, cx: RxCx, first: bool)
    requires
        paths_heard(a, b, evs, hs, cx, first),
        g is Moved,
    ensures
        paths_heard(a, b, evs.push(g), hs, cx, first),
{
    reveal(paths_heard);
    let e = evs.push(g);
    assert(e.drop_last() =~= evs);
    assert(ev_chals(e, cx.packets) == ev_chals(evs, cx.packets));
    assert forall|i: nat| handshake_done(evs, i) implies #[trigger] handshake_done(e, i) by {
        if evs.contains(RxRecEv::Burst(i)) {
            let y = choose|y: int| 0 <= y < evs.len() && evs[y] == RxRecEv::Burst(i);
            assert(e[y] == evs[y]);
        } else {
            let y = choose|y: int| 0 <= y < evs.len() && evs[y] == RxRecEv::DiscardInitial(i);
            assert(e[y] == evs[y]);
        }
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() implies path_ev_ok(#[trigger] tr(b, q)[n], q, e, hs, cx) by {
        let v = tr(b, q)[n];
        assert(path_ev_ok(v, q, evs, hs, cx));
        if v is Validated {
            let i = choose|i: nat| #[trigger] handshake_done(evs, i) && i < cx.packets.len() && cx.packets[i as int].kind is Handshake;
            assert(handshake_done(e, i));
        }
    }
    assert forall|y: int| 0 <= y < e.len() implies ((#[trigger] e[y]) matches RxRecEv::Validated(q, i, j)
        ==> exists|x: [u8; 8]| rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@)) && #[trigger] answered_since(a, b, q, x)) by {
        if y < evs.len() {
            assert(e[y] == evs[y]);
        }
    }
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
    assert forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] recent(c.path(q), d) implies a.has(q) && recent(a.path(q), d) by {
        assert(b.has(q) && recent(b.path(q), d));
    }
    lemma_alone_cat(a, b, c);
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
                let i = choose|i: nat| #[trigger] handshake_done(e1, i) && i < cx.packets.len() && cx.packets[i as int].kind is Handshake;
                assert(handshake_done(e, i));
            }
        } else {
            assert(path_ev_ok(v, q, e2, hs, cx));
            if v is Validated {
                let i = choose|i: nat| #[trigger] handshake_done(e2, i) && i < cx.packets.len() && cx.packets[i as int].kind is Handshake;
                assert(handshake_done(e, i));
            }
        }
    }
    assert forall|y: int| 0 <= y < e.len() implies ((#[trigger] e[y]) matches RxRecEv::Validated(q, i, j)
        ==> exists|d: [u8; 8]| rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(d@)) && #[trigger] answered_since(a, c, q, d)) by {
        if let RxRecEv::Validated(q, i, j) = e[y] {
            assert(tr_grew(tr(a, q), tr(b, q)));
            assert(tr_grew(tr(b, q), tr(c, q)));
            if y < e1.len() {
                assert(e1[y] == e[y]);
                let d = choose|d: [u8; 8]| rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(d@)) && #[trigger] answered_since(a, b, q, d);
                lemma_answered_wider(a, a, b, c, q, d);
            } else {
                assert(e2[y - e1.len()] == e[y]);
                let d = choose|d: [u8; 8]| rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(d@)) && #[trigger] answered_since(b, c, q, d);
                lemma_answered_wider(a, b, c, c, q, d);
            }
        }
    }
    let (x, y, z) = (chals(tr(a, cx.path)), ev_chals(e1, cx.packets), ev_chals(e2, cx.packets));
    assert(x + y + z =~= x + (y + z));
    assert forall|q: PathId| recv_sum(#[trigger] tr(c, q)) <= recv_sum(tr(a, q)) + if q == cx.path && (first && a.has(q) || !a.ever(q)) {
        cx.len
    } else {
        0
    } by {
        assert(recv_sum(tr(b, q)) <= recv_sum(tr(a, q)) + if q == cx.path && (first && a.has(q) || !a.ever(q)) { cx.len } else { 0 });
        if q == cx.path && !b.ever(q) {
            assert(!a.ever(q));
        }
    }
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
        claims_kept(b, c),
        e matches AmpEv::Answered(x) ==> !sent_elsewhere(c, id, x),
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
    assert forall|q: PathId, d: [u8; 8]| c.has(q) && #[trigger] recent(c.path(q), d) implies a.has(q) && recent(a.path(q), d) by {
        assert(b.has(q) && recent(b.path(q), d));
    }
    assert(answers_alone(b, c)) by {
        assert forall|q: PathId, n: int| tr(b, q).len() <= n < tr(c, q).len() && (#[trigger] tr(c, q)[n]) is Answered implies !sent_elsewhere(c, q,
            tr(c, q)[n]->Answered_0) by {
            assert(q == id);
            assert(tr(c, q)[n] == e);
        }
    }
    assert forall|q: PathId| tr_grew(tr(b, q), #[trigger] tr(c, q)) by {
        if q != id {
            assert(tr(c, q) == tr(b, q));
        }
    }
    lemma_alone_cat(a, b, c);
    assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(c, q)) by {
        assert(tr_grew(tr(a, q), tr(b, q)));
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() implies path_ev_ok(#[trigger] tr(c, q)[n], q, evs, hs, cx) by {
        if n < tr(b, q).len() {
            assert(tr(c, q)[n] == tr(b, q)[n]);
        }
    }
    assert forall|q: PathId| recv_sum(#[trigger] tr(c, q)) == recv_sum(tr(b, q)) by {}
    assert forall|y: int| 0 <= y < evs.len() implies ((#[trigger] evs[y]) matches RxRecEv::Validated(q, i, j)
        ==> exists|x: [u8; 8]| rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@)) && #[trigger] answered_since(a, c, q, x)) by {
        if let RxRecEv::Validated(q, i, j) = evs[y] {
            let x = choose|x: [u8; 8]| rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@)) && #[trigger] answered_since(a, b, q, x);
            if q != id {
                assert(tr(c, q) == tr(b, q));
            }
            assert(tr_grew(tr(b, q), tr(c, q)));
            lemma_answered_wider(a, a, b, c, q, x);
        }
    }
}

// ---- A datagram sent.

pub open spec fn path_frame(f: SpecFrame) -> bool {
    f is PathResponse || f is PathChallenge
}

/// The PATH_RESPONSE and PATH_CHALLENGE frames of a datagram, in order: they travel in one packet that holds nothing else.
pub open spec fn path_frames(d: SpecOutDatagram) -> Seq<SpecFrame> {
    if d.packets.len() == 1 && d.packets[0].frames.len() > 0 && path_frame(d.packets[0].frames[0]) {
        d.packets[0].frames
    } else {
        Seq::empty()
    }
}

/// Event `e` is frame `f` going out at `now` in a datagram of `n` bytes.
pub open spec fn frame_out(e: AmpEv, f: SpecFrame, now: u64, n: nat) -> bool {
    match f {
        SpecFrame::PathResponse(x) => e matches AmpEv::Echoed(y) && y@ == x,
        SpecFrame::PathChallenge(x) => e matches AmpEv::Asked { data, padded, now: t, pto_us: _ } && data@ == x && t == now && padded == (n == 1200),
        _ => false,
    }
}

/// The paths' step over a poll that sent `r` at `now`: its path sent each PATH frame of the datagram and then the
/// datagram's bytes, nothing else happened to it, and nothing happened to any other path; no PATH frame is anywhere
/// else in the datagram. A poll that sent nothing did nothing to any path.
#[verifier::opaque]
pub open spec fn paths_sent(a: Paths, b: Paths, r: Option<SpecOutDatagram>, now: u64) -> bool {
    &&& b.active_spec() == a.active_spec()
    &&& match r {
        None => tr_same(a, b),
        Some(d) => {
            let (t, u, fs) = (tr(a, d.path), tr(b, d.path), path_frames(d));
            let n = out_datagram_len(d);
            &&& forall|q: PathId| #[trigger] b.ever(q) == a.ever(q)
            &&& forall|q: PathId| q != d.path ==> #[trigger] tr(b, q) == tr(a, q)
            &&& tr_grew(t, u)
            &&& u.len() == t.len() + fs.len() + 1
            &&& u.last() == AmpEv::Sent(n)
            &&& forall|i: int| 0 <= i < fs.len() ==> frame_out(#[trigger] u[t.len() + i], fs[i], now, n)
            &&& fs.len() > 0 || forall|i: int, j: int|
                0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> !path_frame(#[trigger] d.packets[i].frames[j])
        },
    }
}

/// Each challenge a poll added to path `d`'s history, from `a` to `b`, is to be waited for three times `pto` (RFC 9000 §8.2.4).
#[verifier::opaque]
pub open spec fn asked_pto(a: Paths, b: Paths, d: PathId, pto: u64) -> bool {
    forall|i: int| tr(a, d).len() <= i < tr(b, d).len() ==> (#[trigger] tr(b, d)[i] matches AmpEv::Asked { pto_us, .. } ==> pto_us == pto)
}

/// A datagram of no PATH frame asks nothing.
pub proof fn lemma_asked_plain(a: Paths, b: Paths, d: SpecOutDatagram, now: u64, pto: u64)
    requires
        paths_sent(a, b, Some(d), now),
        forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> !path_frame(#[trigger] d.packets[i].frames[j]),
    ensures
        asked_pto(a, b, d.path, pto),
{
    reveal(paths_sent);
    reveal(asked_pto);
    assert(path_frames(d).len() == 0) by {
        if d.packets.len() == 1 && d.packets[0].frames.len() > 0 {
            assert(!path_frame(d.packets[0].frames[0]));
        }
    }
}

/// The frames owed on a path, sent in one datagram, ask by the PTO they were taken with.
pub proof fn lemma_asked_owed(a: Paths, b: Paths, d: PathId, p: SpecPath, padded: bool, now: u64, pto: u64, n: nat)
    requires
        tr(b, d) == tr(a, d) + owed_evs(p, padded, now, pto) + seq![AmpEv::Sent(n)],
    ensures
        asked_pto(a, b, d, pto),
{
    reveal(asked_pto);
    let (t, es) = (tr(a, d), owed_evs(p, padded, now, pto));
    assert forall|i: int| t.len() <= i < tr(b, d).len() implies (#[trigger] tr(b, d)[i] matches AmpEv::Asked { pto_us, .. } ==> pto_us == pto) by {
        if i < t.len() + es.len() {
            assert(tr(b, d)[i] == es[i - t.len()]);
        }
    }
}

/// A poll that sent nothing and left the table alone.
pub proof fn lemma_sent_none(a: Paths, now: u64)
    ensures
        paths_sent(a, a, None, now),
{
    reveal(paths_sent);
    lemma_tr_refl(a);
}

/// The frames owed on a path are no datagram: §8.1's count waits for the send.
pub proof fn lemma_owed_unsent(t: Seq<AmpEv>, p: SpecPath, padded: bool, now: u64, pto_us: u64)
    ensures
        sent_entries(t + owed_evs(p, padded, now, pto_us)) == sent_entries(t),
{
    let es = owed_evs(p, padded, now, pto_us);
    assert forall|i: int| 0 <= i < es.len() implies !(#[trigger] es[i] is Sent) by {
        if i < p.responses.len() {
            assert(es[i] == AmpEv::Echoed(p.responses[i]));
        }
    }
    lemma_unsent(t, es);
}

proof fn lemma_unsent(t: Seq<AmpEv>, es: Seq<AmpEv>)
    requires
        forall|i: int| 0 <= i < es.len() ==> !(#[trigger] es[i] is Sent),
    ensures
        sent_entries(t + es) == sent_entries(t),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(t + es =~= t);
    } else {
        assert((t + es).last() == es[es.len() - 1]);
        assert((t + es).drop_last() =~= t + es.drop_last());
        lemma_unsent(t, es.drop_last());
    }
}

/// A datagram without a PATH frame, charged to its path.
pub proof fn lemma_sent_plain(a: Paths, b: Paths, d: SpecOutDatagram, now: u64)
    requires
        a.has(d.path),
        kept(a, b, d.path),
        b.amp_trace(d.path) == a.amp_trace(d.path).push(AmpEv::Sent(out_datagram_len(d))),
        forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> !path_frame(#[trigger] d.packets[i].frames[j]),
    ensures
        paths_sent(a, b, Some(d), now),
{
    reveal(paths_sent);
    assert forall|q: PathId| q != d.path implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.path(q) == a.path(q));
    }
}

/// The events of taking the frames owed on a path (`take_path_frames`): its responses, then its owed challenge.
pub open spec fn owed_evs(p: SpecPath, padded: bool, now: u64, pto_us: u64) -> Seq<AmpEv> {
    p.responses.map_values(|x: [u8; 8]| AmpEv::Echoed(x)) + if p.owed {
        seq![AmpEv::Asked { data: (p.challenge->0).0, padded, now, pto_us }]
    } else {
        Seq::empty()
    }
}

/// The datagram of the frames owed on its path (`fs`, taken from `a` to `m`), then charged (`b`).
pub proof fn lemma_sent_owed(a: Paths, m: Paths, b: Paths, d: SpecOutDatagram, padded: bool, now: u64, pto_us: u64)
    requires
        a.has(d.path),
        kept(a, m, d.path),
        kept(m, b, d.path),
        m.amp_trace(d.path) == a.amp_trace(d.path) + owed_evs(a.path(d.path), padded, now, pto_us),
        b.amp_trace(d.path) == m.amp_trace(d.path).push(AmpEv::Sent(out_datagram_len(d))),
        a.path(d.path).owed ==> padded == (out_datagram_len(d) == 1200),
        d.packets.len() == 1,
        d.packets[0].frames.len() > 0,
        d.packets[0].frames == path_frames_of(a.path(d.path)),
    ensures
        paths_sent(a, b, Some(d), now),
{
    reveal(paths_sent);
    let p = a.path(d.path);
    let fs = path_frames_of(p);
    let es = owed_evs(p, padded, now, pto_us);
    let (t, u) = (tr(a, d.path), tr(b, d.path));
    assert(b.ids() == a.ids());
    assert forall|q: PathId| q != d.path implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(m.path(q) == a.path(q));
        assert(b.path(q) == m.path(q));
    }
    assert(es.len() == fs.len());
    assert forall|i: int| 0 <= i < fs.len() implies frame_out(#[trigger] es[i], fs[i], now, out_datagram_len(d)) by {
        if i < p.responses.len() {
            assert(es[i] == AmpEv::Echoed(p.responses[i]));
            assert(fs[i] == SpecFrame::PathResponse(p.responses[i]@));
        }
    }
    assert(path_frame(fs[0]));
    assert forall|i: int| 0 <= i < fs.len() implies frame_out(#[trigger] u[t.len() + i], fs[i], now, out_datagram_len(d)) by {
        assert(u[t.len() + i] == es[i]);
    }
}

/// The second validation is still to start: validated below 1200 bytes, none underway or given up.
pub open spec fn lacks_probe(v: PathVal) -> bool {
    v.state is Validated && !v.mtu_ok && v.challenge is None && !v.mtu_failed
}

/// Only an answer leaves a path so.
proof fn lemma_run_lacks(t: Seq<AmpEv>, t2: Seq<AmpEv>)
    requires
        tr_grew(t, t2),
        forall|n: int| t.len() <= n < t2.len() ==> !(#[trigger] t2[n] is Answered),
        lacks_probe(val_run(t2)),
    ensures
        lacks_probe(val_run(t)),
    decreases t2.len(),
{
    if t2.len() == t.len() {
        assert(t2 =~= t);
    } else {
        let p = t2.drop_last();
        assert(!(t2[t2.len() - 1] is Answered));
        assert(lacks_probe(val_run(p)));
        lemma_run_lacks(t, p);
    }
}

/// Events that are no answer leave no path newly without its second validation (RFC 9000 §8.2.1).
pub proof fn lemma_unanswered_lacks(a: Paths, b: Paths)
    requires
        a.wf(),
        b.wf(),
        forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q)),
        forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> !(#[trigger] tr(b, q)[n] is Answered),
    ensures
        forall|q: PathId| #[trigger] path_unprobed(b, q) ==> path_unprobed(a, q),
{
    assert forall|q: PathId| #[trigger] path_unprobed(b, q) implies path_unprobed(a, q) by {
        b.lemma_val(q);
        assert(tr(b, q) == b.path(q).amp_trace);
        assert(tr_grew(tr(a, q), tr(b, q)));
        lemma_run_lacks(tr(a, q), tr(b, q));
        if a.ever(q) {
            a.lemma_val(q);
        }
    }
}

} // verus!
