//! What moves a path's history (`api_spec::path_run`), op by op: a datagram received (`paths_heard`), a timeout
//! (`PathWhy::Timer`), a datagram sent (`paths_sent`). Each event an op adds has its cause in what the op was given or
//! gave, and no other op adds one. With `path_ran` these are RFC 9000 §8 and §9 over the connection's whole life.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amp::{recv_sum, AmpEv};
#[cfg(verus_keep_ghost)]
use crate::conn::{rx_frame, RxCx, RxRecEv};
#[cfg(verus_keep_ghost)]
use crate::conn::{path_frames_of, sent_entries};
#[cfg(verus_keep_ghost)]
use crate::datagram::{out_datagram_len, PathId, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use super::path_run::{path_ran, val_run};
#[cfg(verus_keep_ghost)]
use crate::path::{hist_drop, hist_note, kept, timed, Paths, SpecPath};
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

// ---- The order in which the paths were validated (RFC 9000 §9.3.2: "the last validated peer address").

/// Path `q` was validated between `a` and `b`, once more or for the first time.
pub open spec fn noted(a: Paths, b: Paths, q: PathId) -> bool {
    exists|n: int| tr(a, q).len() <= n < tr(b, q).len() && is_note(#[trigger] tr(b, q)[n])
}

pub open spec fn is_note(e: AmpEv) -> bool {
    e is Validated || e is Answered
}

/// `p` stands before `q` in `h`.
pub open spec fn ahead(h: Seq<PathId>, p: PathId, q: PathId) -> bool {
    exists|i: int, j: int| 0 <= i < j < h.len() && #[trigger] h[i] == p && #[trigger] h[j] == q
}

/// Of two usable paths of `b` the later one was validated since `a`; or neither was, and they stood so in `a`.
#[verifier::opaque]
pub open spec fn hist_ran(a: Paths, b: Paths) -> bool {
    forall|p: PathId, q: PathId| #[trigger] ahead(b.hist_spec(), p, q) ==> noted(a, b, q) || !noted(a, b, p) && ahead(a.hist_spec(), p, q)
}

proof fn lemma_noted_split(a: Paths, b: Paths, c: Paths, q: PathId)
    requires
        tr_grew(tr(a, q), tr(b, q)),
        tr_grew(tr(b, q), tr(c, q)),
    ensures
        noted(a, c, q) == (noted(a, b, q) || noted(b, c, q)),
{
    let (t, u, v) = (tr(a, q), tr(b, q), tr(c, q));
    if noted(a, b, q) {
        let n = choose|n: int| t.len() <= n < u.len() && is_note(#[trigger] u[n]);
        assert(is_note(v[n]));
    }
    if noted(b, c, q) {
        let n = choose|n: int| u.len() <= n < v.len() && is_note(#[trigger] v[n]);
        assert(is_note(v[n]));
    }
    if noted(a, c, q) {
        let n = choose|n: int| t.len() <= n < v.len() && is_note(#[trigger] v[n]);
        if n < u.len() {
            assert(is_note(u[n]));
        }
    }
}

pub proof fn lemma_hist_trans(a: Paths, b: Paths, c: Paths)
    requires
        hist_ran(a, b),
        hist_ran(b, c),
        forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q)),
        forall|q: PathId| tr_grew(tr(b, q), #[trigger] tr(c, q)),
    ensures
        hist_ran(a, c),
{
    reveal(hist_ran);
    assert forall|p: PathId, q: PathId| #[trigger] ahead(c.hist_spec(), p, q) implies noted(a, c, q) || !noted(a, c, p) && ahead(a.hist_spec(), p, q) by {
        lemma_noted_split(a, b, c, p);
        lemma_noted_split(a, b, c, q);
        if !noted(b, c, q) {
            assert(ahead(b.hist_spec(), p, q));
        }
    }
}

/// Nothing validated, and the same order.
pub proof fn lemma_hist_same(a: Paths, b: Paths)
    requires
        b.hist_spec() == a.hist_spec(),
        forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> !is_note(#[trigger] tr(b, q)[n]),
    ensures
        hist_ran(a, b),
{
    reveal(hist_ran);
}

/// What event `e` on `id` does to the order: a validation puts `id` last, a failed probe may take it out, and nothing else changes it.
pub open spec fn hist_by(a: Paths, b: Paths, id: PathId, e: AmpEv) -> bool {
    ||| b.hist_spec() == a.hist_spec() && !is_note(e)
    ||| b.hist_spec() == hist_drop(a.hist_spec(), id) && !is_note(e)
    ||| b.hist_spec() == hist_note(a.hist_spec(), id) && is_note(e)
}

proof fn lemma_ahead_drop(h: Seq<PathId>, id: PathId, p: PathId, q: PathId)
    requires
        ahead(hist_drop(h, id), p, q),
    ensures
        ahead(h, p, q),
{
    let d = hist_drop(h, id);
    if h.contains(id) {
        let n = h.index_of(id);
        let (i, j) = choose|i: int, j: int| 0 <= i < j < d.len() && #[trigger] d[i] == p && #[trigger] d[j] == q;
        assert(h[if i < n { i } else { i + 1 }] == p);
        assert(h[if j < n { j } else { j + 1 }] == q);
    }
}

pub proof fn lemma_hist_one(a: Paths, b: Paths, id: PathId, e: AmpEv)
    requires
        hist_by(a, b, id, e),
        tr(b, id) == tr(a, id).push(e),
        forall|q: PathId| q != id ==> #[trigger] tr(b, q) == tr(a, q),
        is_note(e) ==> a.hist_spec().no_duplicates(),
    ensures
        hist_ran(a, b),
{
    reveal(hist_ran);
    let (h, g) = (a.hist_spec(), b.hist_spec());
    let u = tr(b, id);
    if is_note(e) {
        assert(is_note(u[u.len() - 1]));
        assert(noted(a, b, id));
    }
    assert forall|p: PathId, q: PathId| #[trigger] ahead(g, p, q) implies noted(a, b, q) || !noted(a, b, p) && ahead(h, p, q) by {
        if is_note(e) {
            if q != id {
                let d = hist_drop(h, id);
                let (i, j) = choose|i: int, j: int| 0 <= i < j < g.len() && #[trigger] g[i] == p && #[trigger] g[j] == q;
                assert(j < d.len());
                assert(d[i] == p && d[j] == q);
                assert(ahead(d, p, q));
                lemma_ahead_drop(h, id, p, q);
                if p == id {
                    if h.contains(id) {
                        let n = h.index_of(id);
                        assert(h[n] == id);
                        assert(d[i] == h[if i < n { i } else { i + 1 }]);
                    }
                    assert(h.contains(h[i]));
                    assert(false);
                }
            }
        } else {
            if g != h {
                lemma_ahead_drop(h, id, p, q);
            }
            assert(!noted(a, b, p)) by {
                if noted(a, b, p) {
                    let n = choose|n: int| tr(a, p).len() <= n < tr(b, p).len() && is_note(#[trigger] tr(b, p)[n]);
                    assert(p == id && tr(b, p)[n] == e);
                }
            }
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# A path validation might be abandoned for other reasons besides
//# failure.  Primarily, this happens if a connection migration to a new
//# path is initiated while a path validation on the old path is in
//# progress.
/// Event `n` of `t` starts a validation while the answer to another challenge is waited for: that one is abandoned.
pub open spec fn restarts(t: Seq<AmpEv>, n: int) -> bool {
    t[n] is Started && val_run(t.take(n)).challenge is Some && !val_run(t.take(n)).owed
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame
//# to at least the smallest allowed maximum datagram size of 1200 bytes,
//# unless the anti-amplification limit for the path does not permit
//# sending a datagram of this size.
/// After the first `n` events of `t` the path is validated, and none said yet that it carries 1200 bytes.
pub open spec fn size_open(t: Seq<AmpEv>, n: int) -> bool {
    val_run(t.take(n)).state is Validated && !val_run(t.take(n)).mtu_ok
}

/// From `a` to `b` a validation began only as the connection `moved`, or to find whether the path carries 1200 bytes.
pub open spec fn starts_by(a: Paths, b: Paths, moved: bool) -> bool {
    forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && #[trigger] tr(b, q)[n] is Started ==> moved || size_open(tr(b, q), n)
}

pub proof fn lemma_starts_trans(a: Paths, b: Paths, c: Paths, m1: bool, m2: bool)
    requires
        starts_by(a, b, m1),
        starts_by(b, c, m2),
        forall|q: PathId| tr_grew(tr(b, q), #[trigger] tr(c, q)),
    ensures
        starts_by(a, c, m1 || m2),
{
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() && #[trigger] tr(c, q)[n] is Started implies m1 || m2 || size_open(tr(c, q), n) by {
        assert(tr_grew(tr(b, q), tr(c, q)));
        if n < tr(b, q).len() {
            assert(tr(b, q)[n] is Started);
            assert(tr(b, q).take(n) =~= tr(c, q).take(n));
        }
    }
}

/// Nothing happened to any path.
#[verifier::opaque]
pub open spec fn tr_same(a: Paths, b: Paths) -> bool {
    &&& b.hist_spec() == a.hist_spec()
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
        b.hist_spec() == a.hist_spec(),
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

/// The peer used our ID `x` on `path`, and nothing else happened to any path.
#[verifier::opaque]
pub open spec fn used_on(a: Paths, b: Paths, path: PathId, x: Seq<u8>) -> bool {
    &&& forall|q: PathId| #[trigger] b.ever(q) == a.ever(q)
    &&& forall|q: PathId| #[trigger] tr(b, q) == if q == path { tr(a, q).push(AmpEv::Used(x)) } else { tr(a, q) }
    &&& b.hist_spec() == a.hist_spec()
}

/// The edit of `path` that records the ID, then one that leaves every history alone.
pub proof fn lemma_used_then(a: Paths, b: Paths, c: Paths, path: PathId, x: Seq<u8>)
    requires
        a.has(path),
        kept(a, b, path),
        b.amp_trace(path) == a.amp_trace(path).push(AmpEv::Used(x)),
        b.hist_spec() == a.hist_spec(),
        tr_same(b, c),
    ensures
        used_on(a, c, path, x),
{
    reveal(tr_same);
    reveal(used_on);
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
        b.hist_spec() == a.hist_spec(),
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
    /// A packet moved the connection away from this path: it is validated anew, even if a challenge is out there (RFC 9000 §9.3.3).
    Moved(crate::datagram::PathId),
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
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && #[trigger] restarts(tr(b, q), n) ==> w == PathWhy::Moved(q)
    &&& starts_by(a, b, w is Moved)
    &&& hist_ran(a, b)
}

pub proof fn lemma_step_same(a: Paths, b: Paths, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        tr_same(a, b),
    ensures
        paths_step(a, b, w, now, rand),
{
    reveal(paths_step);
    reveal(tr_same);
    lemma_hist_same(a, b);
}

/// A path's own word for a challenge out is its history's.
proof fn lemma_restarts(a: Paths, u: Seq<AmpEv>, id: PathId, e: AmpEv)
    requires
        a.wf(),
        a.has(id),
        u == a.amp_trace(id).push(e),
        restarts(u, u.len() - 1),
    ensures
        timed(a.path(id)),
{
    a.lemma_wf();
    assert(crate::path::path_ok(a.path(id)));
    reveal(path_ran);
    assert(u.take(u.len() - 1) =~= a.amp_trace(id));
}

/// One event `e` on `id`.
pub proof fn lemma_step_one(a: Paths, b: Paths, id: PathId, e: AmpEv, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        a.has(id),
        kept(a, b, id),
        b.amp_trace(id) == a.amp_trace(id).push(e),
        why_ok(w, e, now, rand),
        a.wf(),
        hist_by(a, b, id, e),
        e is Started && timed(a.path(id)) ==> w == PathWhy::Moved(id),
        e is Started ==> w is Moved || a.path(id).state is Validated && !a.path(id).mtu_ok,
    ensures
        paths_step(a, b, w, now, rand),
{
    reveal(paths_step);
    assert forall|q: PathId| q != id implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.path(q) == a.path(q));
    }
    a.lemma_wf();
    lemma_hist_one(a, b, id, e);
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && #[trigger] restarts(tr(b, q), n) implies w == PathWhy::Moved(q) by {
        assert(q == id && n == tr(a, id).len());
        lemma_restarts(a, tr(b, id), id, e);
    }
    if e is Started && !(w is Moved) {
        let t = tr(b, id);
        assert(t.take(t.len() - 1) =~= tr(a, id));
        assert(crate::path::path_ok(a.path(id)));
        reveal(path_ran);
        assert(super::path_run::val_of(a.path(id)).mtu_ok == a.path(id).mtu_ok);
    }
}

/// What a longer history says of its first events the shorter one says too.
pub proof fn lemma_restarts_cut(t: Seq<AmpEv>, u: Seq<AmpEv>, n: int)
    requires
        tr_grew(t, u),
        0 <= n < u.len(),
        restarts(u, n),
    ensures
        n < t.len() ==> restarts(t, n),
{
    if n < t.len() {
        assert(t.take(n) =~= u.take(n));
        assert(t[n] == u[n]);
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
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() && #[trigger] restarts(tr(c, q), n) implies w == PathWhy::Moved(q) by {
        lemma_restarts_cut(tr(b, q), tr(c, q), n);
    }
    lemma_starts_trans(a, b, c, w1 is Moved, w2 is Moved);
    lemma_hist_trans(a, b, c);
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
        AmpEv::Used(x) => q == cx.path && exists|i: int| 0 <= i < cx.packets.len() && (#[trigger] cx.packets[i]).dcid == x,
        AmpEv::Started { data, now } => now == cx.now && drawn(cx.rand, data),
        AmpEv::Sent(_) | AmpEv::Echoed(_) | AmpEv::Asked { .. } | AmpEv::Expired { .. } => false,
    }
}

/// The paths' step over the datagram `cx`, `evs` its packets' work. Each event has its cause there; the challenges that
/// arrived are those of the PATH_CHALLENGE frames processed, each once, in order; and the datagram's bytes count once,
/// for its own path (`first`: its count is part of the step; else only a path new to the connection counts it), and not on one retired.
#[verifier::opaque]
pub open spec fn paths_heard(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool, asked: Option<PathId>) -> bool {
    &&& forall|q: PathId| #[trigger] a.ever(q) ==> b.ever(q)
    &&& forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q))
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> path_ev_ok(#[trigger] tr(b, q)[n], q, evs, hs, cx)
    &&& chals(tr(b, cx.path)) == chals(tr(a, cx.path)) + ev_chals(evs, cx.packets)
    &&& forall|q: PathId| recv_sum(#[trigger] tr(b, q)) <= recv_sum(tr(a, q)) + if q == cx.path && (first && a.has(q) || !a.ever(q)) {
        cx.len
    } else {
        0
    }
    // RFC 9000 §8.2.4: a challenge that waits for its answer is abandoned on the path `asked` alone
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && #[trigger] restarts(tr(b, q), n) ==> asked == Some(q)
    &&& starts_by(a, b, asked is Some)
    &&& hist_ran(a, b)
}


/// The path that a step for `w` validates anew though a challenge is out there.
pub open spec fn asked_by(w: PathWhy) -> Option<PathId> {
    match w {
        PathWhy::Moved(q) => Some(q),
        _ => None,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
//# In response to an apparent migration, endpoints MUST validate the
//# previously active path using a PATH_CHALLENGE frame.
/// ... which a datagram's step does to the path that the connection leaves.
pub open spec fn asked_of(a: Paths, b: Paths) -> Option<PathId> {
    if b.active_spec() != a.active_spec() { Some(a.active_spec()) } else { None }
}

/// Nothing was abandoned, whichever path that could have been.
pub proof fn lemma_heard_any(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool, asked: Option<PathId>)
    requires
        paths_heard(a, b, evs, hs, cx, first, None),
    ensures
        paths_heard(a, b, evs, hs, cx, first, asked),
{
    reveal(paths_heard);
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

pub proof fn lemma_heard_same(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool, asked: Option<PathId>)
    requires
        tr_same(a, b),
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Challenge),
    ensures
        paths_heard(a, b, evs, hs, cx, first, asked),
{
    reveal(paths_heard);
    reveal(tr_same);
    lemma_hist_same(a, b);
    lemma_ev_chals_none(evs, cx.packets);
    assert(chals(tr(a, cx.path)) + Seq::<Seq<u8>>::empty() =~= chals(tr(a, cx.path)));
}

/// Packet `i` came under the ID it names.
pub proof fn lemma_heard_used(a: Paths, b: Paths, hs: PathId, cx: RxCx, i: int)
    requires
        0 <= i < cx.packets.len(),
        used_on(a, b, cx.path, cx.packets[i].dcid),
    ensures
        paths_heard(a, b, Seq::empty(), hs, cx, false, None),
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
    assert(hist_ran(a, b)) by {
        reveal(hist_ran);
        assert forall|q: PathId| !#[trigger] noted(a, b, q) by {}
    }
}

/// A step for a packet (`paths_step`) is the datagram's; for a PATH_RESPONSE, if it is one of its frames.
pub proof fn lemma_heard_step(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, w: PathWhy, i: nat, j: nat)
    requires
        paths_step(a, b, w, cx.now, cx.rand),
        forall|x: int| 0 <= x < evs.len() ==> !(#[trigger] evs[x] is Challenge),
        w is Packet || w is Moved || (w matches PathWhy::Response(x) && rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@))),
    ensures
        paths_heard(a, b, evs, hs, cx, false, asked_by(w)),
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
pub proof fn lemma_heard_one(a: Paths, b: Paths, id: PathId, e: AmpEv, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool, asked: Option<PathId>)
    requires
        tr(b, id) == tr(a, id).push(e),
        b.ever(id),
        forall|q: PathId| q != id ==> #[trigger] b.ever(q) == a.ever(q),
        forall|q: PathId| q != id && b.ever(q) ==> #[trigger] b.path(q) == a.path(q),
        path_ev_ok(e, id, evs, hs, cx),
        !(e is Started),
        is_note(e) ==> a.hist_spec().no_duplicates(),
        hist_by(a, b, id, e),
        e is Recv ==> first && a.has(id) || !a.ever(id),
        ev_chals(evs, cx.packets) == if e is Challenged {
            seq![e->Challenged_0@]
        } else {
            Seq::empty()
        },
    ensures
        paths_heard(a, b, evs, hs, cx, first, asked),
{
    reveal(paths_heard);
    let (t, u) = (tr(a, id), tr(b, id));
    assert forall|q: PathId| q != id implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.ever(q) == a.ever(q));
    }
    assert(u.drop_last() =~= t);
    lemma_hist_one(a, b, id, e);
    assert(chals(t) + Seq::<Seq<u8>>::empty() =~= chals(t));
    if let AmpEv::Challenged(x) = e {
        assert(chals(t) + seq![x@] =~= chals(t).push(x@));
    }
    assert(chals(u) == chals(t) + ev_chals(evs, cx.packets) || id != cx.path);
    assert(recv_sum(u) == recv_sum(t) + if e is Recv { e->Recv_0 } else { 0 });
}

pub proof fn lemma_heard_cat(a: Paths, b: Paths, c: Paths, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool, asked: Option<PathId>)
    requires
        paths_heard(a, b, e1, hs, cx, first, None),
        paths_heard(b, c, e2, hs, cx, false, asked),
        first ==> a.ever(cx.path) || !b.ever(cx.path),
    ensures
        paths_heard(a, c, e1 + e2, hs, cx, first, asked),
{
    reveal(paths_heard);
    lemma_starts_trans(a, b, c, false, asked is Some);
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
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() && #[trigger] restarts(tr(c, q), n) implies asked == Some(q) by {
        lemma_restarts_cut(tr(b, q), tr(c, q), n);
    }
    lemma_hist_trans(a, b, c);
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
pub proof fn lemma_heard_then(a: Paths, b: Paths, c: Paths, id: PathId, e: AmpEv, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool, asked: Option<PathId>)
    requires
        paths_heard(a, b, evs, hs, cx, first, asked),
        b.ever(id),
        c.ever(id),
        c.amp_trace(id) == b.amp_trace(id).push(e),
        forall|q: PathId| #[trigger] c.ever(q) == b.ever(q),
        forall|q: PathId| q != id ==> #[trigger] c.path(q) == b.path(q),
        path_ev_ok(e, id, evs, hs, cx),
        !(e is Recv) && !(e is Challenged) && !(e is Started),
        is_note(e) ==> b.hist_spec().no_duplicates(),
        hist_by(b, c, id, e),
    ensures
        paths_heard(a, c, evs, hs, cx, first, asked),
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
    lemma_hist_one(b, c, id, e);
    lemma_hist_trans(a, b, c);
    lemma_starts_trans(a, b, c, asked is Some, false);
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() && #[trigger] restarts(tr(c, q), n) implies asked == Some(q) by {
        lemma_restarts_cut(tr(b, q), tr(c, q), n);
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() implies path_ev_ok(#[trigger] tr(c, q)[n], q, evs, hs, cx) by {
        if n < tr(b, q).len() {
            assert(tr(c, q)[n] == tr(b, q)[n]);
        }
    }
    assert forall|q: PathId| recv_sum(#[trigger] tr(c, q)) == recv_sum(tr(b, q)) by {}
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
        SpecFrame::PathChallenge(x) => e matches AmpEv::Asked { data, padded, now: t } && data@ == x && t == now && padded == (n == 1200),
        _ => false,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient permits the migration, it MUST send subsequent
//# packets to the new peer address
/// The datagram goes on the path the connection is on, or only probes.
pub open spec fn on_active(a: Paths, d: SpecOutDatagram) -> bool {
    d.path == a.active_spec() || forall|i: int| 0 <= i < d.packets.len() ==> super::conn_paths::frames_probe((#[trigger] d.packets[i]).frames)
}

/// The paths' step over a poll that sent `r` at `now`: its path sent each PATH frame of the datagram and then the
/// datagram's bytes, nothing else happened to it, and nothing happened to any other path; no PATH frame is anywhere
/// else in the datagram. A poll that sent nothing did nothing to any path.
#[verifier::opaque]
pub open spec fn paths_sent(a: Paths, b: Paths, r: Option<SpecOutDatagram>, now: u64) -> bool {
    // RFC 9000 §9.3: only a packet moves the connection to another path
    b.active_spec() == a.active_spec() && b.hist_spec() == a.hist_spec() && match r {
        None => tr_same(a, b),
        Some(d) => {
            let (t, u, fs) = (tr(a, d.path), tr(b, d.path), path_frames(d));
            let n = out_datagram_len(d);
            &&& on_active(a, d)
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

/// A poll that sent nothing and left the table alone.
pub proof fn lemma_sent_none(a: Paths, now: u64)
    ensures
        paths_sent(a, a, None, now),
{
    reveal(paths_sent);
    lemma_tr_refl(a);
}

/// The frames owed on a path are no datagram: §8.1's count waits for the send.
pub proof fn lemma_owed_unsent(t: Seq<AmpEv>, p: SpecPath, padded: bool, now: u64)
    ensures
        sent_entries(t + owed_evs(p, padded, now)) == sent_entries(t),
{
    let es = owed_evs(p, padded, now);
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
        d.path == a.active_spec(),
        a.has(d.path),
        kept(a, b, d.path),
        b.hist_spec() == a.hist_spec(),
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
pub open spec fn owed_evs(p: SpecPath, padded: bool, now: u64) -> Seq<AmpEv> {
    p.responses.map_values(|x: [u8; 8]| AmpEv::Echoed(x)) + if p.owed {
        seq![AmpEv::Asked { data: (p.challenge->0).0, padded, now }]
    } else {
        Seq::empty()
    }
}

/// The datagram of the frames owed on its path (`fs`, taken from `a` to `m`), then charged (`b`).
pub proof fn lemma_sent_owed(a: Paths, m: Paths, b: Paths, d: SpecOutDatagram, padded: bool, now: u64)
    requires
        a.has(d.path),
        kept(a, m, d.path),
        kept(m, b, d.path),
        b.hist_spec() == a.hist_spec(),
        m.amp_trace(d.path) == a.amp_trace(d.path) + owed_evs(a.path(d.path), padded, now),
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
    let es = owed_evs(p, padded, now);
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
    assert(super::conn_paths::frames_probe(fs));
    assert forall|i: int| 0 <= i < fs.len() implies frame_out(#[trigger] u[t.len() + i], fs[i], now, out_datagram_len(d)) by {
        assert(u[t.len() + i] == es[i]);
    }
}

} // verus!
