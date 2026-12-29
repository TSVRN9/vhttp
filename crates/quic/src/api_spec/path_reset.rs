//! RFC 9000 §9.4: the congestion and RTT state a datagram resets is that of a path whose own trace says why
//! (`resets_traced`, a conjunct of `rx_paths_ok`, so of `conn_step_on_datagram`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use super::evict::path_slot;
#[cfg(verus_keep_ghost)]
use super::path_heard::{paths_heard, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use super::path_run::{val_run, val_step};
#[cfg(verus_keep_ghost)]
use crate::conn::{lemma_rx_rec_steps_unfold, rx_frame, rx_paths_ok, rx_rec_chain, rx_rec_ev_ok, rx_rec_steps, RecSt, RxCx, RxPaths, RxRecEv, RxRecReq};
#[cfg(verus_keep_ghost)]
use super::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::path::Paths;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values
/// Event `n` of a path, after its history `t` had become `u`, is the answer `x` that validated it: not validated before.
pub open spec fn validates_at(t: Seq<AmpEv>, u: Seq<AmpEv>, n: int, x: [u8; 8]) -> bool {
    &&& t.len() <= n < u.len()
    &&& u[n] == AmpEv::Answered(x)
    &&& !(val_run(u.take(n)).state is Validated)
}

/// Path `q`'s trace, from `a` to `b`, has it validated by a PATH_RESPONSE frame `j` of packet `i`.
pub open spec fn answered_by(a: Paths, b: Paths, q: PathId, packets: Seq<SpecPlain>, i: nat, j: nat) -> bool {
    exists|x: [u8; 8], n: int| #[trigger] validates_at(tr(a, q), tr(b, q), n, x)
        && rx_frame(packets, i, j) == Some(SpecFrame::PathResponse(x@))
}

/// The reset an event makes has its cause in its path's trace: a path the connection never had (a migration or a probe
/// took it), or one whose own challenge the PATH_RESPONSE answered.
pub open spec fn reset_traced(a: Paths, b: Paths, e: RxRecEv, packets: Seq<SpecPlain>) -> bool {
    match e {
        RxRecEv::AddPath(q) => !a.ever(q) && b.ever(q),
        RxRecEv::Validated(q, i, j) => answered_by(a, b, q, packets, i, j),
        _ => true,
    }
}

pub open spec fn resets_traced(a: Paths, b: Paths, evs: Seq<RxRecEv>, packets: Seq<SpecPlain>) -> bool {
    forall|x: int| 0 <= x < evs.len() ==> reset_traced(a, b, #[trigger] evs[x], packets)
}

/// The paths only went on.
pub open spec fn paths_grew(a: Paths, b: Paths) -> bool {
    &&& forall|q: PathId| #[trigger] a.ever(q) ==> b.ever(q)
    &&& forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q))
}

pub proof fn lemma_heard_grew(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool)
    requires
        paths_heard(a, b, evs, hs, cx, first),
    ensures
        paths_grew(a, b),
{
    reveal(paths_heard);
}

/// What was traced from `a` to `b` is traced from anywhere before `a` to anywhere after `b`.
pub proof fn lemma_resets_widen(a0: Paths, a: Paths, b: Paths, b1: Paths, evs: Seq<RxRecEv>, packets: Seq<SpecPlain>)
    requires
        paths_grew(a0, a),
        resets_traced(a, b, evs, packets),
        paths_grew(b, b1),
    ensures
        resets_traced(a0, b1, evs, packets),
{
    assert forall|x: int| 0 <= x < evs.len() implies reset_traced(a0, b1, #[trigger] evs[x], packets) by {
        assert(reset_traced(a, b, evs[x], packets));
        match evs[x] {
            RxRecEv::AddPath(q) => {
                assert(a0.ever(q) ==> a.ever(q));
            },
            RxRecEv::Validated(q, i, j) => {
                let (y, n) = choose|y: [u8; 8], n: int| #[trigger] validates_at(tr(a, q), tr(b, q), n, y)
                    && rx_frame(packets, i, j) == Some(SpecFrame::PathResponse(y@));
                assert(tr_grew(tr(a0, q), tr(a, q)));
                assert(tr_grew(tr(b, q), tr(b1, q)));
                assert(tr(b1, q)[n] == tr(b, q)[n]);
                assert(tr(b1, q).take(n) =~= tr(b, q).take(n));
                assert(validates_at(tr(a0, q), tr(b1, q), n, y));
            },
            _ => {},
        }
    }
}

pub proof fn lemma_resets_cat(a: Paths, b: Paths, c: Paths, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, packets: Seq<SpecPlain>)
    requires
        paths_grew(a, b),
        paths_grew(b, c),
        resets_traced(a, b, e1, packets),
        resets_traced(b, c, e2, packets),
    ensures
        resets_traced(a, c, e1 + e2, packets),
{
    assert(paths_grew(a, a)) by {
        assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(a, q)) by {}
    }
    assert(paths_grew(c, c)) by {
        assert forall|q: PathId| tr_grew(tr(c, q), #[trigger] tr(c, q)) by {}
    }
    lemma_resets_widen(a, a, b, c, e1, packets);
    lemma_resets_widen(a, b, c, c, e2, packets);
    let e = e1 + e2;
    assert forall|x: int| 0 <= x < e.len() implies reset_traced(a, c, #[trigger] e[x], packets) by {
        if x < e1.len() {
            assert(e[x] == e1[x]);
        } else {
            assert(e[x] == e2[x - e1.len()]);
        }
    }
}

/// The paths go on, and events that reset nothing follow.
pub proof fn lemma_resets_later(a: Paths, b: Paths, c: Paths, e: Seq<RxRecEv>, tail: Seq<RxRecEv>, packets: Seq<SpecPlain>)
    requires
        resets_traced(a, b, e, packets),
        paths_grew(b, c),
        forall|x: int| 0 <= x < tail.len() ==> !(#[trigger] tail[x] is AddPath) && !(tail[x] is Validated),
    ensures
        resets_traced(a, c, e + tail, packets),
{
    assert(paths_grew(a, a)) by {
        assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(a, q)) by {}
    }
    lemma_resets_widen(a, a, b, c, e, packets);
    let all = e + tail;
    assert forall|x: int| 0 <= x < all.len() implies reset_traced(a, c, #[trigger] all[x], packets) by {
        if x < e.len() {
            assert(all[x] == e[x]);
        } else {
            assert(all[x] == tail[x - e.len()]);
        }
    }
}

/// A history that went from not validated to validated, with no handshake event, holds the answer that did it.
pub proof fn lemma_validating(t: Seq<AmpEv>, u: Seq<AmpEv>) -> (n: int)
    requires
        tr_grew(t, u),
        !(val_run(t).state is Validated),
        val_run(u).state is Validated,
        forall|m: int| t.len() <= m < u.len() ==> !(#[trigger] u[m] is Validated),
    ensures
        t.len() <= n < u.len(),
        u[n] is Answered,
        !(val_run(u.take(n)).state is Validated),
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(t =~= u);
        assert(false);
    }
    let d = u.drop_last();
    let l = u.len() - 1;
    assert(u.take(l) =~= d);
    if val_run(d).state is Validated {
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] d[i] == t[i] by {
            assert(u[i] == t[i]);
        }
        assert forall|m: int| t.len() <= m < d.len() implies !(#[trigger] d[m] is Validated) by {
            assert(d[m] == u[m]);
        }
        let n = lemma_validating(t, d);
        assert(d[n] == u[n]);
        assert(d.take(n) =~= u.take(n));
        n
    } else {
        assert(!(u[l] is Validated));
        assert(val_run(u) == val_step(val_run(d), u.last()));
        l
    }
}

// ---- What the relation says of the state reset, whatever events it was met with.

/// Some path of slot `s` has, from `w.a` to `w.b`, a trace that says why its state is reset.
pub open spec fn slot_reset_traced(w: RxPaths, path: PathId, packets: Seq<SpecPlain>, s: PathId) -> bool {
    ||| path_slot(path) == s && !w.a.ever(path) && w.b.ever(path)
    ||| exists|q: PathId, i: nat, j: nat| path_slot(q) == s && #[trigger] answered_by(w.a, w.b, q, packets, i, j)
}

/// An event that reset nothing of slot `s`'s keeps its epoch.
proof fn lemma_ev_epoch(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: crate::api::recovery::AckTp, at: PathId, s: PathId)
    requires
        rx_rec_ev_ok(o, n, e, path, packets, now, tp, at),
        o.v.cc.contains_key(s),
        e matches RxRecEv::AddPath(q) ==> path_slot(q) != s,
        e matches RxRecEv::Validated(q, _, _) ==> path_slot(q) != s,
    ensures
        n.v.cc.contains_key(s),
        n.v.cc[s].epoch == o.v.cc[s].epoch,
{
    if let RxRecEv::Ack(i, j) = e {
        let a = rx_frame(packets, i, j)->0->Ack_0;
        let k = packets[i as int].kind;
        let (m1, cnt) = choose|m1: SpecRecovery, cnt: nat| #[trigger] crate::conn::rec_acked_batches(o.v, m1, k, a, cnt) && if cnt == 0 {
            n.v == o.v
        } else {
            crate::conn::rec_ack_after(m1, n.v, k, a, now, tp, o.v.backlog.len())
        };
        lemma_batches_cc(o.v, m1, k, a, cnt);
    }
}

proof fn lemma_batches_cc(o: SpecRecovery, m: SpecRecovery, k: PacketKind, a: crate::ack::SpecAck, cnt: nat)
    requires
        crate::conn::rec_acked_batches(o, m, k, a, cnt),
    ensures
        m.cc == o.cc,
    decreases cnt,
{
    if cnt > 0 {
        let (mid, recs) = choose|mid: SpecRecovery, recs: Seq<SpecRecord>|
            {
                &&& crate::conn::rec_acked_batches(o, mid, k, a, (cnt - 1) as nat)
                &&& recs.len() > 0
                &&& forall|x: int| 0 <= x < recs.len() ==> crate::ack::ack_contains(a, #[trigger] recs[x].pn)
                &&& #[trigger] crate::api::recovery::rec_step_push(mid, m, k, false, recs, 0)
            };
        lemma_batches_cc(o, mid, k, a, (cnt - 1) as nat);
    }
}

proof fn lemma_chain_epoch(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, t: Seq<RecSt>, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: crate::api::recovery::AckTp, at: PathId, req: RxRecReq, w: RxPaths, s: PathId, x: int)
    requires
        rx_rec_chain(o, n, evs, t, path, packets, now, tp, at, req),
        resets_traced(w.a, w.b, evs, packets),
        o.v.cc.contains_key(s),
        !slot_reset_traced(w, path, packets, s),
        0 <= x <= evs.len(),
    ensures
        t[x].v.cc.contains_key(s),
        t[x].v.cc[s].epoch == o.v.cc[s].epoch,
    decreases x,
{
    if x > 0 {
        lemma_chain_epoch(o, n, evs, t, path, packets, now, tp, at, req, w, s, x - 1);
        let e = evs[x - 1];
        assert(rx_rec_ev_ok(t[x - 1], t[x - 1 + 1], e, path, packets, now, tp, at));
        assert(reset_traced(w.a, w.b, e, packets));
        if let RxRecEv::Validated(q, i, j) = e {
            assert(answered_by(w.a, w.b, q, packets, i, j));
        }
        lemma_ev_epoch(t[x - 1], t[x], e, path, packets, now, tp, at, s);
    }
}

/// RFC 9000 §9.4: a path's congestion and RTT state that a datagram reset (a new epoch of its slot) is that of the path
/// it came on, new to the connection, or of a path whose trace has its own challenge answered by one of the
/// datagram's PATH_RESPONSEs, first validating it.
pub proof fn theorem_reset_traced_rfc9000_9_4(
    o: SpecRecovery,
    n: SpecRecovery,
    ol: super::ld_run::LdRun,
    nl: super::ld_run::LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: crate::api::recovery::AckTp,
    req: RxRecReq,
    w: RxPaths,
    s: PathId,
)
    requires
        rx_rec_steps(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w),
        o.cc.contains_key(s),
        n.cc[s].epoch != o.cc[s].epoch,
    ensures
        slot_reset_traced(w, path, packets, s),
{
    lemma_rx_rec_steps_unfold(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w);
    let (ro, rn) = (RecSt { v: o, ld: ol, active: w.a.active_spec() }, RecSt { v: n, ld: nl, active: w.b.active_spec() });
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(ro, rn, evs, t, path, packets, now, tp, w.a.active_spec(), req)
        && rx_paths_ok(w, evs, path, packets, now, tp);
    if !slot_reset_traced(w, path, packets, s) {
        lemma_chain_epoch(ro, rn, evs, t, path, packets, now, tp, w.a.active_spec(), req, w, s, evs.len() as int);
        assert(t[evs.len() as int] == rn);
    }
}

/// Critic: a server that reset slot `s` while no trace says why (another path's state, or no validation and no new path
/// at all) does not meet the datagram's relation, with any events.
pub proof fn lemma_reset_untraced_rejects(
    o: SpecRecovery,
    n: SpecRecovery,
    ol: super::ld_run::LdRun,
    nl: super::ld_run::LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: crate::api::recovery::AckTp,
    req: RxRecReq,
    w: RxPaths,
    s: PathId,
)
    requires
        o.cc.contains_key(s),
        n.cc[s].epoch != o.cc[s].epoch,
        // No trace gained anything: nothing validated, no path new.
        forall|q: PathId| #[trigger] tr(w.b, q) == tr(w.a, q),
        forall|q: PathId| #[trigger] w.b.ever(q) == w.a.ever(q),
    ensures
        !rx_rec_steps(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w),
{
    if rx_rec_steps(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w) {
        theorem_reset_traced_rfc9000_9_4(o, n, ol, nl, path, packets, now, tp, req, w, s);
        assert forall|q: PathId, i: nat, j: nat| !#[trigger] answered_by(w.a, w.b, q, packets, i, j) by {
            assert(tr(w.b, q) == tr(w.a, q));
        }
        assert(w.b.ever(path) == w.a.ever(path));
    }
}

} // verus!
