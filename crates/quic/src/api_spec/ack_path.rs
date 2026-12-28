//! RFC 9002 §5.3, §6.1.2: the time threshold an ACK frame's loss pass takes is that of the path the server was sending on
//! when it processed the frame (`acks_active`, a conjunct of `rx_paths_ok`, so of `conn_step_on_datagram`; `passes_on`, a
//! conjunct of the ACK event's `rx_rec_ev_ok`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::ld_run::{LdAct, LdStep};
#[cfg(verus_keep_ghost)]
use crate::conn::{lemma_rx_rec_steps_unfold, pos_lt, rx_frame, rx_paths_ok, rx_rec_chain, rx_rec_ev_ok, rx_rec_steps, RecSt, RxPaths, RxRecEv, RxRecReq};
#[cfg(verus_keep_ghost)]
use super::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use super::evict::path_slot;
#[cfg(verus_keep_ghost)]
use super::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;

verus! {

/// Every loss pass and loss time among the steps of `s` from `from` on is path `q`'s.
#[verifier::opaque]
pub open spec fn passes_on(s: Seq<LdStep>, from: int, q: PathId) -> bool {
    forall|x: int| from <= x < s.len() ==> match (#[trigger] s[x]).act {
        LdAct::Lost { q: q2, .. } => q2 == q,
        LdAct::LossTime { q: q2, .. } => q2 == q,
        _ => true,
    }
}

/// Path `q` may be the active one at frame `j` of packet `i` of the datagram `packets`, which came on `path` to a
/// connection sending on `a0`: it is `a0`; or an earlier frame is a NEW_CONNECTION_ID, which moves the connection to
/// another path when it leaves the active one no connection ID (`Connection::rewrite_active`); or an earlier 1-RTT packet
/// moved it to the datagram's path (RFC 9000 §9.3).
pub open spec fn active_at(a0: PathId, path: PathId, packets: Seq<SpecPlain>, i: int, j: int, q: PathId) -> bool {
    ||| q == a0
    ||| exists|i2: int, j2: int| 0 <= i2 < packets.len() && 0 <= j2 < packets[i2].frames.len() && pos_lt((i2, j2), (i, j))
        && #[trigger] packets[i2].frames[j2] is NewConnectionId
    ||| q == path && exists|i2: int| 0 <= i2 < i && i2 < packets.len() && (#[trigger] packets[i2]).kind is OneRtt
}

/// Each ACK frame's event names a path that may have been active at its frame.
pub open spec fn acks_active(a0: PathId, path: PathId, packets: Seq<SpecPlain>, evs: Seq<RxRecEv>) -> bool {
    forall|x: int| 0 <= x < evs.len() ==> (#[trigger] evs[x] matches RxRecEv::Ack(i, j, q)
        ==> active_at(a0, path, packets, i as int, j as int, q))
}

/// The path active at `(i, j)` from `a0` is `s`, and `q` may be from `s` at `(i2, j2)`, no earlier: it may be from `a0`.
pub proof fn lemma_active_trans(a0: PathId, path: PathId, packets: Seq<SpecPlain>, i: int, j: int, s: PathId, i2: int, j2: int, q: PathId)
    requires
        active_at(a0, path, packets, i, j, s),
        active_at(s, path, packets, i2, j2, q),
        i < i2 || i == i2 && j <= j2,
    ensures
        active_at(a0, path, packets, i2, j2, q),
{
    if q == s && s != a0 {
        if exists|x: int, y: int| 0 <= x < packets.len() && 0 <= y < packets[x].frames.len() && pos_lt((x, y), (i, j))
            && #[trigger] packets[x].frames[y] is NewConnectionId {
            let (x, y) = choose|x: int, y: int| 0 <= x < packets.len() && 0 <= y < packets[x].frames.len() && pos_lt((x, y), (i, j))
                && #[trigger] packets[x].frames[y] is NewConnectionId;
            assert(pos_lt((x, y), (i2, j2)));
        } else {
            let x = choose|x: int| 0 <= x < i && x < packets.len() && (#[trigger] packets[x]).kind is OneRtt;
            assert(0 <= x < i2);
        }
    }
}

/// `e2`'s events, taken once the connection sends on `s` at `(i, j)` of a datagram begun on `a0`, follow `e1`'s.
pub proof fn lemma_acks_cat(a0: PathId, path: PathId, packets: Seq<SpecPlain>, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, i: int, j: int, s: PathId)
    requires
        acks_active(a0, path, packets, e1),
        acks_active(s, path, packets, e2),
        active_at(a0, path, packets, i, j, s),
        forall|x: int| 0 <= x < e2.len() ==> (#[trigger] e2[x] matches RxRecEv::Ack(i2, j2, _) ==> i < i2 || i == i2 && j <= j2),
    ensures
        acks_active(a0, path, packets, e1 + e2),
{
    let e = e1 + e2;
    assert forall|x: int| 0 <= x < e.len() implies (#[trigger] e[x] matches RxRecEv::Ack(i2, j2, q)
        ==> active_at(a0, path, packets, i2 as int, j2 as int, q)) by {
        if x < e1.len() {
            assert(e[x] == e1[x]);
        } else {
            assert(e[x] == e2[x - e1.len()]);
            if let RxRecEv::Ack(i2, j2, q) = e[x] {
                lemma_active_trans(a0, path, packets, i, j, s, i2 as int, j2 as int, q);
            }
        }
    }
}

/// The path a loss pass or a loss time is taken by.
pub open spec fn pass_of(act: LdAct) -> Option<PathId> {
    match act {
        LdAct::Lost { q, .. } => Some(q),
        LdAct::LossTime { q, .. } => Some(q),
        _ => None,
    }
}

/// One of the ACK events of `evs` took its loss pass by slot `s`'s path.
spec fn ack_passed(packets: Seq<SpecPlain>, evs: Seq<RxRecEv>, s: PathId) -> bool {
    exists|y: int| 0 <= y < evs.len() && (#[trigger] evs[y] matches RxRecEv::Ack(i, j, q)
        && rx_frame(packets, i, j) matches Some(SpecFrame::Ack(_)) && path_slot(q) == s)
}

/// An event's loss passes are its ACK frame's, by its path.
proof fn lemma_ev_passes(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, z: int)
    requires
        rx_rec_ev_ok(o, n, e, path, packets, now, tp),
        o.ld.steps.len() <= z < n.ld.steps.len(),
        pass_of(n.ld.steps[z].act) is Some,
    ensures
        e matches RxRecEv::Ack(i, j, q) && rx_frame(packets, i, j) matches Some(SpecFrame::Ack(_))
            && pass_of(n.ld.steps[z].act) == Some(path_slot(q)),
{
    if let RxRecEv::Ack(i, j, q) = e {
        reveal(passes_on);
        assert(pass_of(n.ld.steps[z].act) == Some(path_slot(q)));
    }
}

proof fn lemma_chain_passes(evs: Seq<RxRecEv>, t: Seq<RecSt>, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, y: int)
    requires
        t.len() == evs.len() + 1,
        forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, tp),
        0 <= y <= evs.len(),
    ensures
        t[y].ld.grew(t[0].ld),
        forall|z: int| t[0].ld.steps.len() <= z < t[y].ld.steps.len() && pass_of((#[trigger] t[y].ld.steps[z]).act) is Some
            ==> ack_passed(packets, evs, pass_of(t[y].ld.steps[z].act)->0),
    decreases y,
{
    reveal(LdRun::grew);
    if y == 0 {
        super::ld_run::lemma_grew_refl(t[0].ld);
    } else {
        lemma_chain_passes(evs, t, path, packets, now, tp, y - 1);
        let (o, n) = (t[y - 1], t[y]);
        let e = evs[y - 1];
        assert(rx_rec_ev_ok(t[y - 1], t[y - 1 + 1], e, path, packets, now, tp));
        super::ld_marks::lemma_ev_grew(o, n, e, path, packets, now, tp);
        super::ld_run::lemma_grew_trans(t[0].ld, o.ld, n.ld);
        assert forall|z: int| t[0].ld.steps.len() <= z < n.ld.steps.len() && pass_of((#[trigger] n.ld.steps[z]).act) is Some
            implies ack_passed(packets, evs, pass_of(n.ld.steps[z].act)->0) by {
            if z < o.ld.steps.len() {
                assert(n.ld.steps.subrange(0, o.ld.steps.len() as int)[z] == o.ld.steps[z]);
            } else {
                lemma_ev_passes(o, n, e, path, packets, now, tp, z);
                assert(evs[y - 1] == e);
            }
        }
    }
}

/// RFC 9002 §5.3, §6.1.2: every loss pass and loss time a datagram's recovery takes (step `x` of the history) is by
/// the time threshold of a path `q` that may have been active at one of its ACK frames: the path the server was
/// sending on before the datagram, unless an earlier frame or packet of it could have moved it (`active_at`).
pub proof fn theorem_ack_threshold_path_rfc9002_6_1_2(
    o: SpecRecovery,
    n: SpecRecovery,
    ol: LdRun,
    nl: LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    req: RxRecReq,
    w: RxPaths,
    x: int,
)
    requires
        rx_rec_steps(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w),
        ol.steps.len() <= x < nl.steps.len(),
        pass_of(nl.steps[x].act) is Some,
    ensures
        exists|i: nat, j: nat, q: PathId|
            rx_frame(packets, i, j) matches Some(SpecFrame::Ack(_))
                && #[trigger] active_at(w.a.active_spec(), path, packets, i as int, j as int, q)
                && pass_of(nl.steps[x].act) == Some(path_slot(q)),
{
    lemma_rx_rec_steps_unfold(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w);
    let (ro, rn) = (RecSt { v: o, ld: ol }, RecSt { v: n, ld: nl });
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(ro, rn, evs, t, path, packets, now, tp, req)
        && rx_paths_ok(w, evs, path, packets, now, tp);
    lemma_chain_passes(evs, t, path, packets, now, tp, evs.len() as int);
    assert(t[evs.len() as int] == rn);
    let s = pass_of(nl.steps[x].act)->0;
    assert(ack_passed(packets, evs, s));
    let y = choose|y: int| 0 <= y < evs.len() && (#[trigger] evs[y] matches RxRecEv::Ack(i, j, q)
        && rx_frame(packets, i, j) matches Some(SpecFrame::Ack(_)) && path_slot(q) == s);
    if let RxRecEv::Ack(i, j, q) = evs[y] {
        assert(active_at(w.a.active_spec(), path, packets, i as int, j as int, q));
    }
}

/// Critic: in a datagram of one packet with no NEW_CONNECTION_ID, a server that took a loss pass or a loss time by
/// any path but the one it was sending on (another slot) does not meet the datagram's relation, with any events.
pub proof fn lemma_ack_other_path_rejects(
    o: SpecRecovery,
    n: SpecRecovery,
    ol: LdRun,
    nl: LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    req: RxRecReq,
    w: RxPaths,
    x: int,
)
    requires
        packets.len() == 1,
        forall|j: int| 0 <= j < packets[0].frames.len() ==> !(#[trigger] packets[0].frames[j] is NewConnectionId),
        ol.steps.len() <= x < nl.steps.len(),
        pass_of(nl.steps[x].act) is Some,
        pass_of(nl.steps[x].act) != Some(path_slot(w.a.active_spec())),
    ensures
        !rx_rec_steps(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w),
{
    if rx_rec_steps(Some(o), Some(n), ol, nl, path, packets, now, tp, req, w) {
        theorem_ack_threshold_path_rfc9002_6_1_2(o, n, ol, nl, path, packets, now, tp, req, w, x);
        let a0 = w.a.active_spec();
        assert forall|i: nat, j: nat, q: PathId| rx_frame(packets, i, j) is Some
            && #[trigger] active_at(a0, path, packets, i as int, j as int, q) implies q == a0 by {
            assert(i == 0);
        }
    }
}

} // verus!
