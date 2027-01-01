//! What RFC 9002 says of a connection's whole loss recovery, proved of every history `ld_ok` allows (`ld_run`), so of every
//! connection (`conn_ld_ok`). Each theorem is an induction over the steps: none is a fact about one call.
use super::ld_run::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::SpecRecord;
use crate::datagram::PathId;
use crate::payload::PacketKind;
use crate::rec_link::{recs_fit, store_link};
use vstd::prelude::*;

verus! {

/// Step `i` of `r` is allowed.
pub proof fn lemma_at(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        ready(r.steps.take(i), r.steps[i].act),
        ld_step(r.at(i), r.steps[i].act, r.at(i + 1)),
        forall|k: PacketKind| #[trigger] numbered(r.steps.take(i + 1), k) == numbered_by(r.steps[i].act, k, numbered(r.steps.take(i), k)),
{
    reveal(ld_ok);
    reveal_with_fuel(numbered, 2);
    assert(r.steps[i] == r.steps[i]);
    assert(r.steps.take(i + 1).drop_last() =~= r.steps.take(i));
    assert(r.steps.take(i + 1).last() == r.steps[i]);
}

/// Packet number `pn` of space `k` is spent after `m` steps: no packet will be sent under it.
pub open spec fn spent(r: LdRun, m: int, k: PacketKind, pn: u64) -> bool {
    pn + (if numbered(r.steps.take(m), k) { 2int } else { 1 }) <= r.at(m).next[sp(k)]
}

pub open spec fn shaped(s: LdState) -> bool {
    s.fl.len() == 3 && s.la.len() == 3 && s.next.len() == 3 && s.mark.len() == 3
}

pub proof fn lemma_shaped(r: LdRun, m: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
    ensures
        shaped(r.at(m)),
    decreases m,
{
    if m > 0 {
        lemma_shaped(r, m - 1);
        lemma_at(r, m - 1);
    }
}

/// A number spent stays spent.
pub proof fn lemma_spent(r: LdRun, i: int, m: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i <= m <= r.steps.len(),
        spent(r, i, k, pn),
    ensures
        spent(r, m, k, pn),
    decreases m - i,
{
    if i < m {
        lemma_spent(r, i, m - 1, k, pn);
        lemma_shaped(r, m - 1);
        lemma_at(r, m - 1);
    }
}

/// Step `i` sent `p` of space `k` in flight.
pub open spec fn sent_at(r: LdRun, i: int, k: PacketKind, p: SpecRecord) -> bool {
    0 <= i < r.steps.len() && (r.steps[i].act matches LdAct::Sent { k: k2, r: p2, .. } && k2 == k && p2 == p)
}

pub proof fn lemma_sent_spent(r: LdRun, i: int, k: PacketKind, p: SpecRecord)
    requires
        ld_ok(r),
        sent_at(r, i, k, p),
    ensures
        numbered(r.steps.take(i), k),
        p.pn + 1 == r.at(i).next[sp(k)],
        spent(r, i + 1, k, p.pn),
{
    lemma_shaped(r, i);
    lemma_at(r, i);
}

/// Over the whole connection, packets in flight of one space go out under strictly increasing numbers.
pub proof fn theorem_sent_once(r: LdRun, i: int, j: int, k: PacketKind, p: SpecRecord, q: SpecRecord)
    requires
        ld_ok(r),
        sent_at(r, i, k, p),
        sent_at(r, j, k, q),
        i < j,
    ensures
        p.pn < q.pn,
{
    lemma_sent_spent(r, i, k, p);
    lemma_spent(r, i + 1, j, k, p.pn);
    lemma_sent_spent(r, j, k, q);
}

/// `p` and `q` are one packet: only the note that it follows an acknowledged one can differ.
pub open spec fn same_packet(p: SpecRecord, q: SpecRecord) -> bool {
    after_acked(p) == after_acked(q)
}

/// Where packet `x` in flight in space `k` after `act` was before it.
spec fn came(a: LdState, act: LdAct, k: PacketKind, x: int) -> int {
    match act {
        LdAct::Acked { k: k2, i, j, .. } => if sp(k2) != sp(k) || x < i { x } else { x - i + j },
        LdAct::Lost { k: k2, n, .. } => if sp(k2) == sp(k) { x + n } else { x },
        LdAct::Evicted { k: k2, .. } => if sp(k2) == sp(k) && x >= 1 { x + evict_n(a, k2) } else { x },
        _ => x,
    }
}

/// `act` sent packet `x` of space `k`, the last in flight after it.
spec fn fresh(a: LdState, act: LdAct, k: PacketKind, x: int) -> bool {
    act is Sent && act->Sent_k == k && x == a.fl[sp(k)].len()
}

/// `lemma_came` of a packet sent.
proof fn lemma_came_sent(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        shaped(a),
        act is Sent,
    ensures
        forall|x: int| 0 <= x < b.fl[sp(k)].len() && !fresh(a, act, k, x) ==> 0 <= came(a, act, k, x) < a.fl[sp(k)].len()
            && same_packet(a.fl[sp(k)][came(a, act, k, x)], #[trigger] b.fl[sp(k)][x]),
        forall|x: int| 0 <= x < b.fl[sp(k)].len() && fresh(a, act, k, x) ==> (#[trigger] b.fl[sp(k)][x]) == act->Sent_r,
        act is Sent && act->Sent_k == k ==> forall|x: int| 0 <= x < a.fl[sp(k)].len() ==> (#[trigger] a.fl[sp(k)][x]).pn < act->Sent_r.pn,
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    hide(may_send);
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
}

/// `s` without `[i, j)`, as an acknowledgement leaves it: each packet left was in `s`.
proof fn lemma_cut_kept(s: Seq<SpecRecord>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        ({
            let t = s.subrange(0, i) + first_after_acked(s.subrange(j, s.len() as int));
            &&& t.len() == s.len() - j + i
            &&& forall|x: int| 0 <= x < t.len() ==> same_packet(s[if x < i { x } else { x - i + j }], #[trigger] t[x])
        }),
{
    let r = s.subrange(j, s.len() as int);
    let t = s.subrange(0, i) + first_after_acked(r);
    assert forall|x: int| 0 <= x < t.len() implies same_packet(s[if x < i { x } else { x - i + j }], #[trigger] t[x]) by {
        if x >= i {
            assert(r[x - i] == s[x - i + j]);
        }
    }
}

/// `lemma_came` of packets acknowledged.
#[verifier::spinoff_prover]
proof fn lemma_came_acked(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        shaped(a),
        act is Acked,
    ensures
        forall|x: int| 0 <= x < b.fl[sp(k)].len() && !fresh(a, act, k, x) ==> 0 <= came(a, act, k, x) < a.fl[sp(k)].len()
            && same_packet(a.fl[sp(k)][came(a, act, k, x)], #[trigger] b.fl[sp(k)][x]),
        forall|x: int| 0 <= x < b.fl[sp(k)].len() && fresh(a, act, k, x) ==> (#[trigger] b.fl[sp(k)][x]) == act->Sent_r,
        act is Sent && act->Sent_k == k ==> forall|x: int| 0 <= x < a.fl[sp(k)].len() ==> (#[trigger] a.fl[sp(k)][x]).pn < act->Sent_r.pn,
{
    hide(detected);
    hide(first_after_acked);
    let (k2, i, j) = (act->Acked_k, act->Acked_i, act->Acked_j);
    let s = a.fl[sp(k2)];
    lemma_cut_kept(s, i, j);
    if sp(k2) == sp(k) {
        assert(b.fl[sp(k)] == s.subrange(0, i) + first_after_acked(s.subrange(j, s.len() as int)));
    } else {
        assert(b.fl[sp(k)] == a.fl[sp(k)]);
    }
}

/// `lemma_came` of any other act.
#[verifier::spinoff_prover]
proof fn lemma_came_kept(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        shaped(a),
        !(act is Sent),
        !(act is Acked),
    ensures
        forall|x: int| 0 <= x < b.fl[sp(k)].len() && !fresh(a, act, k, x) ==> 0 <= came(a, act, k, x) < a.fl[sp(k)].len()
            && same_packet(a.fl[sp(k)][came(a, act, k, x)], #[trigger] b.fl[sp(k)][x]),
        forall|x: int| 0 <= x < b.fl[sp(k)].len() && fresh(a, act, k, x) ==> (#[trigger] b.fl[sp(k)][x]) == act->Sent_r,
        act is Sent && act->Sent_k == k ==> forall|x: int| 0 <= x < a.fl[sp(k)].len() ==> (#[trigger] a.fl[sp(k)][x]).pn < act->Sent_r.pn,
{
    hide(rec_step_sent);
    hide(rec_step_push);
    hide(rec_step_discard);
    hide(rec_act);
    hide(may_send);
    hide(acked_step);
    hide(detected);
    if let LdAct::Evicted { k: k2, .. } = act {
        lemma_evict_recs(a.fl[sp(k2)], evict_n(a, k2));
    }
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
}

/// What is in flight after a step was before it, or was sent by it.
#[verifier::spinoff_prover]
proof fn lemma_came(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        shaped(a),
    ensures
        forall|x: int| 0 <= x < b.fl[sp(k)].len() && !fresh(a, act, k, x) ==> 0 <= came(a, act, k, x) < a.fl[sp(k)].len()
            && same_packet(a.fl[sp(k)][came(a, act, k, x)], #[trigger] b.fl[sp(k)][x]),
        forall|x: int| 0 <= x < b.fl[sp(k)].len() && fresh(a, act, k, x) ==> (#[trigger] b.fl[sp(k)][x]) == act->Sent_r,
        act is Sent && act->Sent_k == k ==> forall|x: int| 0 <= x < a.fl[sp(k)].len() ==> (#[trigger] a.fl[sp(k)][x]).pn < act->Sent_r.pn,
{
    if act is Sent {
        lemma_came_sent(a, act, b, k);
    } else if act is Acked {
        lemma_came_acked(a, act, b, k);
    } else {
        lemma_came_kept(a, act, b, k);
    }
    assert forall|x: int| 0 <= x < b.fl[sp(k)].len() && !fresh(a, act, k, x) implies 0 <= came(a, act, k, x) < a.fl[sp(k)].len()
        && same_packet(a.fl[sp(k)][came(a, act, k, x)], #[trigger] b.fl[sp(k)][x]) by {
        let t = b.fl[sp(k)][x];
        assert(0 <= came(a, act, k, x));
        assert(came(a, act, k, x) < a.fl[sp(k)].len());
        assert(same_packet(a.fl[sp(k)][came(a, act, k, x)], t));
    }
}

pub open spec fn in_order(s: Seq<SpecRecord>) -> bool {
    forall|x: int, y: int| 0 <= x < y < s.len() ==> (#[trigger] s[x]).pn < (#[trigger] s[y]).pn
}

/// The packets of space `k` in flight after `m` steps: in number order, each spent, each sent before.
pub proof fn lemma_flight(r: LdRun, m: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
    ensures
        in_order(r.at(m).fl[sp(k)]),
        forall|x: int| 0 <= x < r.at(m).fl[sp(k)].len() ==> spent(r, m, k, (#[trigger] r.at(m).fl[sp(k)][x]).pn),
        forall|x: int| 0 <= x < r.at(m).fl[sp(k)].len() ==> sent_before(r, m, k, #[trigger] r.at(m).fl[sp(k)][x]),
    decreases m,
{
    hide(ld_step);
    if m > 0 {
        let i = m - 1;
        lemma_flight(r, i, k);
        lemma_shaped(r, i);
        lemma_at(r, i);
        let act = r.steps[i].act;
        lemma_came(r.at(i), act, r.at(m), k);
        let (s, t) = (r.at(i).fl[sp(k)], r.at(m).fl[sp(k)]);
        assert forall|x: int| 0 <= x < t.len() implies spent(r, m, k, (#[trigger] t[x]).pn) && sent_before(r, m, k, t[x]) by {
            if fresh(r.at(i), act, k, x) {
                assert(sent_at(r, i, k, t[x]));
                lemma_sent_spent(r, i, k, t[x]);
            } else {
                let y = came(r.at(i), act, k, x);
                assert(same_packet(s[y], t[x]));
                lemma_spent(r, i, m, k, s[y].pn);
                let (j, p) = choose|j: int, p: SpecRecord| 0 <= j < i && #[trigger] sent_at(r, j, k, p) && same_packet(p, s[y]);
                assert(sent_at(r, j, k, p) && same_packet(p, t[x]));
            }
        }
        assert forall|x: int, y: int| 0 <= x < y < t.len() implies (#[trigger] t[x]).pn < (#[trigger] t[y]).pn by {
            if fresh(r.at(i), act, k, x) {
                assert(!fresh(r.at(i), act, k, y));
                assert(same_packet(s[came(r.at(i), act, k, y)], t[y]));
                assert(false);
            }
            assert(same_packet(s[came(r.at(i), act, k, x)], t[x]));
            if !fresh(r.at(i), act, k, y) {
                assert(same_packet(s[came(r.at(i), act, k, y)], t[y]));
                assert(came(r.at(i), act, k, x) < came(r.at(i), act, k, y)) by { lemma_came_order(r.at(i), act, r.at(m), k, x, y); }
            }
        }
    }
}

proof fn lemma_came_order(a: LdState, act: LdAct, b: LdState, k: PacketKind, x: int, y: int)
    requires
        ld_step(a, act, b),
        x < y,
    ensures
        came(a, act, k, x) < came(a, act, k, y),
{
}

/// `p` of space `k` was sent before step `m`.
pub open spec fn sent_before(r: LdRun, m: int, k: PacketKind, p: SpecRecord) -> bool {
    exists|j: int, q: SpecRecord| 0 <= j < m && #[trigger] sent_at(r, j, k, q) && same_packet(q, p)
}

/// Step `i` detected packet `pn` of space `k`: acknowledged, lost, or given up for a probe.
pub open spec fn detected_at(r: LdRun, i: int, k: PacketKind, x: int) -> bool {
    let n = r.at(i).fl[sp(k)].len();
    &&& 0 <= i < r.steps.len()
    &&& 0 <= x < n
    &&& match r.steps[i].act {
        LdAct::Acked { k: k2, i: a, j: b, .. } => k2 == k && a <= x < b,
        LdAct::Lost { k: k2, n: c, .. } => k2 == k && x < c,
        LdAct::Evicted { k: k2, .. } => k2 == k && 1 <= x < 1 + evict_n(r.at(i), k2),
        _ => false,
    }
}

/// `pn` of space `k` is spent and not in flight.
pub open spec fn absent(r: LdRun, m: int, k: PacketKind, pn: u64) -> bool {
    &&& spent(r, m, k, pn)
    &&& forall|x: int| 0 <= x < r.at(m).fl[sp(k)].len() ==> (#[trigger] r.at(m).fl[sp(k)][x]).pn != pn
}

pub proof fn lemma_absent(r: LdRun, i: int, m: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i <= m <= r.steps.len(),
        absent(r, i, k, pn),
    ensures
        absent(r, m, k, pn),
    decreases m - i,
{
    if i < m {
        let l = m - 1;
        lemma_absent(r, i, l, k, pn);
        lemma_spent(r, l, m, k, pn);
        lemma_shaped(r, l);
        lemma_at(r, l);
        let (s, t) = (r.at(l).fl[sp(k)], r.at(m).fl[sp(k)]);
        lemma_came(r.at(l), r.steps[l].act, r.at(m), k);
        assert forall|x: int| 0 <= x < t.len() implies (#[trigger] t[x]).pn != pn by {
            if !fresh(r.at(l), r.steps[l].act, k, x) {
                assert(s[came(r.at(l), r.steps[l].act, k, x)].pn == t[x].pn);
            }
        }
    }
}

/// The step that detected a packet took it out of flight.
proof fn lemma_gone(r: LdRun, i: int, k: PacketKind, x: int)
    requires
        ld_ok(r),
        detected_at(r, i, k, x),
    ensures
        absent(r, i + 1, k, r.at(i).fl[sp(k)][x].pn),
        i + 1 <= r.steps.len(),
{
    let (s, t) = (r.at(i).fl[sp(k)], r.at(i + 1).fl[sp(k)]);
    let pn = s[x].pn;
    lemma_flight(r, i, k);
    lemma_spent(r, i, i + 1, k, pn);
    lemma_shaped(r, i);
    lemma_at(r, i);
    let act = r.steps[i].act;
    lemma_came(r.at(i), act, r.at(i + 1), k);
    assert forall|z: int| 0 <= z < t.len() implies (#[trigger] t[z]).pn != pn by {
        let w = came(r.at(i), act, k, z);
        assert(!fresh(r.at(i), act, k, z));
        assert(same_packet(s[w], t[z]));
        assert(w != x);
        if w < x {
            assert(s[w].pn < s[x].pn);
        } else {
            assert(s[x].pn < s[w].pn);
        }
    }
}

/// A packet's fate is decided once over the whole connection: never acknowledged and lost, never twice either.
pub proof fn theorem_detected_once(r: LdRun, i: int, j: int, k: PacketKind, x: int, y: int)
    requires
        ld_ok(r),
        detected_at(r, i, k, x),
        detected_at(r, j, k, y),
        i < j,
    ensures
        r.at(i).fl[sp(k)][x].pn != r.at(j).fl[sp(k)][y].pn,
{
    let pn = r.at(i).fl[sp(k)][x].pn;
    lemma_gone(r, i, k, x);
    lemma_absent(r, i + 1, j, k, pn);
}

/// Before step `m`, an ACK frame of space `k` named `l` as its Largest Acknowledged.
pub open spec fn named_before(r: LdRun, m: int, k: PacketKind, l: u64) -> bool {
    exists|j: int| 0 <= j < m && #[trigger] named_at(r, j, k, l)
}

pub open spec fn named_at(r: LdRun, j: int, k: PacketKind, l: u64) -> bool {
    r.steps[j].act matches LdAct::Named { k: k2, largest } && k2 == k && largest == l
}

proof fn lemma_named(r: LdRun, m: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
    ensures
        r.at(m).la[sp(k)] matches Some(l) ==> named_before(r, m, k, l),
    decreases m,
{
    if m > 0 {
        let i = m - 1;
        lemma_named(r, i, k);
        lemma_shaped(r, i);
        lemma_at(r, i);
        if let Some(l) = r.at(m).la[sp(k)] {
            if r.at(i).la[sp(k)] == Some(l) {
                let j = choose|j: int| 0 <= j < i && #[trigger] named_at(r, j, k, l);
                assert(named_at(r, j, k, l));
            } else {
                assert(named_at(r, i, k, l)) by {
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
            }
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# *  The packet is unacknowledged, in flight, and was sent prior to an
//#    acknowledged packet.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# *  The packet was sent kPacketThreshold packets before an
//#    acknowledged packet (Section 6.1.1), or it was sent long enough in
//#    the past (Section 6.1.2).
/// A packet ever declared lost was sent before, was still in flight, and an ACK named a later packet before that: three
/// numbers later, or the packet was a path's time threshold old.
pub proof fn theorem_lost_rfc9002_6_1(r: LdRun, i: int, k: PacketKind, x: int)
    requires
        ld_ok(r),
        detected_at(r, i, k, x),
        r.steps[i].act is Lost,
    ensures
        ({
            let p = r.at(i).fl[sp(k)][x];
            let (now, q) = (r.steps[i].act->Lost_now, r.steps[i].act->Lost_q);
            &&& sent_before(r, i, k, p)
            &&& exists|l: u64| #[trigger] named_before(r, i, k, l) && p.pn < l
                && (p.pn + 3 <= l || p.time + loss_delay_spec(r.at(i).v.rtt[q]) <= now)
        }),
{
    lemma_at(r, i);
    lemma_named(r, i, k);
    lemma_flight(r, i, k);
    let l = r.at(i).la[sp(k)]->0;
    let q = r.steps[i].act->Lost_q;
    assert(rfc_lost(r.at(i).fl[sp(k)][x], l, r.steps[i].act->Lost_now, loss_delay_spec(r.at(i).v.rtt[q])));
    assert(named_before(r, i, k, l));
}

/// The bytes in flight on path `q`, over every packet number space.
pub open spec fn flight_bytes(s: LdState, q: PathId) -> nat {
    bytes_on(s.fl[0], q) + bytes_on(s.fl[1], q) + bytes_on(s.fl[2], q)
}

/// A state's congestion controller counts at least the packets in flight on its path.
proof fn lemma_counted(s: LdState, q: PathId)
    requires
        ld_fit(s),
        s.v.cc.contains_key(q),
    ensures
        flight_bytes(s, q) <= s.v.cc[q].bytes_in_flight,
{
    hide(recs_fit);
    hide(bl_bytes);
    hide(bl_count);
    reveal(ld_fit);
    assert(store_link(s.v, PacketKind::Initial, s.fl[sp(PacketKind::Initial)]));
    assert(store_link(s.v, PacketKind::Handshake, s.fl[sp(PacketKind::Handshake)]));
    assert(store_link(s.v, PacketKind::OneRtt, s.fl[sp(PacketKind::OneRtt)]));
}

/// The gate of a packet sent in flight that is not a probe.
proof fn lemma_sent_gate(a: LdState, k: PacketKind, p: SpecRecord, b: LdState)
    requires
        ld_step(a, LdAct::Sent { k, r: p, probe: false }, b),
    ensures
        a.v.cc.contains_key(p.path),
        p.size <= cc_room_spec(a.v, p.path),
{
    hide(rec_step_sent);
    hide(cc_room_spec);
}

proof fn lemma_fit_at(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        ld_fit(r.at(i)),
{
    reveal(ld_ok);
    if i == 0 {
        lemma_ld_init_fit(r.first);
    } else {
        assert(ld_fit(r.steps[i - 1].to));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// Every packet ever sent in flight but an owed probe left its path's packets in flight, over all spaces, within the window.
pub proof fn theorem_window_rfc9002_7(r: LdRun, i: int, k: PacketKind, p: SpecRecord)
    requires
        ld_ok(r),
        sent_at(r, i, k, p),
        !r.steps[i].act->probe,
        p.size > 0,
    ensures
        flight_bytes(r.at(i), p.path) + p.size <= r.at(i).v.cc[p.path].cwnd,
{
    lemma_at(r, i);
    lemma_fit_at(r, i);
    lemma_sent_gate(r.at(i), k, p, r.at(i + 1));
    lemma_counted(r.at(i), p.path);
}

/// The probes of space `k` sent in the first `m` steps.
pub open spec fn probes_sent(r: LdRun, m: int, k: PacketKind) -> nat
    decreases m,
{
    if m <= 0 {
        0
    } else {
        probes_sent(r, m - 1, k) + if r.steps[m - 1].act matches LdAct::Sent { k: k2, probe, .. } && k2 == k && probe { 1nat } else { 0 }
    }
}

/// The PTOs that expired in the first `m` steps.
pub open spec fn ptos(r: LdRun, m: int) -> nat
    decreases m,
{
    if m <= 0 { 0 } else { ptos(r, m - 1) + if r.steps[m - 1].act is Pto { 1nat } else { 0 } }
}

/// The window's exception is only a PTO's: over the whole connection a space sends no more probes, with those it still
/// owes, than PTOs expired.
#[verifier::spinoff_prover]
pub proof fn theorem_probes_rfc9002_6_2_4(r: LdRun, m: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
    ensures
        probes_sent(r, m, k) + r.at(m).v.probes_owed[sp(k)] <= ptos(r, m),
    decreases m,
{
    hide(ld_step);
    if m > 0 {
        let i = m - 1;
        theorem_probes_rfc9002_6_2_4(r, i, k);
        lemma_at(r, i);
        lemma_owed_len(r, i);
        lemma_probes_step(r.at(i), r.steps[i].act, r.at(m), k);
    }
}

/// Probes are owed of the three spaces.
#[verifier::spinoff_prover]
proof fn lemma_owed_len(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        r.at(i).v.probes_owed.len() == 3,
{
    crate::api_spec::ld_fate::lemma_fit(r, i);
}

/// Only a PTO raises what a space owes, to one probe, and a probe sent lowers it.
proof fn lemma_probes_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        a.v.probes_owed.len() == 3,
    ensures
        match act {
            LdAct::Pto { .. } => b.v.probes_owed[sp(k)] <= a.v.probes_owed[sp(k)] + 1,
            LdAct::Sent { k: k2, probe, .. } => b.v.probes_owed[sp(k)] + (if k2 == k && probe { 1nat } else { 0 }) <= a.v.probes_owed[sp(k)],
            _ => b.v.probes_owed[sp(k)] <= a.v.probes_owed[sp(k)],
        },
{
}

} // verus!
