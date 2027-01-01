//! What loss recovery's two timers read, said of the packets in flight (RFC 9002 A.8): the time of the last ack-eliciting packet
//! sent is the last one's in flight unless a later one was acknowledged, and an unset loss time leaves no packet in flight below
//! the number that an ACK frame last newly acknowledged up to. For the layers above, which know the packets and not the timers.
use super::ld_fate::lemma_fit;
use super::ld_heard::*;
use super::ld_run::*;
use super::ld_thm::*;
use super::ld_after::*;
use crate::ack::SpecAck;
use crate::api::recovery::*;
use crate::api_spec::conn_api::SpecRecovery;
use crate::datagram::PathId;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// `last_sent` is the time of the last packet of `k` in flight, or the peer has acknowledged one above it.
pub open spec fn last_ok(s: LdState, k: PacketKind) -> bool {
    let (i, f) = (sp(k), s.fl[sp(k)]);
    f.len() > 0 ==> f.last().time == s.v.last_sent[i] || (s.la[i] matches Some(m) && f.last().pn < m)
}

/// Every packet of `k` in flight left at or before `last_sent`, and that no later than `clock`.
pub open spec fn by_last(s: LdState, k: PacketKind) -> bool {
    let (i, f) = (sp(k), s.fl[sp(k)]);
    &&& f.len() > 0 ==> s.v.last_sent[i] <= s.clock
    &&& forall|x: int| 0 <= x < f.len() ==> (#[trigger] f[x]).time <= s.v.last_sent[i]
}

/// With no loss time set for `k`, no packet in flight is below `m`, which the peer acknowledged or a number above it.
pub open spec fn past(s: LdState, k: PacketKind, m: u64) -> bool {
    &&& s.la[sp(k)] matches Some(l) && m <= l < s.next[sp(k)]
    &&& s.v.loss_time[sp(k)] is None ==> forall|x: int| 0 <= x < s.fl[sp(k)].len() ==> m <= (#[trigger] s.fl[sp(k)][x]).pn
}

pub open spec fn sized(s: LdState) -> bool {
    shaped(s) && s.v.last_sent.len() == 3 && s.v.loss_time.len() == 3 && s.v.space_gen.len() == 3
}

pub proof fn lemma_sized(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        sized(r.at(i)),
{
    lemma_shaped(r, i);
    if i > 0 {
        lemma_fit(r, i - 1);
        lemma_inv_sizes(r.at(i).v);
    }
}

proof fn lemma_inv_sizes(v: SpecRecovery)
    requires
        rec_inv(v),
    ensures
        v.last_sent.len() == 3 && v.loss_time.len() == 3 && v.space_gen.len() == 3,
{
}

/// What is in flight after a step was before it, in its order, or is what the step sent.
proof fn lemma_fl_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
    ensures
        ({
            let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
            &&& !(act is Sent) ==> forall|x: int| 0 <= x < t.len() ==> has(s, #[trigger] t[x])
            &&& act matches LdAct::Sent { k: k2, r, .. } ==> t == if sp(k2) == sp(k) { s.push(r) } else { s }
        }),
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    if !(act is Sent) {
        assert forall|x: int| 0 <= x < t.len() implies has(s, #[trigger] t[x]) by {
            match act {
                LdAct::Acked { k: k2, i, j, .. } if sp(k2) == sp(k) => {
                    let y = if x < i { x } else { x - i + j };
                    assert(same_pkt(s[y], t[x]));
                },
                LdAct::Lost { k: k2, n, .. } if sp(k2) == sp(k) => { assert(same_pkt(s[x + n], t[x])); },
                LdAct::Evicted { k: k2, .. } if sp(k2) == sp(k) => {
                    lemma_evict_recs(s, evict_n(a, k2));
                    assert(same_pkt(s[if x < 1 { x } else { x + evict_n(a, k2) }], t[x]));
                },
                _ => { assert(same_pkt(s[x], t[x])); },
            }
        }
    }
}

/// The times and numbers of space `k` that a step moves.
spec fn reads(a: LdState, act: LdAct, b: LdState, k: PacketKind) -> bool {
    let i = sp(k);
    let was = b.v.last_sent[i] == a.v.last_sent[i] && b.clock == a.clock && b.v.loss_time[i] == a.v.loss_time[i];
    let named = b.la[i] == a.la[i] && b.next[i] == a.next[i];
    match act {
        LdAct::Sent { k: k2, r, .. } => named && a.clock <= r.time && b.clock == r.time && r.pn + 1 == a.next[sp(k2)] && b.v.loss_time[i]
            == a.v.loss_time[i] && b.v.last_sent[i] == if sp(k2) == i { r.time } else { a.v.last_sent[i] },
        LdAct::Named { k: k2, largest } => was && b.next[i] == a.next[i] && if sp(k2) == i {
            largest < a.next[i] && b.la[i] == Some(top(a.la[i], largest))
        } else {
            named
        },
        LdAct::Number { .. } => was && b.la[i] == a.la[i] && b.next[i] >= a.next[i],
        LdAct::LossTime { k: k2, .. } if sp(k2) == i => named && b.v.last_sent[i] == a.v.last_sent[i] && b.clock == a.clock && b.fl[i] == a.fl[i]
            && (b.v.loss_time[i] is None ==> a.fl[i].len() == 0 || (a.la[i] matches Some(m) ==> m <= a.fl[i][0].pn)),
        _ => was && named,
    }
}

/// What is in flight after a step was before it, or is what the step sent; and the last was the last, or is below what the peer named.
spec fn flew(a: LdState, act: LdAct, b: LdState, k: PacketKind) -> bool {
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    match act {
        LdAct::Sent { k: k2, r, .. } => t == if sp(k2) == sp(k) { s.push(r) } else { s },
        _ => {
            &&& forall|x: int| 0 <= x < t.len() ==> has(s, #[trigger] t[x])
            &&& t.len() > 0 ==> s.len() > 0 && (same_pkt(s.last(), t.last()) || (a.la[sp(k)] matches Some(m) && t.last().pn < m && act is Acked))
        },
    }
}

/// Steps of packets, not of the recovery alone.
spec fn of_packets(act: LdAct) -> bool {
    act is Sent || act is Named || act is Number || act is Discard
}

proof fn lemma_read_sent(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        of_packets(act),
        !gives_up(act, k),
    ensures
        reads(a, act, b, k),
{
}

proof fn lemma_read_detect(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        act is Acked || act is Lost || act is Evicted,
    ensures
        reads(a, act, b, k),
{
}

proof fn lemma_read_rec(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        !of_packets(act) && !(act is Acked || act is Lost || act is Evicted || act is Pump || act is Pto),
    ensures
        reads(a, act, b, k),
{
}

proof fn lemma_read_run(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        act is Pump || act is Pto,
    ensures
        reads(a, act, b, k),
{
}

proof fn lemma_read_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        !gives_up(act, k),
    ensures
        reads(a, act, b, k),
{
    if of_packets(act) {
        lemma_read_sent(a, act, b, k);
    } else if act is Acked || act is Lost || act is Evicted {
        lemma_read_detect(a, act, b, k);
    } else if act is Pump || act is Pto {
        lemma_read_run(a, act, b, k);
    } else {
        lemma_read_rec(a, act, b, k);
    }
}

/// Where the last in flight after a step was, if the step sent none: last, or below what an ACK frame has named.
proof fn lemma_end_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        !(act is Sent),
        b.fl[sp(k)].len() > 0,
    ensures
        a.fl[sp(k)].len() > 0,
        same_pkt(a.fl[sp(k)].last(), b.fl[sp(k)].last()) || (a.la[sp(k)] matches Some(m) && b.fl[sp(k)].last().pn < m && act is Acked),
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    match act {
        LdAct::Acked { k: k2, lo, hi, i, j } if sp(k2) == sp(k) => {
            if j < s.len() {
                assert(same_pkt(s.last(), t.last()));
            } else {
                assert(t.last() == s[i - 1]);
                if i < j { assert(lo <= s[i].pn <= hi); }
            }
        },
        LdAct::Lost { k: k2, .. } if sp(k2) == sp(k) => { assert(t.last() == s.last()); },
        LdAct::Evicted { k: k2, .. } if sp(k2) == sp(k) => {
            lemma_evict_recs(s, evict_n(a, k2));
            assert(t.last() == t[t.len() - 1]);
            assert(same_pkt(s.last(), t.last()));
        },
        _ => {},
    }
}

proof fn lemma_flew(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
    ensures
        flew(a, act, b, k),
{
    lemma_fl_step(a, act, b, k);
    if b.fl[sp(k)].len() > 0 && !(act is Sent) {
        lemma_end_step(a, act, b, k);
    }
}

/// After a step that is not the space's end.
proof fn lemma_last_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        reads(a, act, b, k),
        flew(a, act, b, k),
        last_ok(a, k),
        by_last(a, k),
    ensures
        last_ok(b, k),
        by_last(b, k),
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    assert forall|x: int| 0 <= x < t.len() implies (#[trigger] t[x]).time <= b.v.last_sent[sp(k)] by {
        if act is Sent {
            if x < s.len() { assert(t[x] == s[x]); assert(s.len() > 0); }
        } else {
            assert(has(s, t[x]));
        }
    }
}

/// The space's end.
spec fn gives_up(act: LdAct, k: PacketKind) -> bool {
    act matches LdAct::Discard { k: k2 } && sp(k2) == sp(k)
}

/// The step to `i`.
proof fn lemma_on(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 < i <= r.steps.len(),
    ensures
        flew(r.at(i - 1), r.steps[i - 1].act, r.at(i), k),
        !gives_up(r.steps[i - 1].act, k) ==> reads(r.at(i - 1), r.steps[i - 1].act, r.at(i), k),
        gives_up(r.steps[i - 1].act, k) ==> r.at(i).fl[sp(k)].len() == 0 && r.at(i).v.space_gen[sp(k)] != 0,
{
    lemma_sized(r, i - 1);
    lemma_at(r, i - 1);
    lemma_flew(r.at(i - 1), r.steps[i - 1].act, r.at(i), k);
    if gives_up(r.steps[i - 1].act, k) {
        lemma_ended(r.at(i - 1), r.steps[i - 1].act, r.at(i), k);
        lemma_fit(r, i - 1);
    } else {
        lemma_read_step(r.at(i - 1), r.steps[i - 1].act, r.at(i), k);
    }
}

proof fn lemma_ended(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        gives_up(act, k),
    ensures
        b.fl[sp(k)].len() == 0,
        b.v.space_gen[sp(k)] == 1,
{
}

/// A space whose keys were given up has nothing in flight (RFC 9002 §6.4).
pub proof fn lemma_gone_empty(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.space_gen[sp(k)] != 0 ==> r.at(i).fl[sp(k)].len() == 0,
    decreases i,
{
    if i > 0 {
        lemma_gone_empty(r, i - 1, k);
        lemma_on(r, i, k);
        if !gives_up(r.steps[i - 1].act, k) {
            super::ld_gone::lemma_gone_step(r, i - 1, k);
            lemma_at(r, i - 1);
            assert(ld_step(r.at(i - 1), r.steps[i - 1].act, r.at(i)));
            assert(flew(r.at(i - 1), r.steps[i - 1].act, r.at(i), k));
        }
    } else {
        assert(r.at(0).fl[sp(k)].len() == 0);
    }
}

/// The last packet sent in a space, and the last in flight there, by their times.
pub proof fn theorem_last_sent(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        last_ok(r.at(i), k),
        by_last(r.at(i), k),
    decreases i,
{
    if i > 0 {
        theorem_last_sent(r, i - 1, k);
        lemma_on(r, i, k);
        if !gives_up(r.steps[i - 1].act, k) {
            lemma_last_step(r.at(i - 1), r.steps[i - 1].act, r.at(i), k);
        }
    }
}

/// With no loss time set for `k`, `last_sent` is when the last packet of `k` in flight left. Between an ACK's packets and its loss
/// pass it may not be so; it is at the end of every frame.
pub open spec fn timed_in(s: LdState, k: PacketKind) -> bool {
    let (i, f) = (sp(k), s.fl[sp(k)]);
    s.v.loss_time[i] is None && f.len() > 0 ==> f.last().time == s.v.last_sent[i]
}

pub open spec fn timed(s: LdState) -> bool {
    forall|k: PacketKind| #[trigger] timed_in(s, k)
}

/// The step takes packets of `k` as acknowledged.
pub open spec fn takes_in(act: LdAct, k: PacketKind) -> bool {
    act matches LdAct::Acked { k: k2, i, j, .. } && sp(k2) == sp(k) && i < j
}

proof fn lemma_timed_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        reads(a, act, b, k),
        flew(a, act, b, k),
        act is Acked && !takes_in(act, k) ==> ends_same(a, b, k),
        in_order(b.fl[sp(k)]),
        last_ok(a, k),
        !takes_in(act, k) && timed_in(a, k) || (act matches LdAct::LossTime { k: k2, .. } && sp(k2) == sp(k)),
    ensures
        timed_in(b, k),
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    if b.v.loss_time[sp(k)] is None && t.len() > 0 {
        match act {
            LdAct::Sent { .. } => {},
            LdAct::LossTime { k: k2, .. } if sp(k2) == sp(k) => {
                assert(t[0].pn <= t.last().pn);
            },
            _ => {},
        }
    }
}

/// The last in flight stays.
spec fn ends_same(a: LdState, b: LdState, k: PacketKind) -> bool {
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    t.len() > 0 ==> s.len() > 0 && s.last().time == t.last().time
}

proof fn lemma_idle_acked(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        act is Acked,
        !takes_in(act, k),
    ensures
        ends_same(a, b, k),
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    match act {
        LdAct::Acked { k: k2, i, j, .. } if sp(k2) == sp(k) => {
            assert(i == j);
            assert(t.len() == s.len());
            if t.len() > 0 {
                assert(same_pkt(s[t.len() - 1], t[t.len() - 1]));
            }
        },
        _ => {},
    }
}

/// The step to `i`: it keeps `timed_in` unless it takes a packet, and a loss pass's end restores it.
pub proof fn lemma_timed_on(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 < i <= r.steps.len(),
        !takes_in(r.steps[i - 1].act, k) && timed_in(r.at(i - 1), k) || (r.steps[i - 1].act matches LdAct::LossTime { k: k2, .. } && sp(k2) == sp(k)),
    ensures
        timed_in(r.at(i), k),
{
    let act = r.steps[i - 1].act;
    theorem_last_sent(r, i - 1, k);
    lemma_on(r, i, k);
    lemma_flight(r, i, k);
    lemma_sized(r, i - 1);
    lemma_at(r, i - 1);
    if act is Acked {
        lemma_idle_acked(r.at(i - 1), act, r.at(i), k);
    }
    if !gives_up(act, k) {
        lemma_timed_step(r.at(i - 1), act, r.at(i), k);
    }
}

pub proof fn lemma_timed_range(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !takes_in((#[trigger] r.steps[v]).act, k),
        timed_in(r.at(i), k),
    ensures
        timed_in(r.at(j), k),
    decreases j - i,
{
    if i < j {
        lemma_timed_range(r, i, j - 1, k);
        lemma_timed_on(r, j, k);
    }
}

proof fn lemma_past_step(a: LdState, act: LdAct, b: LdState, k: PacketKind, m: u64)
    requires
        reads(a, act, b, k),
        flew(a, act, b, k),
        in_order(b.fl[sp(k)]),
        past(a, k, m),
    ensures
        past(b, k, m),
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    if b.v.loss_time[sp(k)] is None {
        assert forall|x: int| 0 <= x < t.len() implies m <= (#[trigger] t[x]).pn by {
            match act {
                LdAct::Sent { .. } => { if x < s.len() { assert(t[x] == s[x]); } },
                LdAct::LossTime { k: k2, .. } if sp(k2) == sp(k) => { assert(t[0].pn <= t[x].pn); },
                _ => { assert(has(s, t[x])); },
            }
        }
    }
}

/// Steps keep it, whatever they are, while the space is there.
pub proof fn lemma_past_on(r: LdRun, i: int, j: int, k: PacketKind, m: u64)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        past(r.at(i), k, m),
        r.at(j).v.space_gen[sp(k)] == 0,
    ensures
        past(r.at(j), k, m),
    decreases j,
{
    if i < j {
        crate::api_spec::ld_rtt::lemma_rest_step(r, j - 1, k);
        lemma_past_on(r, i, j - 1, k, m);
        lemma_on(r, j, k);
        lemma_flight(r, j, k);
        lemma_past_step(r.at(j - 1), r.steps[j - 1].act, r.at(j), k, m);
    }
}

/// An ACK frame that is news sets the loss time by all named so far.
pub proof fn lemma_past_told(s: LdState, n: LdState, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, q: PathId)
    requires
        ack_told(s, n, k, a, t, tp, q),
        acks_new(s, k, a),
        sized(s) && sized(n),
        in_order(n.fl[sp(k)]),
        top(s.la[sp(k)], a.largest) < n.next[sp(k)],
    ensures
        past(n, k, top(s.la[sp(k)], a.largest)),
{
    reveal(ack_told);
    let f = n.fl[sp(k)];
    assert forall|x: int| n.v.loss_time[sp(k)] is None && 0 <= x < f.len() implies top(s.la[sp(k)], a.largest) <= (#[trigger] f[x]).pn by {
        assert(f[0].pn <= f[x].pn);
    }
}

/// What the peer acknowledged was sent.
pub open spec fn named_sent(s: LdState, k: PacketKind) -> bool {
    s.la[sp(k)] matches Some(m) ==> m < s.next[sp(k)]
}

proof fn lemma_named_one(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        gives_up(act, k),
    ensures
        b.la == a.la && b.next == a.next,
{
}

pub proof fn lemma_named_sent(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        named_sent(r.at(i), k),
    decreases i,
{
    if i > 0 {
        lemma_named_sent(r, i - 1, k);
        lemma_on(r, i, k);
        if gives_up(r.steps[i - 1].act, k) {
            lemma_sized(r, i - 1);
            lemma_at(r, i - 1);
            lemma_named_one(r.at(i - 1), r.steps[i - 1].act, r.at(i), k);
        }
    }
}

/// `lemma_past_told` between two histories.
pub proof fn lemma_past_ran(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, q: PathId)
    requires
        ld_ok(o) && ld_ok(n),
        ack_told(o.now_state(), n.now_state(), k, a, t, tp, q),
        acks_new(o.now_state(), k, a),
    ensures
        past(n.now_state(), k, top(o.now_state().la[sp(k)], a.largest)),
{
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    lemma_sized(o, i);
    lemma_sized(n, j);
    lemma_flight(n, j, k);
    lemma_named_sent(n, j, k);
    assert(n.now_state().la[sp(k)] == Some(top(o.now_state().la[sp(k)], a.largest))) by {
        reveal(ack_told);
    }
    lemma_past_told(o.now_state(), n.now_state(), k, a, t, tp, q);
}

} // verus!
