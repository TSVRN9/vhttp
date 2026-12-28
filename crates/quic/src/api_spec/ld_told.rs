//! RFC 9001 §6.1: which acknowledgment a key update waits for. Of every state a connection reaches (`conn_inv`), whatever became of it:
//! each number that loss recovery's history has as a Largest Acknowledged is one that an ACK frame of a packet processed names
//! (`named_told`). So while the connection is open the largest 1-RTT number acknowledged, which an update waits for, was named by
//! such a frame, and a packet was sent under it (`theorem_acked_told_rfc9001_6_1`). Each number of a range that the history has as
//! acknowledged (`Acked`) is one that such a frame acknowledges, too (RFC 9002 §7.6.2 asks what was acknowledged, not what was
//! still outstanding: `theorem_range_told`).
use super::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use super::ld_heard::{did_one, pumped};
#[cfg(verus_keep_ghost)]
use crate::api::recovery::sp;
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use crate::ack::ack_contains;
use crate::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_ld_closed, conn_ld_completed, conn_ld_ok, conn_ld_pumped, conn_ld_sent, conn_ld_timed, conn_rec_same, ld_drops, ld_emptied, log_pns, pns_built, rxq_of};
use crate::datagram::{PathId, SpecPlain};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_took_logged, conn_tied, ends_of, q_tied, rx_of, rx_time};
use vstd::prelude::*;

verus! {

/// An ACK frame of the packet `x`, of space `k`, has the Largest Acknowledged `n`.
pub open spec fn names(x: RxPkt, k: PacketKind, n: u64) -> bool {
    x.p.kind == k && exists|a: SpecAck| #[trigger] x.p.frames.contains(SpecFrame::Ack(a)) && a.largest == n
}

/// So does one of a packet of `l`.
pub open spec fn named_in(l: Seq<RxPkt>, k: PacketKind, n: u64) -> bool {
    exists|j: int| 0 <= j < l.len() && names(#[trigger] l[j], k, n)
}

/// An ACK frame of the packet `x`, of space `k`, acknowledges `pn`.
pub open spec fn acks(x: RxPkt, k: PacketKind, pn: u64) -> bool {
    x.p.kind == k && exists|a: SpecAck| #[trigger] x.p.frames.contains(SpecFrame::Ack(a)) && ack_contains(a, pn)
}

/// So does one of a packet of `l`.
pub open spec fn acked_in(l: Seq<RxPkt>, k: PacketKind, pn: u64) -> bool {
    exists|j: int| 0 <= j < l.len() && acks(#[trigger] l[j], k, pn)
}

/// `named_in`, of what the step `act` names, and `acked_in`, of the range it takes.
pub open spec fn act_told(l: Seq<RxPkt>, act: LdAct) -> bool {
    &&& act matches LdAct::Named { k, largest } ==> named_in(l, k, largest)
    &&& act matches LdAct::Acked { k, lo, hi, .. } ==> forall|pn: u64| lo <= pn <= hi ==> #[trigger] acked_in(l, k, pn)
}

/// Every Largest Acknowledged and every acknowledged range that loss recovery took is of a packet processed.
#[verifier::opaque]
pub open spec fn named_told(v: SpecConn) -> bool {
    forall|i: int| 0 <= i < v.ld.steps.len() ==> act_told(v.rx_log, (#[trigger] v.ld.steps[i]).act)
}

/// No ACK frame's news: neither a Largest Acknowledged nor a range.
pub open spec fn silent(act: LdAct) -> bool {
    !(act is Named) && !(act is Acked)
}

/// From `o` to `n` nothing was named.
pub open spec fn none_named(o: LdRun, n: LdRun) -> bool {
    n.grew(o) && forall|i: int| o.steps.len() <= i < n.steps.len() ==> silent((#[trigger] n.steps[i]).act)
}

/// No step yet.
pub proof fn lemma_told_new(v: SpecConn)
    requires
        v.ld.steps.len() == 0,
    ensures
        named_told(v),
{
    reveal(named_told);
}

/// Nothing named.
pub proof fn lemma_told_none(v: SpecConn)
    requires
        forall|i: int| 0 <= i < v.ld.steps.len() ==> silent((#[trigger] v.ld.steps[i]).act),
    ensures
        named_told(v),
{
    reveal(named_told);
}

proof fn lemma_told_on(o: SpecConn, n: SpecConn)
    requires
        named_told(o),
        none_named(o.ld, n.ld),
        n.rx_log == o.rx_log,
    ensures
        named_told(n),
{
    reveal(named_told);
    reveal(LdRun::grew);
    assert forall|i: int| 0 <= i < n.ld.steps.len() implies act_told(n.rx_log, (#[trigger] n.ld.steps[i]).act) by {
        if i < o.ld.steps.len() {
            assert(n.ld.steps.subrange(0, o.ld.steps.len() as int)[i] == n.ld.steps[i]);
            assert(act_told(o.rx_log, o.ld.steps[i].act));
        }
    }
}

proof fn lemma_none_one(o: LdRun, n: LdRun, act: LdAct)
    requires
        did_one(o, n, act),
        silent(act),
    ensures
        none_named(o, n),
{
    reveal(LdRun::grew);
    assert(n.steps.subrange(0, o.steps.len() as int) =~= o.steps);
}

proof fn lemma_none_cat(a: LdRun, b: LdRun, c: LdRun)
    requires
        none_named(a, b),
        none_named(b, c),
    ensures
        none_named(a, c),
{
    lemma_grew_trans(a, b, c);
    assert forall|i: int| a.steps.len() <= i < c.steps.len() implies silent((#[trigger] c.steps[i]).act) by {
        if i < b.steps.len() {
            reveal(LdRun::grew);
            assert(c.steps.subrange(0, b.steps.len() as int)[i] == b.steps[i]);
        }
    }
}

proof fn lemma_none_drops(o: LdRun, n: LdRun, k: PacketKind, live: bool)
    requires
        ld_drops(o, n, k, live),
    ensures
        none_named(o, n),
{
    if live {
        lemma_none_one(o, n, LdAct::Discard { k });
    } else {
        lemma_grew_refl(o);
    }
}

proof fn lemma_none_emptied(o: LdRun, n: LdRun, li: bool, lh: bool)
    requires
        ld_emptied(o, n, li, lh),
    ensures
        none_named(o, n),
{
    let m = choose|m: LdRun| #[trigger] ld_drops(o, m, PacketKind::Initial, li) && ld_drops(m, n, PacketKind::Handshake, lh);
    lemma_none_drops(o, m, PacketKind::Initial, li);
    lemma_none_drops(m, n, PacketKind::Handshake, lh);
    lemma_none_cat(o, m, n);
}

proof fn lemma_none_pumped(o: LdRun, n: LdRun, mad: u64, closed: bool)
    requires
        pumped(o, n, mad, closed),
    ensures
        none_named(o, n),
{
    let act = LdAct::Pump { mad, now: o.now_state().clock };
    let m = choose|m: LdRun| #[trigger] did_one(o, m, act) && (n == m || closed && did_one(m, n, LdAct::Discard { k: PacketKind::OneRtt }));
    lemma_none_one(o, m, act);
    if n != m {
        lemma_none_one(m, n, LdAct::Discard { k: PacketKind::OneRtt });
        lemma_none_cat(o, m, n);
    }
}

/// Every call but `on_datagram`: none of them takes an ACK frame.
pub proof fn lemma_told_kept(o: SpecConn, n: SpecConn)
    requires
        named_told(o),
        super::ld_acked::acks_named(o),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.rx_log == o.rx_log,
        ({
            ||| n.ld == o.ld
            ||| conn_rec_same(o, n)
            ||| conn_ld_completed(o, n)
            ||| conn_ld_closed(o, n)
            ||| conn_ld_pumped(o, n)
            ||| conn_ld_timed(o, n)
            ||| conn_ld_sent(o, n, true)
            ||| conn_ld_sent(o, n, false)
        }),
    ensures
        named_told(n),
        super::ld_acked::acks_named(n),
{
    if n.ld == o.ld {
        lemma_grew_refl(o.ld);
    } else if conn_ld_completed(o, n) || conn_ld_closed(o, n) {
        lemma_none_emptied(o.ld, n.ld, o.live.live_i, o.live.live_h);
    } else if conn_ld_pumped(o, n) {
        reveal(conn_ld_pumped);
        lemma_none_pumped(o.ld, n.ld, o.v_peer_mad_spec(), o.v_phase_spec() is Closed);
    } else if conn_ld_timed(o, n) {
        reveal(ld_by);
    } else {
        reveal(ld_polled);
    }
    lemma_told_on(o, n);
    super::ld_acked::lemma_acked_kept(o, n);
}

/// `on_datagram`: what it named is of the packets it processed, and those are in the log now.
pub proof fn lemma_told_dgram(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        named_told(o),
        conn_took_logged(o, n, path, len, now, ps, err, took),
    ensures
        named_told(n),
{
    assert(n.ld.grew(o.ld) && o.rx_log.is_prefix_of(n.rx_log)) by {
        reveal(conn_took_logged);
        reveal(super::ld_from::ld_from);
    }
    reveal(named_told);
    assert forall|i: int| 0 <= i < n.ld.steps.len() implies act_told(n.rx_log, (#[trigger] n.ld.steps[i]).act) by {
        if i < o.ld.steps.len() {
            reveal(LdRun::grew);
            assert(n.ld.steps.subrange(0, o.ld.steps.len() as int)[i] == n.ld.steps[i]);
            assert(act_told(o.rx_log, o.ld.steps[i].act));
            lemma_act_on(o.rx_log, n.rx_log, o.ld.steps[i].act);
        } else {
            if n.ld.steps[i].act is Named {
                let (j, a) = super::ld_from::theorem_named_logged_rfc9001_6_1(o, n, path, len, now, ps, err, took, i);
                assert(names(n.rx_log[j], n.rx_log[j].p.kind, a.largest));
            }
            if let LdAct::Acked { k, lo, hi, .. } = n.ld.steps[i].act {
                let (j, a) = lemma_range_logged(o, n, path, len, now, ps, err, took, i);
                assert forall|pn: u64| lo <= pn <= hi implies #[trigger] acked_in(n.rx_log, k, pn) by {
                    assert(acks(n.rx_log[j], k, pn));
                }
            }
        }
    }
}

/// What `l` told of a step, a longer log tells.
proof fn lemma_act_on(l: Seq<RxPkt>, m: Seq<RxPkt>, act: LdAct)
    requires
        act_told(l, act),
        l.is_prefix_of(m),
    ensures
        act_told(m, act),
{
    assert forall|j: int| 0 <= j < l.len() implies #[trigger] l[j] == m[j] by {
        assert(m.subrange(0, l.len() as int)[j] == m[j]);
    }
    if let LdAct::Named { k, largest } = act {
        let j = choose|j: int| 0 <= j < l.len() && names(#[trigger] l[j], k, largest);
        assert(names(m[j], k, largest));
    }
    if let LdAct::Acked { k, lo, hi, .. } = act {
        assert forall|pn: u64| lo <= pn <= hi implies #[trigger] acked_in(m, k, pn) by {
            assert(acked_in(l, k, pn));
            let j = choose|j: int| 0 <= j < l.len() && acks(#[trigger] l[j], k, pn);
            assert(acks(m[j], k, pn));
        }
    }
}

/// The range step `i` that a datagram added to the history is an ACK frame's of a packet it added to `rx_log`.
proof fn lemma_range_logged(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>,
    took: Seq<bool>, i: int) -> (r: (int, SpecAck))
    requires
        conn_took_logged(old, new, path, len, now, ps, err, took),
        old.ld.steps.len() <= i < new.ld.steps.len(),
        new.ld.steps[i].act is Acked,
    ensures
        old.rx_log.len() <= r.0 < new.rx_log.len(),
        new.rx_log[r.0].p.frames.contains(SpecFrame::Ack(r.1)),
        new.rx_log[r.0].p.kind == new.ld.steps[i].act->Acked_k,
        forall|pn: u64| new.ld.steps[i].act->Acked_lo <= pn <= new.ld.steps[i].act->Acked_hi ==> #[trigger] ack_contains(r.1, pn),
{
    reveal(conn_took_logged);
    reveal(super::ld_from::ld_from);
    let act = new.ld.steps[i].act;
    let src = super::ld_from::took_set(ps, took);
    assert(super::ld_from::act_from(act, src));
    let p = choose|p: SpecPlain| #[trigger] src.contains(p) && super::ld_from::frame_did(p, act);
    let a = choose|a: SpecAck| #[trigger] p.frames.contains(SpecFrame::Ack(a)) && (act == (LdAct::Named { k: p.kind, largest: a.largest })
        || exists|now: u64, q: PathId, mad: u64| #[trigger] super::ld_run::caused(LdCause::Ack { k: p.kind, a, now, q, mad }, act));
    let (t, q, mad) = choose|t: u64, q: PathId, mad: u64| #[trigger] super::ld_run::caused(LdCause::Ack { k: p.kind, a, now: t, q, mad }, act);
    reveal(super::ld_run::caused);
    let k = super::ld_from::lemma_marked_logged(path, rx_time(old, now), old.out_log.len(), ps, took, p);
    (old.rx_log.len() + k, a)
}

/// What a step makes of the largest number acknowledged of a space.
proof fn lemma_la_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        a.la.len() == 3 && a.next.len() == 3,
        a.la[sp(k)] matches Some(z) ==> z < a.next[sp(k)],
    ensures
        b.la[sp(k)] matches Some(z) ==> z < b.next[sp(k)],
        b.la[sp(k)] == match act {
            LdAct::Named { k: k2, largest } if k2 == k && (a.la[sp(k)] matches Some(z) ==> z <= largest) => Some(largest),
            _ => a.la[sp(k)],
        },
{
}

/// The largest number acknowledged in space `k` after `n` steps is one of them's, and below the next number.
#[verifier::spinoff_prover]
proof fn lemma_la_named(r: LdRun, k: PacketKind, n: int) -> (i: int)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
        r.at(n).la[sp(k)] is Some,
    ensures
        0 <= i < n,
        r.steps[i].act matches LdAct::Named { k: k2, largest } && k2 == k && r.at(n).la[sp(k)] == Some(largest),
        r.at(n).la[sp(k)]->0 < r.at(n).next[sp(k)],
        r.at(n).la.len() == 3 && r.at(n).next.len() == 3,
    decreases n,
{
    hide(ld_step);
    if n == 0 {
        assert(false) by {
            reveal(ld_ok);
        }
        0
    } else {
        lemma_shape(r, n - 1);
        lemma_shape(r, n);
        super::ld_after::lemma_step_at(r, n - 1);
        let (a, act, b) = (r.at(n - 1), r.steps[n - 1].act, r.at(n));
        let i = if a.la[sp(k)] is Some {
            lemma_la_named(r, k, n - 1)
        } else {
            0
        };
        lemma_la_step(a, act, b, k);
        if a.la[sp(k)] is Some {
            match act {
                LdAct::Named { k: k2, largest } if k2 == k && a.la[sp(k)]->0 <= largest => n - 1,
                _ => i,
            }
        } else {
            n - 1
        }
    }
}

pub proof fn lemma_shape(r: LdRun, n: int)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
    ensures
        r.at(n).la.len() == 3 && r.at(n).next.len() == 3,
{
    super::ld_after::lemma_three(r, n);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// The largest 1-RTT number acknowledged, by which an open connection may update its keys: an ACK frame of a 1-RTT packet processed names
/// it, and a 1-RTT packet was sent under it.
pub proof fn theorem_acked_told_rfc9001_6_1(v: SpecConn, n: u64)
    requires
        named_told(v),
        conn_ld_ok(v),
        conn_tied(v),
        v.v_phase_spec() is Open,
        v.v_sent(PacketKind::OneRtt).largest_acked == Some(n),
    ensures
        named_in(v.rx_log, PacketKind::OneRtt, n),
        log_pns(v.out_log, PacketKind::OneRtt).contains(n),
{
    let k = PacketKind::OneRtt;
    super::conn_vocab::unfold::lemma_unfold_v_sent(v, k);
    reveal(conn_ld_ok);
    let m = v.ld.steps.len() as int;
    assert(v.ld.at(m).la[2] == Some(n));
    let i = lemma_la_named(v.ld, k, m);
    assert(named_in(v.rx_log, k, n)) by {
        reveal(named_told);
        assert(act_told(v.rx_log, v.ld.steps[i].act));
    }
    assert(v.ld.at(m).next[2] == v.spaces.sent_1.next_pn);
    let s = log_pns(v.out_log, k);
    assert(pns_built(s, 0, v.spaces.sent_1.next_pn)) by {
        reveal(q_tied);
        crate::rfc_conn::lemma_rxq_pns(v);
        assert(pns_built(log_pns(v.out_log, k), 0, rxq_of(v).next_pn(k)));
    }
    assert(s[n as int] == n);
}

/// Of every space, whatever became of the connection: the Largest Acknowledged that it goes by is one a packet processed names.
#[verifier::spinoff_prover]
pub proof fn lemma_acked_named(v: SpecConn, k: PacketKind, n: u64)
    requires
        named_told(v),
        conn_ld_ok(v),
        v.v_sent(k).largest_acked == Some(n),
    ensures
        named_in(v.rx_log, k, n),
{
    super::conn_vocab::unfold::lemma_unfold_v_sent(v, k);
    reveal(conn_ld_ok);
    let m = v.ld.steps.len() as int;
    assert(v.ld.at(m).la[sp(k)] == Some(n));
    let i = lemma_la_named(v.ld, k, m);
    reveal(named_told);
    assert(act_told(v.rx_log, v.ld.steps[i].act));
}

/// Each number of a range that loss recovery's history has as acknowledged is one that an ACK frame of a packet processed
/// acknowledges, whatever became of the connection.
pub proof fn theorem_range_told(v: SpecConn, i: int, pn: u64)
    requires
        named_told(v),
        0 <= i < v.ld.steps.len(),
        v.ld.steps[i].act matches LdAct::Acked { lo, hi, .. } && lo <= pn <= hi,
    ensures
        acked_in(v.rx_log, v.ld.steps[i].act->Acked_k, pn),
{
    reveal(named_told);
    assert(act_told(v.rx_log, v.ld.steps[i].act));
}

/// The histories of the satisfiability witnesses (api_spec/conn_vocab/sat.rs): no ACK frame in them.
pub open spec fn sat_run(r: LdRun) -> bool {
    r == sat_ld0() || r == sat_ld1() || r == sat_ld2() || r == sat_ldb() || r == sat_ld3() || r == sat_ldg()
}

pub proof fn lemma_sat_told(v: SpecConn)
    requires
        sat_run(v.ld),
    ensures
        named_told(v),
{
    assert(v.ld.steps.len() <= 6);
    lemma_told_none(v);
}

/// Their record tables count what they hold.
pub proof fn lemma_sat_exact(r: LdRun)
    requires
        sat_run(r),
    ensures
        crate::recovery::spaces::rec_exact(r.now_state().v),
{
    reveal(sat_d1);
    reveal(sat_d2);
    reveal(sat_d3);
    reveal_with_fuel(crate::api::recovery::stale_left_s, 2);
}

/// What the invariant refuses: a Largest Acknowledged in the history that no packet of the log names.
pub proof fn lemma_untold_rejects(v: SpecConn, i: int, k: PacketKind, n: u64)
    requires
        0 <= i < v.ld.steps.len(),
        v.ld.steps[i].act == (LdAct::Named { k, largest: n }),
        !named_in(v.rx_log, k, n),
    ensures
        !named_told(v),
{
    reveal(named_told);
    assert(!act_told(v.rx_log, v.ld.steps[i].act));
}

/// ... and a range with a number that no ACK frame of the log acknowledges.
pub proof fn lemma_unranged_rejects(v: SpecConn, i: int, pn: u64)
    requires
        0 <= i < v.ld.steps.len(),
        v.ld.steps[i].act matches LdAct::Acked { lo, hi, .. } && lo <= pn <= hi,
        !acked_in(v.rx_log, v.ld.steps[i].act->Acked_k, pn),
    ensures
        !named_told(v),
{
    if named_told(v) {
        theorem_range_told(v, i, pn);
    }
}

} // verus!
