//! When loss recovery's history marks the window used or not (RFC 9002 §7.8), and what it counts of a burst (§7.7): a mark is the last step
//! of a poll that sent nothing, so between two marks the flag only goes up; and the burst counted goes up with packets sent alone, and is
//! nothing after a packet processed.
use super::conn_api::SpecRecord;
use super::conn_step::conn_step_on_datagram;
use super::conn_view::SpecConn;
use super::conn_vocab::unfold::{lemma_unfold_v_dgram_took, lemma_unfold_v_rx_rec_req};
use super::ld_heard::did_one;
use super::ld_run::*;
use super::ld_after::lemma_step_at;
use crate::api::ld_timer::LdEnv;
use crate::api::recovery::*;
use crate::conn::*;
use crate::datagram::{PathId, SpecPlain};
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// No step of `n` from the `i`th on marks the window.
#[verifier::opaque]
pub open spec fn unmarked(n: LdRun, i: int) -> bool {
    forall|v: int| i <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Limited)
}

/// ... or the last alone does.
#[verifier::opaque]
pub open spec fn marks_last(n: LdRun, i: int) -> bool {
    forall|v: int| i <= v < n.steps.len() - 1 ==> !((#[trigger] n.steps[v]).act is Limited)
}

pub proof fn lemma_marks_none(n: LdRun, i: int)
    requires
        n.steps.len() <= i,
    ensures
        unmarked(n, i),
        marks_last(n, i),
{
    reveal(unmarked);
    reveal(marks_last);
}

pub proof fn lemma_unmarked_last(n: LdRun, i: int)
    requires
        unmarked(n, i),
    ensures
        marks_last(n, i),
{
    reveal(unmarked);
    reveal(marks_last);
}

pub proof fn lemma_marks_trans(a: LdRun, b: LdRun, c: LdRun)
    requires
        b.grew(a),
        c.grew(b),
        unmarked(b, a.steps.len() as int),
        marks_last(c, b.steps.len() as int),
    ensures
        marks_last(c, a.steps.len() as int),
        unmarked(c, b.steps.len() as int) ==> unmarked(c, a.steps.len() as int),
{
    reveal(unmarked);
    reveal(marks_last);
    super::ld_rtt::lemma_steps_kept(a, b, c);
    assert forall|v: int| a.steps.len() <= v < b.steps.len() implies !((#[trigger] c.steps[v]).act is Limited) by {
        assert(c.steps[v] == b.steps[v]);
    }
}

pub proof fn lemma_marks_polled(o: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        ld_polled(o, n, mad, none),
    ensures
        marks_last(n, o.steps.len() as int),
        !none ==> unmarked(n, o.steps.len() as int),
{
    reveal(ld_polled);
    reveal(unmarked);
    reveal(marks_last);
}

pub proof fn lemma_marks_timed(o: LdRun, n: LdRun, e: LdEnv, t: u64)
    requires
        ld_by(o, n, LdCause::Timer { e, t }),
    ensures
        unmarked(n, o.steps.len() as int),
        marks_last(n, o.steps.len() as int),
{
    reveal(ld_by);
    reveal(unmarked);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Limited) by {
        assert(caused(LdCause::Timer { e, t }, n.steps[v].act));
    }
    lemma_unmarked_last(n, o.steps.len() as int);
}

/// The flag of path `q` at step `j`, not up, was not up at step `i`, if no step between marks it.
pub proof fn lemma_flag_back(r: LdRun, i: int, j: int, q: PathId)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Limited),
        r.at(j).v.cc.contains_key(q),
        !r.at(j).v.cc[q].app_limited,
    ensures
        r.at(i).v.cc.contains_key(q),
        !r.at(i).v.cc[q].app_limited,
    decreases j - i,
{
    if i < j {
        lemma_step_at(r, j - 1);
        super::ld_fate::lemma_fit(r, j - 1);
        assert(!(r.steps[j - 1].act is Limited));
        lemma_flagged_step(r.at(j - 1), r.steps[j - 1].act, r.at(j), q);
        lemma_flag_back(r, i, j - 1, q);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_flagged_step(a: LdState, act: LdAct, b: LdState, q: PathId)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        !(act is Limited),
        b.v.cc.contains_key(q),
        !b.v.cc[q].app_limited,
    ensures
        a.v.cc.contains_key(q),
        !a.v.cc[q].app_limited,
{
}

/// The bytes of the packets sent by the steps `i` to `j`.
pub open spec fn sent_bytes(r: LdRun, i: int, j: int) -> nat
    decreases j - i,
{
    if j <= i || j <= 0 || j > r.steps.len() {
        0
    } else {
        sent_bytes(r, i, j - 1) + match r.steps[j - 1].act {
            LdAct::Sent { r, .. } => r.size as nat,
            _ => 0,
        }
    }
}

/// The burst counted goes up by the packets sent alone.
pub proof fn lemma_burst_sum(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        r.at(j).v.burst_sent <= r.at(i).v.burst_sent + sent_bytes(r, i, j),
    decreases j - i,
{
    if i < j {
        lemma_step_at(r, j - 1);
        lemma_burst_step(r.at(j - 1), r.steps[j - 1].act, r.at(j));
        lemma_burst_sum(r, i, j - 1);
    }
}

proof fn lemma_burst_step(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
    ensures
        b.v.burst_sent <= a.v.burst_sent + match act {
            LdAct::Sent { r, .. } => r.size as nat,
            _ => 0,
        },
{
}

/// A new burst allowance is among the steps of `n` from the `i`th on.
#[verifier::opaque]
pub open spec fn renewed(n: LdRun, i: int) -> bool {
    exists|v: int| i <= v < n.steps.len() && (#[trigger] n.steps[v]).act is Burst
}

/// ... and stays among those of a history that goes on.
pub proof fn lemma_renewed_on(m: LdRun, n: LdRun, i: int, i2: int)
    requires
        renewed(m, i),
        0 <= i2 <= i,
        n.grew(m),
    ensures
        renewed(n, i2),
{
    reveal(renewed);
    reveal(LdRun::grew);
    let v = choose|v: int| i <= v < m.steps.len() && (#[trigger] m.steps[v]).act is Burst;
    assert(n.steps.subrange(0, m.steps.len() as int)[v] == n.steps[v]);
}

/// The bytes of the packets `xs`.
pub open spec fn rec_bytes(xs: Seq<(PacketKind, SpecRecord)>) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 { 0 } else { rec_bytes(xs.drop_last()) + xs.last().1.size as nat }
}

/// What the steps `i` to `j` sent, of all that was.
pub proof fn lemma_sent_rec(r: LdRun, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
    ensures
        rec_bytes(sents(r.steps.take(j))) == rec_bytes(sents(r.steps.take(i))) + sent_bytes(r, i, j),
    decreases j - i,
{
    if i < j {
        lemma_sent_rec(r, i, j - 1);
        let (s, t) = (r.steps.take(j - 1), r.steps.take(j));
        assert(t.drop_last() =~= s);
        assert(t.last() == r.steps[j - 1]);
        reveal(sents);
        let xs = act_sent(t.last().act);
        if xs.len() == 0 {
            assert(sents(s) + xs =~= sents(s));
        } else {
            assert((sents(s) + xs).drop_last() =~= sents(s));
            assert((sents(s) + xs).last() == xs[0]);
        }
    }
}

/// After one, only what was sent is counted.
pub proof fn lemma_renewed_sent(n: LdRun, i: int)
    requires
        ld_ok(n),
        0 <= i <= n.steps.len(),
        renewed(n, i),
    ensures
        n.now_state().v.burst_sent <= sent_bytes(n, i, n.steps.len() as int),
{
    reveal(renewed);
    let z = n.steps.len() as int;
    let v = choose|v: int| i <= v < n.steps.len() && (#[trigger] n.steps[v]).act is Burst;
    lemma_step_at(n, v);
    lemma_burst_sum(n, v + 1, z);
    lemma_sent_rec(n, i, v + 1);
    lemma_sent_rec(n, v + 1, z);
    lemma_sent_rec(n, i, z);
}

/// One event takes the history on.
proof fn lemma_ev_grew(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        rx_rec_ev_ok(o, n, e, path, packets, now, tp, at),
    ensures
        n.ld.grew(o.ld),
        e is Burst ==> renewed(n.ld, o.ld.steps.len() as int),
{
    match e {
        RxRecEv::AddPath(q) => {
            let s = super::evict::path_slot(q);
            if did_one(o.ld, n.ld, LdAct::Path { q: s }) {
                super::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Path { q: s });
            } else {
                super::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Reset { q: s });
            }
        },
        RxRecEv::DiscardInitial(i) => super::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Discard { k: PacketKind::Initial }),
        RxRecEv::Ack(i, j) => {
            let f = rx_frame(packets, i, j)->0;
            super::ld_after::lemma_frame_grew(o.ld, n.ld, (packets[i as int].kind, f), now, tp);
        },
        RxRecEv::Challenge(i, j) => lemma_grew_refl(o.ld),
        RxRecEv::Validated(q, i, j) => super::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Reset { q: super::evict::path_slot(q) }),
        RxRecEv::Burst(i) => {
            super::ld_heard::lemma_heard_one_grew(o.ld, n.ld, LdAct::Burst);
            reveal(renewed);
            assert(n.ld.steps[o.ld.steps.len() as int].act is Burst);
        },
        RxRecEv::Moved(i, j) => lemma_grew_refl(o.ld),
    }
}

proof fn lemma_evs_renewed(t: Seq<RecSt>, evs: Seq<RxRecEv>, x: int, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId, y: int)
    requires
        t.len() == evs.len() + 1,
        0 <= x <= evs.len(),
        forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, tp, at),
        0 <= y < evs.len() && evs[y] is Burst,
    ensures
        t[x].ld.grew(t[0].ld),
        y < x ==> renewed(t[x].ld, t[0].ld.steps.len() as int),
    decreases x,
{
    if x > 0 {
        lemma_evs_renewed(t, evs, x - 1, path, packets, now, tp, at, y);
        assert(rx_rec_ev_ok(t[x - 1], t[x - 1 + 1], evs[x - 1], path, packets, now, tp, at));
        lemma_ev_grew(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
        lemma_grew_trans(t[0].ld, t[x - 1].ld, t[x].ld);
        let l = t[0].ld.steps.len() as int;
        assert(l <= t[x - 1].ld.steps.len()) by {
            reveal(LdRun::grew);
        }
        lemma_grew_refl(t[x].ld);
        if y == x - 1 {
            lemma_renewed_on(t[x].ld, t[x].ld, t[x - 1].ld.steps.len() as int, l);
        } else if y < x - 1 {
            lemma_renewed_on(t[x - 1].ld, t[x].ld, l, l);
        }
    } else {
        lemma_grew_refl(t[0].ld);
    }
}

/// Loss recovery is there after a datagram if it was before.
pub proof fn lemma_rs_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
    ensures
        (b.rs is Some) == (a.rs is Some),
{
    let (w, req) = (b.v_rx_paths(a, len as nat, rand), b.v_rx_rec_req(a, path));
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, b.v_now_spec(), a.v_peer_ack_tp_spec(), req, w);
}

/// A datagram with a packet processed gives a new allowance.
pub proof fn lemma_renewed_datagram(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, took: Seq<bool>, z: int)
    requires
        a.rs is Some,
        b.rs is Some,
        conn_step_on_datagram(a, b, path, len, packets, error, now, rand),
        b.v_dgram_took(a, path, packets, took),
        0 <= z < took.len() && took[z],
    ensures
        renewed(b.ld, a.ld.steps.len() as int),
{
    let (w, req) = (b.v_rx_paths(a, len as nat, rand), b.v_rx_rec_req(a, path));
    let at = w.a.active_spec();
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, w);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld, active: w.a.active_spec() }, RecSt { v: b.rs->0, ld: b.ld, active: w.b.active_spec() },
        evs, t, path, packets, t0, tp, at, req) && rx_paths_ok(w, evs, path, packets, t0, tp);
    let (k, pn) = (packets[z].kind, packets[z].pn);
    assert((req.recorded)((k, pn))) by {
        lemma_unfold_v_rx_rec_req(b, a, path);
        lemma_unfold_v_dgram_took(b, a, path, packets, took);
        assert(took_pn(packets, took, k, pn));
    }
    let i = choose|i: int| 0 <= i < packets.len() && (#[trigger] packets[i]).kind == k && packets[i].pn == pn && evs.contains(RxRecEv::Burst(i as nat));
    let y = choose|y: int| 0 <= y < evs.len() && evs[y] == RxRecEv::Burst(i as nat);
    lemma_evs_renewed(t, evs, evs.len() as int, path, packets, t0, tp, at, y);
}

// =====================================================================================================================
// No allowance without a reason
// =====================================================================================================================

pub proof fn lemma_unrenewed_none(n: LdRun, i: int)
    requires
        n.steps.len() <= i,
    ensures
        !renewed(n, i),
{
    reveal(renewed);
}

/// Two stretches of a history with none.
pub proof fn lemma_unrenewed_cat(m: LdRun, n: LdRun, i: int)
    requires
        0 <= i,
        n.grew(m),
        !renewed(m, i),
        !renewed(n, m.steps.len() as int),
    ensures
        !renewed(n, i),
{
    reveal(renewed);
    reveal(LdRun::grew);
    assert forall|v: int| i <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Burst) by {
        if v < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[v] == n.steps[v]);
            assert(m.steps[v] == n.steps[v]);
        }
    }
}

/// TLS's and the glue's steps open none.
pub proof fn lemma_unrenewed_shed(o: LdRun, n: LdRun)
    requires
        super::ld_frames::ld_shed(o, n),
    ensures
        !renewed(n, o.steps.len() as int),
{
    reveal(super::ld_frames::ld_shed);
    reveal(renewed);
}

pub proof fn lemma_unrenewed_pumped(o: LdRun, n: LdRun, mad: u64)
    requires
        super::ld_heard::pumped(o, n, mad, false),
    ensures
        !renewed(n, o.steps.len() as int),
{
    reveal(renewed);
}

/// Nor does a poll.
pub proof fn lemma_unrenewed_polled(o: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        ld_polled(o, n, mad, none),
    ensures
        !renewed(n, o.steps.len() as int),
{
    reveal(ld_polled);
    reveal(renewed);
}

/// Of a datagram's events only a packet recorded opens one.
#[verifier::spinoff_prover]
proof fn lemma_ev_unrenewed(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        rx_rec_ev_ok(o, n, e, path, packets, now, tp, at),
        !(e is Burst),
    ensures
        !renewed(n.ld, o.ld.steps.len() as int),
{
    reveal(renewed);
    if let RxRecEv::Ack(i, j) = e {
        let (k, f) = (packets[i as int].kind, rx_frame(packets, i, j)->0->Ack_0);
        let t = clamped(now, o.ld.now_state().clock);
        reveal(super::ld_heard::ld_ack);
        reveal(ld_by);
        reveal(LdRun::grew);
        let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n.ld, LdCause::Ack { k, a: f, now: t, q, mad: tp.mad }) && did_one(o.ld, m, LdAct::Named { k, largest: f.largest });
        let z = o.ld.steps.len() as int;
        assert(n.ld.steps.subrange(0, z + 1)[z] == m.steps[z]);
    }
}

proof fn lemma_evs_unrenewed(t: Seq<RecSt>, evs: Seq<RxRecEv>, x: int, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        t.len() == evs.len() + 1,
        0 <= x <= evs.len(),
        forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, tp, at),
        forall|x: int| 0 <= x < evs.len() ==> !((#[trigger] evs[x]) is Burst),
    ensures
        !renewed(t[x].ld, t[0].ld.steps.len() as int),
    decreases x,
{
    if x > 0 {
        lemma_evs_unrenewed(t, evs, x - 1, path, packets, now, tp, at);
        assert(rx_rec_ev_ok(t[x - 1], t[x - 1 + 1], evs[x - 1], path, packets, now, tp, at));
        lemma_ev_grew(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
        lemma_ev_unrenewed(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
        lemma_unrenewed_cat(t[x - 1].ld, t[x].ld, t[0].ld.steps.len() as int);
    } else {
        lemma_unrenewed_none(t[0].ld, t[0].ld.steps.len() as int);
    }
}

/// One pass over a datagram (`api_spec::passes`) with no packet processed gives no new allowance.
#[verifier::spinoff_prover]
pub proof fn lemma_unrenewed_pass(a: SpecConn, b: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>,
    now: u64, rand: Seq<u8>, first: bool, took: Seq<bool>)
    requires
        a.rs is Some,
        b.rs is Some,
        super::conn_step::conn_step_pass(a, b, path, len, packets, error, now, rand, first),
        b.v_dgram_took(a, path, packets, took),
        forall|z: int| 0 <= z < took.len() ==> !#[trigger] took[z],
    ensures
        !renewed(b.ld, a.ld.steps.len() as int),
{
    let (w, req) = (crate::conn::paths_in(b.v_rx_paths(a, len as nat, rand), first), b.v_rx_rec_req(a, path));
    let at = w.a.active_spec();
    let (t0, tp) = (b.v_now_spec(), a.v_peer_ack_tp_spec());
    lemma_rx_rec_steps_unfold(a.rs, b.rs, a.ld, b.ld, path, packets, t0, tp, req, w);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: a.rs->0, ld: a.ld, active: w.a.active_spec() }, RecSt { v: b.rs->0, ld: b.ld, active: w.b.active_spec() },
        evs, t, path, packets, t0, tp, at, req) && rx_paths_ok(w, evs, path, packets, t0, tp);
    assert forall|x: int| 0 <= x < evs.len() implies !((#[trigger] evs[x]) is Burst) by {
        if let RxRecEv::Burst(i) = evs[x] {
            lemma_unfold_v_rx_rec_req(b, a, path);
            lemma_unfold_v_dgram_took(b, a, path, packets, took);
            let (k, pn) = (packets[i as int].kind, packets[i as int].pn);
            assert(evs.contains(evs[x]));
            assert(rx_ev_recorded(evs[x], packets, req));
            assert((req.recorded)((k, pn)));
            assert(took_pn(packets, took, k, pn));
        }
    }
    lemma_evs_unrenewed(t, evs, evs.len() as int, path, packets, t0, tp, at);
}

} // verus!
