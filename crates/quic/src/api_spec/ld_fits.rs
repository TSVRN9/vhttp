//! What the datagrams of a transmit fit in (RFC 9002 §7, §7.7): between two calls that are no polls, the packets that are no probes of a PTO
//! stay within the window and the burst limit as they stood at their datagram's first, and no lost packet waited for the controller then; and
//! each datagram of data sent while a space owes a probe is one.
use vstd::prelude::*;

use super::conn_api::SpecRecovery;
use super::ld_after::lemma_step_at;
use super::ld_fate::{lemma_fit, lemma_sents_take};
use super::ld_marks::*;
use super::ld_out::*;
use super::ld_path::*;
use super::ld_run::*;
use crate::api::recovery::*;

verus! {

/// A step of a poll for a datagram.
pub open spec fn poll_act(act: LdAct) -> bool {
    act is Number || act is Sent || makes_room(act) || act is LossTime || act is Limited || act is Lapse
}

/// From step `i` on the history went by polls alone, and they sent no stream data again that was reported acknowledged.
#[verifier::opaque]
pub open spec fn polls_on(n: LdRun, i: int) -> bool {
    &&& forall|v: int| i <= v < n.steps.len() ==> poll_act((#[trigger] n.steps[v]).act)
    &&& room_scarce(n, i)
    &&& super::ld_reported::sends_anew(n, i)
}

/// Polls give up no space.
pub proof fn lemma_polls_gen(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        n.grew(o),
        polls_on(n, o.steps.len() as int),
    ensures
        n.now_state().v.space_gen == o.now_state().v.space_gen,
{
    reveal(polls_on);
    reveal(LdRun::grew);
    lemma_gen_along(o, n, n.steps.len() as int);
}

proof fn lemma_gen_along(o: LdRun, n: LdRun, i: int)
    requires
        ld_ok(n),
        n.first == o.first,
        o.steps.is_prefix_of(n.steps),
        o.steps.len() <= i <= n.steps.len(),
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> poll_act((#[trigger] n.steps[v]).act),
    ensures
        n.at(i).v.space_gen == o.now_state().v.space_gen,
    decreases i,
{
    reveal(super::ld_run::ld_ok);
    if i == o.steps.len() {
        if i > 0 {
            assert(n.steps[i - 1] == o.steps[i - 1]);
        }
    } else {
        lemma_gen_along(o, n, i - 1);
        assert(poll_act(n.steps[i - 1].act));
        assert(ld_step(n.at(i - 1), n.steps[i - 1].act, n.steps[i - 1].to));
        super::ld_fate::lemma_gen_same(n.at(i - 1), n.steps[i - 1].act, n.steps[i - 1].to);
    }
}

pub proof fn lemma_polls_none(n: LdRun, i: int)
    requires
        i >= n.steps.len(),
    ensures
        polls_on(n, i),
{
    reveal(polls_on);
    reveal(super::ld_reported::sends_anew);
}

/// One poll more.
pub proof fn lemma_polls_then(a: LdRun, b: LdRun, c: LdRun, mad: u64, none: bool)
    requires
        b.grew(a),
        polls_on(b, a.steps.len() as int),
        ld_polled(b, c, mad, none),
        super::ld_reported::sends_anew(c, b.steps.len() as int),
    ensures
        polls_on(c, a.steps.len() as int),
{
    reveal(polls_on);
    reveal(ld_polled);
    assert(super::ld_reported::sends_anew(c, a.steps.len() as int)) by {
        super::ld_reported::lemma_anew_then(a, b, c);
    }
    reveal(LdRun::grew);
    let m = b.steps.len() as int;
    assert forall|v: int| 0 <= v < m implies #[trigger] c.steps[v] == b.steps[v] by {
        assert(c.steps.subrange(0, m)[v] == b.steps[v]);
    }
    assert forall|v: int| a.steps.len() <= v < c.steps.len() implies poll_act((#[trigger] c.steps[v]).act) by {}
    assert forall|v: int| a.steps.len() <= v < c.steps.len() && makes_room((#[trigger] c.steps[v]).act) implies scarce(c.steps[v].act, c.at(v)) by {
        if v < m {
            assert(c.steps[v] == b.steps[v]);
            assert(c.at(v) == b.at(v));
        }
    }
}

/// The records leave no room for data.
pub open spec fn full(v: SpecRecovery) -> bool {
    v.records_total >= crate::api::recovery::N_DATA
}

/// One step of a poll, on path 0.
#[verifier::spinoff_prover]
proof fn lemma_poll_step(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        poll_act(act),
        makes_room(act) ==> scarce(act, a),
        homely(act, 0),
        a.v.cc.dom() == set![0],
    ensures
        b.v.burst_sent >= a.v.burst_sent,
        makes_room(act) || full(a.v) ==> full(b.v),
        !makes_room(act) ==> b.v.backlog == a.v.backlog && b.v.space_gen == a.v.space_gen && b.v.cc[0].cwnd == a.v.cc[0].cwnd,
        !makes_room(act) && !(act is Sent) ==> b.v.burst_sent == a.v.burst_sent && b.v.cc[0].bytes_in_flight == a.v.cc[0].bytes_in_flight,
        (act matches LdAct::Sent { r, probe, .. } && !probe) ==> {
            let r = act->Sent_r;
            &&& r.size > 0 ==> (!cc_gated(r.path_datagram, r.frames) ==> !full(a.v)) && !lost_pending(a.v) && a.v.cc[0].bytes_in_flight + r.size <= a.v.cc[0].cwnd && a.v.burst_sent + r.size
                <= BURST
            &&& b.v.burst_sent == a.v.burst_sent + r.size
            &&& b.v.cc[0].bytes_in_flight == a.v.cc[0].bytes_in_flight + r.size
        },
{
}

proof fn lemma_poll_at(r: LdRun, i: int, v: int)
    requires
        ld_ok(r),
        homed(r, 0),
        polls_on(r, i),
        0 <= i <= v < r.steps.len(),
    ensures
        ld_step(r.at(v), r.steps[v].act, r.at(v + 1)),
        rec_inv(r.at(v).v),
        poll_act(r.steps[v].act),
        makes_room(r.steps[v].act) ==> scarce(r.steps[v].act, r.at(v)),
        homely(r.steps[v].act, 0),
        r.at(v).v.cc.dom() == set![0],
{
    reveal(polls_on);
    lemma_step_at(r, v);
    lemma_fit(r, v);
    lemma_homed(r, 0, v);
    reveal(homed);
}

/// Once a record made room, the records leave none for data.
proof fn lemma_full_on(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        homed(r, 0),
        polls_on(r, i),
        0 <= i <= j <= r.steps.len(),
        exists|v: int| i <= v < j && makes_room((#[trigger] r.steps[v]).act),
    ensures
        full(r.at(j).v),
    decreases j - i,
{
    let v = choose|v: int| i <= v < j && makes_room((#[trigger] r.steps[v]).act);
    lemma_poll_at(r, i, j - 1);
    lemma_poll_step(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    if v < j - 1 {
        lemma_full_on(r, i, j - 1);
    }
}

/// None of the packets that the steps `p` to `j` sent is a probe.
#[verifier::opaque]
pub open spec fn unprobing(r: LdRun, p: int, j: int) -> bool {
    forall|v: int| p <= v < j ==> ((#[trigger] r.steps[v]).act matches LdAct::Sent { probe, .. } ==> !probe)
}

/// Steps that number and send alone, no probe.
proof fn lemma_even(r: LdRun, i: int, p: int, j: int)
    requires
        ld_ok(r),
        homed(r, 0),
        polls_on(r, i),
        unprobing(r, p, j),
        0 <= i <= p <= j <= r.steps.len(),
        forall|v: int| p <= v < j ==> !makes_room((#[trigger] r.steps[v]).act),
    ensures
        r.at(j).v.backlog == r.at(p).v.backlog,
        r.at(j).v.space_gen == r.at(p).v.space_gen,
        r.at(j).v.cc[0].cwnd == r.at(p).v.cc[0].cwnd,
        r.at(j).v.cc[0].bytes_in_flight == r.at(p).v.cc[0].bytes_in_flight + sent_bytes(r, p, j),
        r.at(j).v.burst_sent == r.at(p).v.burst_sent + sent_bytes(r, p, j),
    decreases j - p,
{
    if p < j {
        reveal(unprobing);
        lemma_even(r, i, p, j - 1);
        lemma_poll_at(r, i, j - 1);
        lemma_poll_step(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// The packets that the steps `p` to `u` sent, none a probe, fit together in the burst limit as step `p` found it. If the last does more than
/// validate a path or bring HANDSHAKE_DONE, no poll before gave a packet up, no loss waited for the controller, and they fit in the window, too. One
/// of those two may take of the records kept for probes (`cc_gated`), so it may go once a poll before it made room among the records, and then the
/// window is what that left.
#[verifier::spinoff_prover]
pub proof fn lemma_fits(r: LdRun, i: int, p: int, u: int)
    requires
        ld_ok(r),
        homed(r, 0),
        polls_on(r, i),
        unprobing(r, p, u + 1),
        0 <= i <= p <= u < r.steps.len(),
        r.steps[u].act matches LdAct::Sent { r, .. } && r.size > 0,
    ensures
        records_act(r.steps[u].act) ==> {
            &&& forall|v: int| i <= v <= u ==> !makes_room((#[trigger] r.steps[v]).act)
            &&& !lost_pending(r.at(p).v)
            &&& r.at(p).v.cc[0].bytes_in_flight + sent_bytes(r, p, u + 1) <= r.at(p).v.cc[0].cwnd
        },
        r.at(p).v.burst_sent + sent_bytes(r, p, u + 1) <= BURST,
{
    lemma_poll_at(r, i, u);
    lemma_poll_step(r.at(u), r.steps[u].act, r.at(u + 1));
    assert(!(r.steps[u].act->Sent_probe)) by { reveal(unprobing); }
    assert(unprobing(r, p, u)) by { reveal(unprobing); }
    lemma_polls_spent(r, i, p, u);
    if records_act(r.steps[u].act) {
        assert forall|v: int| i <= v <= u implies !makes_room((#[trigger] r.steps[v]).act) by {
            if makes_room(r.steps[v].act) {
                lemma_full_on(r, i, u);
            }
        }
        lemma_even(r, i, p, u);
    }
}

/// The same of the window where no record made room from step `p` to `u`, whatever gate the packets have: one that may take of the
/// records kept for probes is held to the window and to the losses that wait, too (`cc_gated`).
pub proof fn lemma_fits_apart(r: LdRun, i: int, p: int, u: int)
    requires
        ld_ok(r),
        homed(r, 0),
        polls_on(r, i),
        unprobing(r, p, u + 1),
        0 <= i <= p <= u < r.steps.len(),
        r.steps[u].act matches LdAct::Sent { r, .. } && r.size > 0,
        forall|v: int| p <= v <= u ==> !makes_room((#[trigger] r.steps[v]).act),
    ensures
        !lost_pending(r.at(p).v),
        r.at(p).v.cc[0].bytes_in_flight + sent_bytes(r, p, u + 1) <= r.at(p).v.cc[0].cwnd,
{
    lemma_poll_at(r, i, u);
    lemma_poll_step(r.at(u), r.steps[u].act, r.at(u + 1));
    assert(!(r.steps[u].act->Sent_probe)) by { reveal(unprobing); }
    assert(unprobing(r, p, u)) by { reveal(unprobing); }
    lemma_even(r, i, p, u);
}

/// A poll makes room only before its first packet (`ld_polled`): where it did, it had sent none.
pub proof fn lemma_polled_rooms(o: LdRun, n: LdRun, mad: u64, none: bool, v: int)
    requires
        ld_polled(o, n, mad, none),
        o.steps.len() <= v < n.steps.len(),
        makes_room(n.steps[v].act),
    ensures
        sents(n.steps.take(v)) == sents(o.steps),
{
    reveal(ld_polled);
    reveal(LdRun::grew);
    let m = o.steps.len() as int;
    if !(n.steps[v].act is Evicted) {
        assert forall|w: int| m <= w < v implies !((#[trigger] n.steps[w]).act is Sent) by {
            assert(room_first(n, m));
        }
        lemma_none_sents(n.steps, m, v);
        assert(n.steps.take(m) =~= n.steps.subrange(0, m));
    }
}

/// Steps that send nothing add to no list of what was sent.
proof fn lemma_none_sents(s: Seq<LdStep>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
        forall|w: int| i <= w < j ==> !((#[trigger] s[w]).act is Sent),
    ensures
        sents(s.take(j)) == sents(s.take(i)),
    decreases j - i,
{
    if i < j {
        lemma_none_sents(s, i, j - 1);
        lemma_sents_take(s, j - 1);
        assert(act_sent(s[j - 1].act) =~= Seq::empty());
        assert(sents(s.take(j - 1)) + act_sent(s[j - 1].act) =~= sents(s.take(j - 1)));
    }
}

/// The steps of polls lower no count of a burst, and each packet that is no probe is counted (RFC 9002 §7.7).
pub proof fn lemma_polls_spent(r: LdRun, i: int, p: int, j: int)
    requires
        ld_ok(r),
        homed(r, 0),
        polls_on(r, i),
        0 <= i <= p <= j <= r.steps.len(),
    ensures
        r.at(p).v.burst_sent <= r.at(j).v.burst_sent,
        unprobing(r, p, j) ==> r.at(p).v.burst_sent + sent_bytes(r, p, j) <= r.at(j).v.burst_sent,
    decreases j - p,
{
    if p < j {
        reveal(unprobing);
        lemma_polls_spent(r, i, p, j - 1);
        lemma_poll_at(r, i, j - 1);
        lemma_poll_step(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    }
}

/// While no PTO fires the spaces that owe a probe grow no more, and a packet of data pays for one.
pub proof fn lemma_owing_on(r: LdRun, p: int, j: int)
    requires
        ld_ok(r),
        0 <= p <= j <= r.steps.len(),
        forall|v: int| p <= v < j ==> !((#[trigger] r.steps[v]).act is Pto),
    ensures
        owing(r.at(j).v) <= owing(r.at(p).v),
        owing(r.at(p).v) > 0 && (exists|v: int| p <= v < j && data_act((#[trigger] r.steps[v]).act)) ==> owing(r.at(j).v) < owing(r.at(p).v),
    decreases j - p,
{
    if p < j {
        lemma_owing_on(r, p, j - 1);
        lemma_step_at(r, j - 1);
        lemma_owes_apart(r, j - 1);
        lemma_owing_step(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    }
}

/// A packet sent that the records kept for probes hold back.
pub open spec fn records_act(act: LdAct) -> bool {
    act matches LdAct::Sent { r, .. } && !cc_gated(r.path_datagram, r.frames)
}

/// A packet sent that does more than validate a path.
pub open spec fn data_act(act: LdAct) -> bool {
    act matches LdAct::Sent { r, .. } && !r.path_datagram
}

/// A probe is one of data, and some space owed it.
pub proof fn lemma_probe_paid(r: LdRun, p: int, v: int)
    requires
        ld_ok(r),
        0 <= p <= v < r.steps.len(),
        forall|w: int| p <= w < v ==> !((#[trigger] r.steps[w]).act is Pto),
        r.steps[v].act matches LdAct::Sent { probe, .. } && probe,
    ensures
        data_act(r.steps[v].act),
        owing(r.at(p).v) > 0,
{
    lemma_step_at(r, v);
    lemma_owing_on(r, p, v);
}

} // verus!
