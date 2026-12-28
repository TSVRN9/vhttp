//! A PING goes only as a probe (RFC 9000 §13.2.1, RFC 9002 §6.2.4): a poll sends one in a space only while the history of loss
//! recovery owes that space a probe, and a poll raises no such debt and pays that of each space it sends an ack-eliciting packet of.
use super::acks::{owes_probe, pings_owed};
use super::conn_step::conn_step_poll_transmit;
use super::conn_view::SpecConn;
use super::conn_vocab::unfold::{lemma_unfold_v_packet_said, lemma_unfold_v_phase_spec};
use super::ld_fate::{lemma_fit, lemma_sents_grow, lemma_sents_take};
use super::ld_late::unfired;
use super::ld_run::*;
use super::ld_sent::{carries, conn_sent_counted, elic, flying, on_path, path_alone, sent_more};
use super::ld_thm::lemma_at;
use super::rec_at::rec_at;
use crate::api::recovery::sp;
use crate::conn::only_close;
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// Space `k` owes a probe in state `s`.
pub open spec fn owes_in(s: LdState, k: PacketKind) -> bool {
    s.v.probes_owed[sp(k)] > 0
}

/// Of each space of which `ps` has an ack-eliciting packet that does more than validate a path, no probe is owed after it. One with a path's frames has
/// no others.
pub open spec fn probes_paid(b: LdRun, ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < ps.len() && elic(#[trigger] ps[i]) ==> path_alone(ps[i]) && (on_path(ps[i]) || !owes_probe(b, ps[i].kind))
}

/// A step that is no PTO makes no space owe a probe, and an ack-eliciting packet that does more than validate a path leaves its own owing none.
pub proof fn lemma_owes_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        a.v.probes_owed.len() == 3,
        !(act is Pto),
    ensures
        owes_in(b, k) ==> owes_in(a, k),
        act matches LdAct::Sent { k: j, r, .. } ==> j == k && !r.path_datagram ==> !owes_in(b, k),
{
}

/// The run goes on from `a` to `b` by a poll's steps, up to step `i`.
proof fn lemma_polled_owes(a: LdRun, b: LdRun, mad: u64, none: bool, i: int)
    requires
        ld_polled(a, b, mad, none),
        ld_ok(b),
        a.steps.len() <= i <= b.steps.len(),
    ensures
        forall|k: PacketKind| #[trigger] owes_in(b.at(i), k) ==> owes_probe(a, k),
        forall|n: int|
            sents(a.steps).len() <= n < sents(b.steps.take(i)).len() && !sents(b.steps.take(i))[n].1.path_datagram ==> !owes_in(
                b.at(i),
                (#[trigger] sents(b.steps.take(i))[n]).0,
            ),
    decreases i,
{
    reveal(ld_polled);
    reveal(LdRun::grew);
    if i == a.steps.len() {
        assert(b.steps.take(i) =~= a.steps);
        assert(b.at(i) == a.now_state());
    } else {
        let m = i - 1;
        lemma_polled_owes(a, b, mad, none, m);
        lemma_at(b, m);
        lemma_fit(b, m);
        lemma_sents_take(b.steps, m);
        let act = b.steps[m].act;
        assert(!(act is Pto));
        assert forall|k: PacketKind| #[trigger] owes_in(b.at(i), k) implies owes_probe(a, k) by {
            lemma_owes_step(b.at(m), act, b.at(i), k);
        }
        let (x, y) = (sents(b.steps.take(m)), sents(b.steps.take(i)));
        assert forall|n: int| sents(a.steps).len() <= n < y.len() && !y[n].1.path_datagram implies !owes_in(b.at(i), (#[trigger] y[n]).0) by {
            lemma_owes_step(b.at(m), act, b.at(i), y[n].0);
            if n < x.len() {
                assert(y[n] == x[n]);
            }
        }
    }
}

/// An ack-eliciting packet is one of those in flight.
proof fn lemma_flying_has(ps: Seq<SpecOutPacket>, j: int) -> (i: int)
    requires
        0 <= j < ps.len(),
        elic(ps[j]),
    ensures
        0 <= i < flying(ps).len(),
        flying(ps)[i] == ps[j],
    decreases ps.len(),
{
    let qs = ps.drop_last();
    if j == ps.len() - 1 {
        flying(ps).len() - 1
    } else {
        lemma_flying_has(qs, j)
    }
}

/// One poll of a connection: whatever of `d` is a PING was owed, and what an open one still owes it owed before, no probe of a space of which
/// `d` has an ack-eliciting packet that does more than validate a path.
pub proof fn lemma_poll_pings(a: SpecConn, b: SpecConn, t: u64, r: Option<SpecOutDatagram>)
    requires
        a.v_phase_spec() is Open ==> rec_at(a, t),
        conn_step_poll_transmit(a, b, t, r),
    ensures
        r matches Some(d) ==> forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j] is Ping ==> a.v_phase_spec() is Open && owes_probe(
                a.ld,
                d.packets[i].kind,
            ),
        a.v_phase_spec() is Open && b.v_phase_spec() is Open ==> {
            &&& b.ld.grew(a.ld) && unfired(b.ld, a.ld.steps.len() as int)
            &&& forall|k: PacketKind| #[trigger] owes_probe(b.ld, k) ==> owes_probe(a.ld, k)
            &&& r matches Some(d) ==> probes_paid(b.ld, d.packets)
        },
{
    if let Some(d) = r {
        assert forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j] is Ping implies a.v_phase_spec() is Open && owes_probe(
            a.ld,
            d.packets[i].kind,
        ) by {
            assert(b.v_packet_said(a, d.packets[i]));
            lemma_unfold_v_packet_said(b, a, d.packets[i]);
            reveal(pings_owed);
        }
    }
    if a.v_phase_spec() is Open && b.v_phase_spec() is Open {
        lemma_poll_paid(a, b, t, r);
    }
}

proof fn lemma_poll_parts(a: SpecConn, b: SpecConn, t: u64, r: Option<SpecOutDatagram>)
    requires
        conn_step_poll_transmit(a, b, t, r),
    ensures
        conn_sent_counted(a, b, r),
        crate::conn::conn_ld_sent(a, b, r is None),
{
}

proof fn lemma_poll_paid(a: SpecConn, b: SpecConn, t: u64, r: Option<SpecOutDatagram>)
    requires
        rec_at(a, t),
        a.v_phase_spec() is Open && b.v_phase_spec() is Open,
        conn_step_poll_transmit(a, b, t, r),
    ensures
        b.ld.grew(a.ld) && unfired(b.ld, a.ld.steps.len() as int),
        forall|k: PacketKind| #[trigger] owes_probe(b.ld, k) ==> owes_probe(a.ld, k),
        r matches Some(d) ==> probes_paid(b.ld, d.packets),
{
    hide(conn_step_poll_transmit);
    lemma_poll_parts(a, b, t, r);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    let n = b.ld.steps.len() as int;
    assert(ld_ok(b.ld) && a.ld.steps.len() <= n) by {
        reveal(ld_polled);
        reveal(LdRun::grew);
    }
    assert(b.ld.grew(a.ld) && unfired(b.ld, a.ld.steps.len() as int)) by {
        reveal(ld_polled);
        reveal(unfired);
    }
    lemma_polled_owes(a.ld, b.ld, a.v_peer_mad_spec(), r is None, n);
    assert(b.ld.steps.take(n) =~= b.ld.steps);
    assert forall|k: PacketKind| #[trigger] owes_probe(b.ld, k) implies owes_probe(a.ld, k) by {
        assert(owes_in(b.ld.at(n), k));
    }
    if let Some(d) = r {
        let (x, y) = (sents(a.ld.steps), sents(b.ld.steps));
        assert forall|i: int| 0 <= i < d.packets.len() && elic(#[trigger] d.packets[i]) && !on_path(d.packets[i]) implies !owes_probe(b.ld, d.packets[i].kind) by {
            reveal(sent_more);
            let m = lemma_flying_has(d.packets, i);
            let z = x.len() + m;
            assert(y[z].0 == d.packets[i].kind && !y[z].1.path_datagram) by {
                assert(flying(d.packets)[m] == d.packets[i]);
            }
            assert(!owes_in(b.ld.at(n), y[z].0));
        }
        assert forall|i: int| 0 <= i < d.packets.len() && elic(#[trigger] d.packets[i]) implies path_alone(d.packets[i]) by {
            reveal(sent_more);
            let m = lemma_flying_has(d.packets, i);
            assert(flying(d.packets)[m] == d.packets[i]);
        }
    }
}

} // verus!
