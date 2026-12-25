//! RFC 9000 §13.3 of an open connection (`held`): the HANDSHAKE_DONE it counts as sent is in a packet in flight, or the client
//! acknowledged one that carried it. Kept by every call (`ld_held.rs` has the steps).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::ld_heard::{did_one, pumped};
#[cfg(verus_keep_ghost)]
use super::ld_held::*;
use super::ld_run::*;
use crate::conn::HsDone;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_ld_closed, conn_ld_completed, conn_ld_ok, conn_ld_pumped, conn_ld_timed, conn_rec_same, done_report, ld_drops, ld_emptied};
use crate::datagram::{PathId, SpecPlain};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::conn_took_logged;

verus! {

/// HANDSHAKE_DONE is owed, sent or acknowledged.
pub open spec fn begun(d: HsDone) -> bool {
    d is Pending || d is Sent || d is Acked
}

/// `told_held`, of a connection that is open; and once its handshake is complete it began to send the frame (RFC 9001 §4.1.2).
pub open spec fn held(v: SpecConn) -> bool {
    v.v_phase_spec() is Open ==> told_held(v.ld, v.hs.hs_done) && (v.live.complete ==> begun(v.hs.hs_done))
}

/// No step yet.
pub proof fn lemma_held_new(v: SpecConn)
    requires
        v.ld.steps.len() == 0,
        v.hs.hs_done is No,
        !v.live.complete,
        conn_ld_ok(v),
    ensures
        held(v),
{
    reveal(conn_ld_ok);
    lemma_told_none(v.ld, v.hs.hs_done);
}

/// The witness's: its one packet is an Initial.
pub proof fn lemma_sat_held(v: SpecConn)
    requires
        super::ld_told::sat_run(v.ld),
        conn_ld_ok(v),
        !(v.hs.hs_done is Sent) && !(v.hs.hs_done is Acked),
        v.live.complete ==> v.hs.hs_done is Pending,
    ensures
        held(v),
{
    reveal(conn_ld_ok);
    lemma_told_low(v.ld, v.hs.hs_done);
}

/// From `o` to `n` no report and no packet sent.
pub open spec fn still(o: LdRun, n: LdRun) -> bool {
    n.grew(o) && forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Pump) && !(n.steps[i].act is Sent)
}

proof fn lemma_still_one(o: LdRun, n: LdRun, act: LdAct)
    requires
        did_one(o, n, act),
        !(act is Pump),
        !(act is Sent),
    ensures
        still(o, n),
{
    reveal(LdRun::grew);
    assert(n.steps.subrange(0, o.steps.len() as int) =~= o.steps);
}

proof fn lemma_still_cat(a: LdRun, b: LdRun, c: LdRun)
    requires
        still(a, b),
        still(b, c),
    ensures
        still(a, c),
{
    lemma_grew_trans(a, b, c);
    assert forall|i: int| a.steps.len() <= i < c.steps.len() implies !((#[trigger] c.steps[i]).act is Pump) && !(c.steps[i].act is Sent) by {
        if i < b.steps.len() {
            reveal(LdRun::grew);
            assert(c.steps.subrange(0, b.steps.len() as int)[i] == b.steps[i]);
        }
    }
}

proof fn lemma_still_drops(o: LdRun, n: LdRun, k: PacketKind, live: bool)
    requires
        ld_drops(o, n, k, live),
    ensures
        still(o, n),
{
    if live {
        lemma_still_one(o, n, LdAct::Discard { k });
    } else {
        lemma_grew_refl(o);
    }
}

proof fn lemma_still_emptied(o: LdRun, n: LdRun, li: bool, lh: bool)
    requires
        ld_emptied(o, n, li, lh),
    ensures
        still(o, n),
{
    let m = choose|m: LdRun| #[trigger] ld_drops(o, m, PacketKind::Initial, li) && ld_drops(m, n, PacketKind::Handshake, lh);
    lemma_still_drops(o, m, PacketKind::Initial, li);
    lemma_still_drops(m, n, PacketKind::Handshake, lh);
    lemma_still_cat(o, m, n);
}

/// Every call but `backlog_step` and `poll_transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_held_kept(o: SpecConn, n: SpecConn)
    requires
        held(o),
        conn_ld_ok(o),
        conn_ld_ok(n),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.hs.hs_done is Sent ==> o.hs.hs_done is Sent,
        n.hs.hs_done is Acked ==> o.hs.hs_done is Acked,
        n.hs.hs_done is Pending || n.hs.hs_done == o.hs.hs_done && n.live.complete == o.live.complete,
        ({
            ||| n.ld == o.ld
            ||| conn_rec_same(o, n)
            ||| conn_ld_completed(o, n)
            ||| conn_ld_closed(o, n)
            ||| conn_ld_timed(o, n)
        }),
    ensures
        held(n),
{
    reveal(conn_ld_ok);
    if n.ld == o.ld {
        lemma_grew_refl(o.ld);
    } else if conn_ld_completed(o, n) || conn_ld_closed(o, n) {
        lemma_still_emptied(o.ld, n.ld, o.live.live_i, o.live.live_h);
    } else {
        reveal(ld_by);
    }
    if n.v_phase_spec() is Open {
        lemma_told_on(o.ld, n.ld, o.hs.hs_done, n.hs.hs_done);
    }
}

/// `backlog_step`: the record it reports.
#[verifier::spinoff_prover]
pub proof fn lemma_held_pumped(o: SpecConn, n: SpecConn)
    requires
        held(o),
        conn_ld_ok(o),
        conn_ld_pumped(o, n),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.live.complete == o.live.complete,
        o.rs matches Some(v) ==> n.hs.hs_done == done_report(o.hs.hs_done, crate::api::recovery::pump_report(v)),
    ensures
        held(n),
{
    reveal(conn_ld_ok);
    reveal(conn_ld_pumped);
    if n.v_phase_spec() is Open && n.ld != o.ld {
        let act = LdAct::Pump { mad: o.v_peer_mad_spec(), now: o.ld.now_state().clock };
        assert(did_one(o.ld, n.ld, act));
        lemma_told_pump(o.ld, n.ld, act, o.hs.hs_done);
    }
}

/// `on_datagram`: ACK frames only move packets from those in flight to those whose report waits.
#[verifier::spinoff_prover]
pub proof fn lemma_held_dgram(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        held(o),
        conn_ld_ok(o),
        conn_ld_ok(n),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.hs == o.hs,
        n.live.complete == o.live.complete,
        conn_took_logged(o, n, path, len, now, ps, err, took),
    ensures
        held(n),
{
    reveal(conn_ld_ok);
    reveal(conn_took_logged);
    reveal(super::ld_from::ld_from);
    if n.v_phase_spec() is Open {
        lemma_told_on(o.ld, n.ld, o.hs.hs_done, n.hs.hs_done);
    }
}

/// What the invariant refuses: an open connection that counts HANDSHAKE_DONE as sent, though no packet in flight and none detected
/// carries it.
pub proof fn lemma_unheld_rejects(v: SpecConn)
    requires
        v.v_phase_spec() is Open,
        v.hs.hs_done is Sent,
        v.ld.now_state().v.space_gen[2] == 0,
        !carry(v.ld.now_state(), crate::sent::RecFrame::HandshakeDone),
    ensures
        !held(v),
{
    reveal(told_held);
}

} // verus!
