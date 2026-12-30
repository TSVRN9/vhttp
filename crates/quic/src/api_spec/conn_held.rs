//! RFC 9000 §13.3 of an open connection (`held`): the HANDSHAKE_DONE it counts as sent is in a packet in flight, or the client
//! acknowledged one that carried it. Kept by every call (`ld_held.rs` has the steps).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::ld_heard::{did_one, pumped};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::conn_marks::*;
use super::ld_held::*;
#[cfg(verus_keep_ghost)]
use super::ld_set::*;
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::ld_caught::*;
use super::ld_run::*;
use crate::conn::HsDone;
#[cfg(verus_keep_ghost)]
use crate::conn::{conn_cids_ok, conn_ids_kept, conn_ids_left, conn_ld_closed, conn_ld_completed, conn_ld_ok, conn_ld_pumped, conn_ld_timed, conn_rec_same, done_report, ld_drops, ld_emptied};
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
    v.v_phase_spec() is Open ==> {
        &&& told_held(v.ld, v.hs.hs_done) && (v.live.complete ==> begun(v.hs.hs_done)) && done_late(v.ld, v.hs.hs_done, v.live.complete)
        &&& set_held(v.ld, conn_out(v), conn_got(v))
        // RFC 9000 §5.1.2: what waits for its acknowledgment is on its way.
        &&& waits_held(v.ld, v.cids.peer_cids.retire_unacked_spec())
        &&& caught(v.ld, v.streams.streams)
        // §4.6: a stream that is over has left, so its credit went back.
        &&& v.streams.streams matches Some(s) ==> crate::streams::tidy(s)
    }
}

/// None counts, of a connection at its start.
pub open spec fn none_marked(v: SpecConn) -> bool {
    unmarked(v.cids.peer_cids) && crate::conn::streams_told(None, v.streams.streams)
        && forall|s: u64| !#[trigger] crate::api_spec::conn_marks::id_out(v.cids.local_cids, s)
}

#[verifier::opaque]
pub open spec fn unmarked(p: crate::cid::PeerCids) -> bool {
    p.largest_rpt_spec() == 0 && p.retire_unacked_spec().len() == 0 && forall|s: u64| !#[trigger] p.acked().contains(s)
}

pub proof fn lemma_tidy_still(o: SpecConn, n: SpecConn)
    requires
        o.streams.streams matches Some(s) ==> crate::streams::tidy(s),
        crate::conn::streams_tidy(o.streams.streams, n.streams.streams),
        o.streams.streams is Some ==> n.streams.streams is Some,
    ensures
        n.streams.streams matches Some(s) ==> crate::streams::tidy(s),
{
    if let (Some(s0), Some(s1)) = (o.streams.streams, n.streams.streams) {
        crate::streams::lemma_tidy_on(s0, s1);
    }
}

/// A mark on the client's ID that a datagram went under is none of these.
pub proof fn lemma_held_went(o: SpecConn, n: SpecConn)
    requires
        held(o),
        n.v_phase_spec() == o.v_phase_spec(),
        n.ld == o.ld && n.hs.hs_done == o.hs.hs_done && n.live.complete == o.live.complete && n.streams.streams == o.streams.streams,
        n.cids.peer_cids.largest_rpt_spec() == o.cids.peer_cids.largest_rpt_spec(),
        n.cids.peer_cids.retire_pending_spec() == o.cids.peer_cids.retire_pending_spec(),
        n.cids.peer_cids.acked() == o.cids.peer_cids.acked(),
        n.cids.peer_cids.retire_unacked_spec() == o.cids.peer_cids.retire_unacked_spec(),
        n.cids.local_cids == o.cids.local_cids,
    ensures
        held(n),
{
    assert(conn_out(n) =~= conn_out(o));
    assert(conn_got(n) =~= conn_got(o));
}

/// No step yet.
pub proof fn lemma_held_new(v: SpecConn)
    requires
        v.ld.steps.len() == 0,
        none_marked(v),
        v.hs.hs_done is No,
        !v.live.complete,
        conn_ld_ok(v),
    ensures
        held(v),
{
    reveal(conn_ld_ok);
    lemma_told_none(v.ld, v.hs.hs_done);
    reveal(unmarked);
    lemma_set_none(v.ld, conn_out(v), conn_got(v));
    lemma_waits_none(v.ld, v.cids.peer_cids.retire_unacked_spec());
    lemma_caught_none(v.ld, v.streams.streams);
}

/// The witness's: its one packet is an Initial.
pub proof fn lemma_sat_held(v: SpecConn)
    requires
        super::ld_told::sat_run(v.ld),
        conn_ld_ok(v),
        v.v_phase_spec() is Open ==> none_marked(v),
        !(v.hs.hs_done is Sent) && !(v.hs.hs_done is Acked),
        v.live.complete ==> v.hs.hs_done is Pending,
    ensures
        held(v),
{
    reveal(conn_ld_ok);
    super::ld_once::lemma_lone_sat(v.ld, v.hs.hs_done);
    lemma_told_low(v.ld, v.hs.hs_done);
    if v.v_phase_spec() is Open {
        reveal(unmarked);
        lemma_set_none(v.ld, conn_out(v), conn_got(v));
        lemma_waits_none(v.ld, v.cids.peer_cids.retire_unacked_spec());
        lemma_caught_none(v.ld, v.streams.streams);
    }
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
pub proof fn lemma_held_kept(o: SpecConn, n: SpecConn)
    requires
        held(o),
        conn_ld_ok(o),
        conn_ld_ok(n),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.hs.hs_done is Sent ==> o.hs.hs_done is Sent,
        n.hs.hs_done is Acked ==> o.hs.hs_done is Acked,
        n.v_phase_spec() is Open ==> conn_ids_kept(o, n) || n.cids == o.cids,
        n.hs.hs_done == o.hs.hs_done && n.live.complete == o.live.complete || n.hs.hs_done is Pending && n.live.complete && !o.live.complete,
        n.v_phase_spec() is Open ==> crate::conn::streams_told(o.streams.streams, n.streams.streams),
        n.v_phase_spec() is Open && o.streams.streams is Some ==> n.streams.streams is Some,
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
        lemma_gen_prefix(o.ld, n.ld);
        lemma_told_on(o.ld, n.ld, o.hs.hs_done, n.hs.hs_done);
        lemma_tidy_still(o, n);
        if n.cids != o.cids {
            lemma_peer_marks(o.cids.peer_cids, n.cids.peer_cids);
        }
        lemma_set_on(o.ld, n.ld, conn_out(o), conn_got(o), conn_out(n), conn_got(n));
        lemma_waits_on(o.ld, n.ld, o.cids.peer_cids.retire_unacked_spec(), n.cids.peer_cids.retire_unacked_spec());
        lemma_caught_on(o.ld, n.ld, o.streams.streams, n.streams.streams);
    }
}

/// The report `backlog_step` makes takes the RETIRE_CONNECTION_IDs of its record out of those that wait.
proof fn lemma_waits_acked(o: LdRun, n: LdRun, act: LdAct, a: crate::api_spec::conn_view::SpecCids, b: crate::api_spec::conn_view::SpecCids)
    requires
        ld_ok(o),
        waits_held(o, a.peer_cids.retire_unacked_spec()),
        did_one(o, n, act),
        act is Pump,
        crate::conn::ids_report(a.peer_cids, a.local_cids, crate::api::recovery::pump_report(o.now_state().v), b.peer_cids, b.local_cids),
    ensures
        waits_held(n, b.peer_cids.retire_unacked_spec()),
{
    reveal(crate::conn::ids_report);
    let p = crate::api::recovery::pump_report(o.now_state().v);
    let (w, w2) = (a.peer_cids.retire_unacked_spec(), b.peer_cids.retire_unacked_spec());
    assert forall|s: u64| #[trigger] w2.contains(s) implies w.contains(s) && !(p matches Some((_, r)) && bears(r.frames,
        Claim::Is(crate::sent::RecFrame::RetireConnectionId(s)))) by {
        if let Some((_, rec)) = p {
            if rec.frames.contains(crate::sent::RecFrame::RetireConnectionId(s)) {
                let i = choose|i: int| 0 <= i < rec.frames.len() && rec.frames[i] == crate::sent::RecFrame::RetireConnectionId(s);
                assert(rec.frames[i] == crate::sent::RecFrame::RetireConnectionId(s));
            }
        }
    }
    lemma_waits_pump(o, n, act, w, w2);
}

/// `backlog_step`: the record it reports.
pub proof fn lemma_held_pumped(o: SpecConn, n: SpecConn)
    requires
        held(o),
        conn_ld_ok(o),
        conn_ld_pumped(o, n),
        conn_cids_ok(o),
        conn_ids_left(o, n),
        o.rs matches Some(v) ==> crate::conn::ids_report(o.cids.peer_cids, o.cids.local_cids, crate::api::recovery::pump_report(v), n.cids.peer_cids, n.cids.local_cids),
        crate::conn::conn_told_report(o, n),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.live.complete == o.live.complete,
        o.rs matches Some(v) ==> n.hs.hs_done == done_report(o.hs.hs_done, crate::api::recovery::pump_report(v)),
        n.v_phase_spec() is Open && o.streams.streams is Some ==> n.streams.streams is Some,
    ensures
        held(n),
{
    reveal(conn_ld_ok);
    reveal(conn_ld_pumped);
    if n.v_phase_spec() is Open {
        let p = crate::api::recovery::pump_report(o.ld.now_state().v);
        assert(o.cids.peer_cids.wf());
        assert(crate::conn::streams_tidy(o.streams.streams, n.streams.streams)) by {
            reveal(crate::conn::told_to);
        }
        lemma_tidy_still(o, n);
        lemma_marks_reported(p, o.streams.streams, o.cids.local_cids, o.cids.peer_cids, n.streams.streams, n.cids.local_cids, n.cids.peer_cids);
        assert(o.streams.streams is None ==> n.streams.streams is None) by {
            reveal(crate::conn::told_to);
        }
        assert(p is None ==> forall|q: Claim| #[trigger] st_all(n.streams.streams, q) ==> st_all(o.streams.streams, q)) by {
            reveal(crate::conn::told_to);
        }
        if n.ld != o.ld {
            let act = LdAct::Pump { mad: o.v_peer_mad_spec(), now: o.ld.now_state().clock };
            assert(did_one(o.ld, n.ld, act));
            lemma_told_pump(o.ld, n.ld, act, o.hs.hs_done);
            assert(low(o.ld.now_state())) by {
                reveal(told_held);
                reveal(told_kept);
            }
            assert(n.ld.grew(o.ld)) by {
                reveal(LdRun::grew);
                assert(n.ld.steps.subrange(0, o.ld.steps.len() as int) =~= o.ld.steps);
            }
            lemma_gen_prefix(o.ld, n.ld);
            if n.ld.now_state().v.space_gen[2] == 0 {
                lemma_late_pump(o.ld, o.hs.hs_done, o.live.complete);
            }
            lemma_set_pump(o.ld, n.ld, act, conn_out(o), conn_got(o), conn_out(n), conn_got(n));
            lemma_waits_acked(o.ld, n.ld, act, o.cids, n.cids);
            lemma_caught_pump(o.ld, n.ld, act, o.streams.streams, n.streams.streams);
        } else {
            assert(p is None);
            lemma_grew_refl(o.ld);
            lemma_set_idle(o.ld, conn_out(o), conn_got(o), conn_out(n), conn_got(n));
            reveal(crate::conn::ids_report);
            lemma_waits_on(o.ld, n.ld, o.cids.peer_cids.retire_unacked_spec(), n.cids.peer_cids.retire_unacked_spec());
            assert(got_on(o.streams.streams, n.streams.streams)) by {
                reveal(crate::conn::told_to);
            }
            lemma_caught_on(o.ld, n.ld, o.streams.streams, n.streams.streams);
        }
    }
}

/// `on_datagram`: ACK frames only move packets from those in flight to those whose report waits.
pub proof fn lemma_held_dgram(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        held(o),
        conn_ld_ok(o),
        conn_ld_ok(n),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.hs == o.hs,
        n.live.complete == o.live.complete,
        conn_took_logged(o, n, path, len, now, ps, err, took),
        crate::conn::conn_frames_judged(o, n, path, len, ps, err),
        crate::conn::conn_peer_step(o, n),
        crate::conn::conn_limits_kept(o, n),
        n.v_phase_spec() is Open && o.streams.streams is Some ==> n.streams.streams is Some,
    ensures
        held(n),
{
    reveal(conn_ld_ok);
    reveal(conn_took_logged);
    reveal(super::ld_from::ld_from);
    if n.v_phase_spec() is Open {
        lemma_gen_prefix(o.ld, n.ld);
        lemma_told_on(o.ld, n.ld, o.hs.hs_done, n.hs.hs_done);
        crate::conn::lemma_streams_tidy(o, n);
        lemma_tidy_still(o, n);
        if ps.len() > 0 {
            super::marks_run::lemma_dgram_marks(o, n, path, len, now, ps, err, took);
        } else {
            reveal(crate::conn::conn_frames_judged);
        }
        lemma_set_on(o.ld, n.ld, conn_out(o), conn_got(o), conn_out(n), conn_got(n));
        lemma_waits_on(o.ld, n.ld, o.cids.peer_cids.retire_unacked_spec(), n.cids.peer_cids.retire_unacked_spec());
        lemma_caught_on(o.ld, n.ld, o.streams.streams, n.streams.streams);
    }
}

/// What the invariant refuses: an open connection that counts HANDSHAKE_DONE as sent, though no packet in flight and none detected
/// carries it.
pub proof fn lemma_unheld_rejects(v: SpecConn)
    requires
        v.v_phase_spec() is Open,
        v.hs.hs_done is Sent,
        v.ld.now_state().v.space_gen[2] == 0,
        !carry(v.ld.now_state(), Claim::Is(crate::sent::RecFrame::HandshakeDone)),
    ensures
        !held(v),
{
    reveal(told_held);
    reveal(told_kept);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# New connection IDs are sent in NEW_CONNECTION_ID frames and
//# retransmitted if the packet containing them is lost.
/// What the invariant refuses, whichever call took the report of the loss (`poll_transmit`'s rounds that free records too): an
/// open connection that counts `q` as sent (a NEW_CONNECTION_ID out of the queue, a RETIRE_CONNECTION_ID awaiting its
/// acknowledgment, a stream's frame) though no packet in flight and none detected carries it and none acknowledged did.
pub proof fn lemma_unsent_rejects(v: SpecConn, q: Claim)
    requires
        v.v_phase_spec() is Open,
        v.ld.now_state().v.space_gen[2] == 0,
        conn_out(v)(q),
        !carry(v.ld.now_state(), q),
        !acked_once(v.ld, v.ld.steps.len() as int, q),
    ensures
        !held(v),
{
    reveal(set_held);
}

} // verus!
