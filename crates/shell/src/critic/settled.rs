//! What `settled::settled` refuses (clauses E1 and E3 over the server's schedule): a view between two turns with a connection
//! that holds output it may send, and a wait past a deadline.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::fair::Run;
#[cfg(verus_keep_ghost)]
use crate::settled::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::owed::{answer_by, unanswered};
#[cfg(verus_keep_ghost)]
use quic::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;

verus! {

/// A retirement (RFC 9000 §19.15) with fewer than sixteen unacknowledged, or a new connection ID is left waiting where a 1-RTT packet fits.
pub proof fn lemma_retire_kept_rejects(r: Run, k: int, c: ConnId)
    requires
        0 <= k < r.views.len(),
        r.views[k].slots.contains_key(c),
        ({
            let q = r.views[k].slots[c].q.v_conn_spec();
            &&& q.v_phase_spec() is Open && q.live.complete && q.v_stream_fits()
            &&& !q.cids.peer_cids.retires_clear() || q.cids.local_cids.pending_spec().len() > 0
        }),
    ensures
        !settled(r),
{
    reveal(settled);
    reveal(owes_none);
    reveal(quic::cid::cids_clear);
    let q = r.views[k].slots[c].q.v_conn_spec();
    lemma_unfold_v_phase_spec(q);
    lemma_unfold_v_streams_out(q);
    lemma_unfold_v_owed_clear(q);
}

/// A probe that fits is owed (RFC 9002 §6.2.4) and the server goes on to its next turn.
pub proof fn lemma_probe_kept_rejects(r: Run, k: int, c: ConnId, s: PacketKind)
    requires
        0 <= k < r.views.len(),
        r.views[k].slots.contains_key(c),
        r.views[k].slots[c].q.v_conn_spec().v_phase_spec() is Open,
        r.views[k].slots[c].q.v_conn_spec().v_probe_fits(s),
        r.views[k].slots[c].q.v_conn_spec().v_probe_owed_spec(s),
    ensures
        !settled(r),
{
    reveal(settled);
    reveal(owes_none);
    let q = r.views[k].slots[c].q.v_conn_spec();
    lemma_unfold_v_phase_spec(q);
    lemma_unfold_v_probes_out(q);
}

/// The server waits past the time an acknowledgement is due (RFC 9000 §13.2.1): `d` µs from its clock `at`, which `t` is before.
pub proof fn lemma_sleeps_past_ack_rejects(r: Run, k: int, c: ConnId, s: PacketKind, t: u64, at: nat, d: int)
    requires
        0 <= k < r.ts.len(),
        !(r.ts[k].src is Aside),
        r.views[k].slots.contains_key(c),
        r.views[k].slots[c].q.v_conn_spec().v_phase_spec() is Open,
        r.views[k].slots[c].q.v_conn_spec().v_ack_term(s) == Some(t),
        r.ts[k].ask matches Some(a) && a.limit == Some((at, d)),
        d > 0,
        t < at + d,
    ensures
        !settled(r),
{
    reveal(settled);
    reveal(wakes);
    let a = r.ts[k].ask->0;
    if settled(r) {
        assert(wakes(r.views[k].slots[c].q, a));
        assert(in_time(a, r.views[k].slots[c].q.v_conn_spec().v_ack_term(s)));
    }
}

/// The server waits longer than `max_ack_delay` after an ack-eliciting packet that it has not answered, whatever its own timer says
/// (one that forgot the packet, or counts from a later one).
pub proof fn lemma_sleeps_past_answer_rejects(r: Run, k: int, c: ConnId, j: int, at: nat, d: int)
    requires
        0 <= k < r.ts.len(),
        !(r.ts[k].src is Aside),
        r.views[k].slots.contains_key(c),
        ({
            let q = r.views[k].slots[c].q.v_conn_spec();
            &&& q.v_phase_spec() is Open && 0 <= j < q.rx_log.len() && unanswered(q, q.rx_log[j])
            &&& answer_by(q, q.rx_log[j]) < at + d
        }),
        r.ts[k].ask matches Some(a) && a.limit == Some((at, d)),
        d > 0,
    ensures
        !settled(r),
{
    reveal(settled);
    reveal(wakes);
    let a = r.ts[k].ask->0;
    if settled(r) {
        assert(wakes(r.views[k].slots[c].q, a));
        assert(answers(r.views[k].slots[c].q.v_conn_spec(), a));
    }
}

/// A connection that must close and has not said so to the client, with room for the CONNECTION_CLOSE (RFC 9000 §10.2.3) and a packet
/// number for it: with none it sends nothing more (§12.3).
pub proof fn lemma_close_kept_rejects(r: Run, k: int, c: ConnId)
    requires
        0 <= k < r.views.len(),
        r.views[k].slots.contains_key(c),
        ({
            let q = r.views[k].slots[c].q.v_conn_spec();
            &&& q.v_phase_spec() is Closing && q.v_closes() == 0
            &&& q.v_budget_at(q.paths.paths.active_spec()) >= quic::conn::CLOSE_DATAGRAM_MAX
            &&& !q.v_pn_dry()
        }),
    ensures
        !settled(r),
{
    reveal(settled);
    reveal(owes_none);
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(r.views[k].slots[c].q.v_conn_spec());
    lemma_unfold_v_close_out(r.views[k].slots[c].q.v_conn_spec());
}

/// It waits for the client with no limit, while a loss detection timer runs (RFC 9002 §6.2).
pub proof fn lemma_sleeps_untimed_rejects(r: Run, k: int, c: ConnId, s: PacketKind)
    requires
        0 <= k < r.ts.len(),
        !(r.ts[k].src is Aside),
        r.views[k].slots.contains_key(c),
        r.views[k].slots[c].q.v_conn_spec().v_phase_spec() is Open,
        r.views[k].slots[c].q.v_conn_spec().v_rs_term(s) is Some,
        r.ts[k].ask matches Some(a) && a.limit is None,
    ensures
        !settled(r),
{
    reveal(settled);
    reveal(wakes);
    let a = r.ts[k].ask->0;
    if settled(r) {
        assert(wakes(r.views[k].slots[c].q, a));
        assert(in_time(a, r.views[k].slots[c].q.v_conn_spec().v_rs_term(s)));
    }
}

} // verus!
