//! What `master::rests` refuses: a server that waits while a packet acknowledged or lost is still counted as in flight, or while bytes a
//! client sent are there and HTTP/3 has not had them. It asks no more than `life_ok` does (`lemma_life_rests`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::slept::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

pub proof fn lemma_life_rests(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        rests(h, cfg, l),
{
    reveal(rests);
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> rested_by(h, cfg, l, at, until)) by {
        if let Ev::Clock { slept: Some(until), .. } = h[at] {
            if let Some(a) = until_tick(l, at) {
                assert(asleep_ok(h.take(at), cfg, l, a, until));
                lemma_asleep_rested(h.take(at), cfg, l, a, until);
            }
        }
    }
}

proof fn lemma_asleep_rested(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        asleep_ok(h, cfg, l, a, until),
    ensures
        rested_ok(h, cfg, l, a, until),
{
    reveal(rested_ok);
}

/// A wait of an open connection with one of these duties to do: refused.
pub proof fn lemma_waited_owing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, d: Duty)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        lifted(h.take(at), cfg, l, l.acts.take(i), d),
        owes(h.take(at), cfg, l, l.acts.take(i), until, d),
    ensures
        !rests(h, cfg, l),
{
    reveal(rests);
    reveal(rested_ok);
    assert(exists|n: int| 0 <= n < l.acts.len() && l.acts[n] == (Act::Tick { at }));
    assert(until_tick(l, at) == Some(l.acts.take(i)));
    if rests(h, cfg, l) {
        assert(h[at] is Clock);
        assert(rested_by(h, cfg, l, at, until));
    }
}

/// A server that slept on what it owed until the connection timed out, and dropped it: refused, though the connection did no more.
pub proof fn lemma_idled_owing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, d: Duty)
    requires
        read_at(h, l, at, i, until),
        l.acts.last() matches Act::Gone { at: end } && !gone_else(h, l.acts.drop_last(), end),
        !failed_shut(h, cfg, l, l.acts.drop_last()),
        time_of(h, l.acts.drop_last()) < u64::MAX,
        forall|m: int| 0 <= m <= i ==> !#[trigger] waited_at(h, cfg, l, l.acts.drop_last(), m),
        lifted(h.take(at), cfg, l, l.acts.take(i), d),
        owes(h.take(at), cfg, l, l.acts.take(i), until, d),
    ensures
        !rests(h, cfg, l),
{
    reveal(timed_later);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, d);
}

#[verifier::spinoff_prover]
pub proof fn lemma_settle_owed(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, m: int)
    requires
        !ending(g, cfg, l, a) && !no_path(g, cfg, l, a),
        0 <= m < pkts(g, a).len(),
        uncounted(g, cfg, l, a, pkts(g, a)[m]),
    ensures
        owes(g, cfg, l, a, until, Duty::Settle(m)),
        lifted(g, cfg, l, a, Duty::Settle(m)),
{
    hide(spent);
}

/// So one is that has taken an acknowledgement and still counts the packet in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_uncounted_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, m: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        !ending(h.take(at), cfg, l, l.acts.take(i)) && !no_path(h.take(at), cfg, l, l.acts.take(i)),
        0 <= m < pkts(h.take(at), l.acts.take(i)).len(),
        uncounted(h.take(at), cfg, l, l.acts.take(i), pkts(h.take(at), l.acts.take(i))[m]),
    ensures
        !rests(h, cfg, l),
{
    hide(owes);
    hide(lifted);
    hide(open_from);
    lemma_settle_owed(h.take(at), cfg, l, l.acts.take(i), until, m);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Settle(m));
}

/// And one whose probe timeout expired, with no 1-RTT packet that elicits an acknowledgement sent since.
pub proof fn lemma_waited_unprobed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !spent(g, cfg, l, a)
            &&& may_answer(g, cfg, l, a) && !too_small(g, cfg, l, a, current_path(g, cfg, l, a))
            &&& owes_probe(a, PacketKind::OneRtt)
        }),
    ensures
        !rests(h, cfg, l),
{
    let (g, a, k) = (h.take(at), l.acts.take(i), PacketKind::OneRtt);
    crate::critic::debt::lemma_probe_debt(g, cfg, l, a, until, k);
    reveal(crate::critic::debt::owing);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Probe(k, ptos(a, k)));
}

/// What was sent with an ID to retire, each packet of it lost: owed.
proof fn lemma_unretired_due(g: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, seq: u64, n: int, m: int)
    requires
        unretired(g, a, seq, n, m),
        !retires_out(g, cfg, a),
    ensures
        owes_retire(g, cfg, a, seq),
{
    let (fi, fo) = (frames_in(g, a), frames_out(g, a));
    assert(owes_retire(g, cfg, a, seq)) by {
        assert(fi[n].f is NewConnectionId && fi[m].f is NewConnectionId);
    }
}

/// The client gave the ID `seq` in its frame `n` and told us in `m` to retire it, and each packet with a RETIRE_CONNECTION_ID for it is lost.
pub open spec fn unretired(g: Seq<Ev>, a: Seq<Act>, seq: u64, n: int, m: int) -> bool {
    &&& 0 <= n < frames_in(g, a).len() && (frames_in(g, a)[n].f matches SpecFrame::NewConnectionId { seq: q, .. } && q == seq)
    &&& 0 <= m < frames_in(g, a).len() && (frames_in(g, a)[m].f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && seq
        < retire_prior_to)
    &&& forall|e: int| 0 <= e < frames_out(g, a).len() && (#[trigger] frames_out(g, a)[e]).f == SpecFrame::RetireConnectionId(seq) ==> missing(
        g,
        a,
        frames_out(g, a)[e].k,
        frames_out(g, a)[e].pn,
    )
}

/// And one that the client told to retire its ID `seq`, and that sent no RETIRE_CONNECTION_ID for it or lost each packet that had one.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_unretired_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, seq: u64, n: int, m: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        may_do(h.take(at), cfg, l, l.acts.take(i)),
        unretired(h.take(at), l.acts.take(i), seq, n, m),
        !retires_out(h.take(at), cfg, l.acts.take(i)),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    lemma_unretired_due(g, cfg, a, seq, n, m);
    crate::critic::debt::lemma_free(g, cfg, l, a);
    crate::critic::debt::lemma_free_owes(g, cfg, l, a, until, Duty::Retire(seq));
    reveal(crate::critic::debt::owing);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Retire(seq));
}

/// The state in which each of the next three waits: open, its handshake complete, with room for a full datagram.
pub open spec fn may_do(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !spent(g, cfg, l, a) && may_go(g, cfg, l, a)
    &&& hs_complete(g, cfg, l, a)
}

#[verifier::spinoff_prover]
proof fn lemma_stop_owed(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: int)
    requires
        may_do(g, cfg, l, a),
        ({
            let fo = frames_out(g, a);
            &&& 0 <= n < fo.len() && (fo[n].f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id)
            &&& forall|e: int| 0 <= e < fo.len() && ((#[trigger] fo[e]).f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id)
                ==> missing(g, a, fo[e].k, fo[e].pn)
        }),
        !(exists|m: nat| #[trigger] final_size(frames_in(g, a), id, m)),
    ensures
        owes(g, cfg, l, a, until, Duty::Stop(id)),
        lifted(g, cfg, l, a, Duty::Stop(id)),
{
    assert(owes_stop(g, a, id));
}

#[verifier::spinoff_prover]
proof fn lemma_data_owed(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64)
    requires
        may_do(g, cfg, l, a),
        params_ok(cfg),
        owes_data(g, cfg, a, n),
    ensures
        owes(g, cfg, l, a, until, Duty::Data(n)),
        lifted(g, cfg, l, a, Duty::Data(n)),
{
}

#[verifier::spinoff_prover]
proof fn lemma_window_owed(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: u64)
    requires
        may_do(g, cfg, l, a),
        params_ok(cfg),
        ({
            let fi = frames_in(g, a);
            &&& id % 4 == 0 && n == max_stream_data(kept_out(g, a), id, cfg.params@.initial_max_stream_data_bidi_remote)
            &&& high(fi, id) == n && bytes_in(fi, id).len() == n && 0 < n < h3::frame::VARINT_MAX
            &&& !(exists|m: nat| #[trigger] final_size(fi, id, m)) && !stopped_by(kept_out(g, a), id)
        }),
    ensures
        owes(g, cfg, l, a, until, Duty::StreamData(id, n)),
        lifted(g, cfg, l, a, Duty::StreamData(id, n)),
{
    assert(owes_stream_data(g, cfg, a, id, n));
}

/// And one that asked the client to stop sending on `id`, by its frame `n`, lost each packet that said so, and does not know the stream's end.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_unstopped_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, id: u64, n: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        may_do(h.take(at), cfg, l, l.acts.take(i)),
        ({
            let fo = frames_out(h.take(at), l.acts.take(i));
            &&& 0 <= n < fo.len() && (fo[n].f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id)
            &&& forall|e: int| 0 <= e < fo.len() && ((#[trigger] fo[e]).f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id)
                ==> missing(h.take(at), l.acts.take(i), fo[e].k, fo[e].pn)
        }),
        !(exists|m: nat| #[trigger] final_size(frames_in(h.take(at), l.acts.take(i)), id, m)),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    lemma_stop_owed(g, cfg, l, a, until, id, n);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Stop(id));
}

/// And one whose client has used all the credit `n` that packets not lost gave it, for the connection, with no byte missing.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_creditless_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, n: u64)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        may_do(h.take(at), cfg, l, l.acts.take(i)),
        params_ok(cfg),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            let fi = frames_in(g, a);
            &&& n == max_data(kept_out(g, a), cfg.params@.initial_max_data) && high_all(fi) == n && n < h3::frame::VARINT_MAX
            &&& forall|k: u64| #[trigger] bytes_in(fi, k).len() == high(fi, k)
            &&& forall|k: u64, m: nat| #[trigger] final_size(fi, k, m) ==> high(fi, k) == m
        }),
    ensures
        !rests(h, cfg, l),
{
    assert(owes_data(h.take(at), cfg, l.acts.take(i), n));
    lemma_data_owed(h.take(at), cfg, l, l.acts.take(i), until, n);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Data(n));
}

/// Or for a stream it did not end and was not asked to stop: a request longer than the window.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_windowless_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, id: u64, n: u64)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        may_do(h.take(at), cfg, l, l.acts.take(i)),
        params_ok(cfg),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            let fi = frames_in(g, a);
            &&& id % 4 == 0 && n == max_stream_data(kept_out(g, a), id, cfg.params@.initial_max_stream_data_bidi_remote)
            &&& high(fi, id) == n && bytes_in(fi, id).len() == n && 0 < n < h3::frame::VARINT_MAX
            &&& !(exists|m: nat| #[trigger] final_size(fi, id, m)) && !stopped_by(kept_out(g, a), id)
        }),
    ensures
        !rests(h, cfg, l),
{
    lemma_window_owed(h.take(at), cfg, l, l.acts.take(i), until, id, n);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::StreamData(id, n));
}

#[verifier::spinoff_prover]
proof fn lemma_done_owed(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        may_do(g, cfg, l, a),
        owes_done(g, cfg, l, a),
    ensures
        owes(g, cfg, l, a, until, Duty::Done),
        lifted(g, cfg, l, a, Duty::Done),
{
}

/// And one whose handshake is complete, with room to send, and that sent no HANDSHAKE_DONE or lost each packet that had one.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_undone_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !spent(g, cfg, l, a) && may_go(g, cfg, l, a)
            &&& hs_complete(g, cfg, l, a)
            &&& forall|n: int| 0 <= n < frames_out(g, a).len() && (#[trigger] frames_out(g, a)[n]).f is HandshakeDone ==> missing(
                g,
                a,
                frames_out(g, a)[n].k,
                frames_out(g, a)[n].pn,
            )
        }),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    assert(may_do(g, cfg, l, a) && owes_done(g, cfg, l, a));
    lemma_done_owed(g, cfg, l, a, until);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Done);
}

/// So the master statement refuses the history, if the client stayed at one address.
pub proof fn lemma_restless_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, x: Addr)
    requires
        0 <= j < ls.len(),
        one_address(h, ls[j], x),
        !rests(h, cfg, ls[j]),
    ensures
        !recovery_proved(h, cfg, ls),
{
}

} // verus!
