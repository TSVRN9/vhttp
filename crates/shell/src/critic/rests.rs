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
        open_then(h, cfg, l, l.acts.take(i), at),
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

/// A server that slept on what it owed, nothing yet having ended the connection: refused, though the history ends there, or the client, tired
/// of waiting, closed it.
pub proof fn lemma_left_owing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, d: Duty)
    requires
        read_at(h, l, at, i, until),
        l.acts.len() == i + 1 || !works_on(l.acts, i),
        !end_known(h, cfg, l, l.acts.take(i), at),
        lifted(h.take(at), cfg, l, l.acts.take(i), d),
        owes(h.take(at), cfg, l, l.acts.take(i), until, d),
    ensures
        !rests(h, cfg, l),
{
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, d);
}

/// A server that slept with input unused, its control stream unwritten, or handshake data unsent after the handshake: refused of every life, one whose client moved too (`rests` says nothing of that one; row
/// mm-left-path). So it is when the connection went on, or nothing yet gave a reason why it should be over.
pub proof fn lemma_left_anywhere_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, j: int, at: int, i: int, until: Option<u64>, d: Duty)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i) || !end_known(h, cfg, l, l.acts.take(i), at),
        anywhere(h.take(at), cfg, l, l.acts.take(i), d),
        owes(h.take(at), cfg, l, l.acts.take(i), until, d),
        0 <= j < ls.len() && ls[j] == l,
    ensures
        !rests_anywhere(h, cfg, l),
        !recovery_proved(h, cfg, ls),
{
    reveal(rests_anywhere);
    reveal(anywhere_ok);
    assert(exists|n: int| 0 <= n < l.acts.len() && l.acts[n] == (Act::Tick { at }));
    assert(until_tick(l, at) == Some(l.acts.take(i)));
    if rests_anywhere(h, cfg, l) {
        assert(h[at] is Clock);
        assert(anywhere_by(h, cfg, l, at, until));
    }
    assert(!rests_anywhere(h, cfg, ls[j]));
}

/// A server that slept with anything of `lifted` owed, at a wait before which its client had not moved: refused of every life, wherever the
/// client went later (`rests` says nothing of that one; row mm-left-path).
pub proof fn lemma_left_later_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, j: int, at: int, i: int, until: Option<u64>, d: Duty, x: Addr)
    requires
        read_at(h, l, at, i, until),
        works_on(l.acts, i) || !end_known(h, cfg, l, l.acts.take(i), at),
        stayed_till(h, l, l.acts.take(i), at, x),
        lifted(h.take(at), cfg, l, l.acts.take(i), d),
        owes(h.take(at), cfg, l, l.acts.take(i), until, d),
        0 <= j < ls.len() && ls[j] == l,
    ensures
        !rests_anywhere(h, cfg, l),
        !recovery_proved(h, cfg, ls),
{
    reveal(rests_anywhere);
    reveal(rested_ok);
    assert(exists|n: int| 0 <= n < l.acts.len() && l.acts[n] == (Act::Tick { at }));
    assert(until_tick(l, at) == Some(l.acts.take(i)));
    if rests_anywhere(h, cfg, l) {
        assert(h[at] is Clock);
        assert(anywhere_by(h, cfg, l, at, until));
        assert(rested_till(h, cfg, l, l.acts.take(i), at, until));
    }
    assert(!rests_anywhere(h, cfg, ls[j]));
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

/// So one is that has taken an acknowledgement and still counts the packet in flight.
pub proof fn lemma_waited_uncounted_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, m: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        !ending(h.take(at), cfg, l, l.acts.take(i)) && !no_path(h.take(at), cfg, l, l.acts.take(i)) && !lapsed(h.take(at), cfg, l, l.acts.take(i)),
        0 <= m < pkts(h.take(at), l.acts.take(i)).len(),
        uncounted(h.take(at), cfg, l, l.acts.take(i), pkts(h.take(at), l.acts.take(i))[m]),
    ensures
        !rests(h, cfg, l),
{
    let (g, a) = (h.take(at), l.acts.take(i));
    assert(owes(g, cfg, l, a, until, Duty::Settle(m))) by {
        crate::critic::held::lemma_settle_due(g, cfg, l, a, until, m);
        crate::critic::held::lemma_settle_able(g, cfg, l, a, m);
    }
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Settle(m));
}

/// And one whose probe timeout expired, with no 1-RTT packet that elicits an acknowledgement sent since.
pub proof fn lemma_waited_unprobed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !lapsed(g, cfg, l, a) && !spent(g, cfg, l, a)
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
proof fn lemma_owes_unretired(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, seq: u64, n: int, m: int)
    requires
        crate::critic::debt::free(g, cfg, l, a),
        unretired(g, a, seq, n, m),
        !retires_out(g, cfg, a),
    ensures
        crate::critic::debt::owing(g, cfg, l, a, until, Duty::Retire(seq)),
{
    let (fi, fo) = (frames_in(g, a), frames_out(g, a));
    assert(owes_retire(g, cfg, a, seq)) by {
        assert(fi[n].f is NewConnectionId && fi[m].f is NewConnectionId);
    }
    crate::critic::debt::lemma_retire_owing(g, cfg, l, a, until, seq);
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

/// And one that the client told to retire its ID `seq`, few others being on their way, and that sent no RETIRE_CONNECTION_ID for it or lost each packet that had one.
pub proof fn lemma_waited_unretired_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, seq: u64, n: int, m: int)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !lapsed(g, cfg, l, a) && !spent(g, cfg, l, a) && may_go(g, cfg, l, a)
            &&& hs_complete(g, cfg, l, a)
            &&& unretired(g, a, seq, n, m)
            &&& !retires_out(g, cfg, a)
        }),
    ensures
        !rests(h, cfg, l),
{
    lemma_may_free(h.take(at), cfg, l, l.acts.take(i));
    lemma_owes_unretired(h.take(at), cfg, l, l.acts.take(i), until, seq, n, m);
    reveal(crate::critic::debt::owing);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Retire(seq));
}

/// And one that has a PATH_CHALLENGE unanswered, the window letting the answer go and a place in the table left.
#[verifier::spinoff_prover]
pub proof fn lemma_waited_unechoed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>, n: int, x: Seq<u8>)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !lapsed(g, cfg, l, a) && !spent(g, cfg, l, a)
            &&& debt(g, cfg, l, a, until, Duty::Echo(n, x))
            &&& may_reach(g, cfg, l, a, ev_peer(g[a[n]->Opened_at]))
            &&& tracked(g, cfg, l, a) < quic::api::recovery::MAX_RECORDS
        }),
    ensures
        !rests(h, cfg, l),
{
    lemma_echo_lifted(h.take(at), cfg, l, l.acts.take(i), n, x);
    lemma_echo_owed(h.take(at), cfg, l, l.acts.take(i), until, n, x);
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Echo(n, x));
}

/// A PATH_CHALLENGE to be answered is lifted,
proof fn lemma_echo_lifted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Seq<u8>)
    requires
        tracked(h, cfg, l, a) < quic::api::recovery::MAX_RECORDS,
    ensures
        lifted(h, cfg, l, a, Duty::Echo(n, x)),
{
}

/// and owed.
proof fn lemma_echo_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: int, x: Seq<u8>)
    requires
        !spent(h, cfg, l, a),
        debt(h, cfg, l, a, until, Duty::Echo(n, x)),
        may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at])),
    ensures
        owes(h, cfg, l, a, until, Duty::Echo(n, x)),
{
}

/// The state in which each of the next three waits: open, its handshake complete, with room for a full datagram.
pub open spec fn may_do(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !lapsed(g, cfg, l, a) && !spent(g, cfg, l, a) && may_go(g, cfg, l, a)
    &&& hs_complete(g, cfg, l, a)
}

proof fn lemma_may_free(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        may_do(g, cfg, l, a),
    ensures
        crate::critic::debt::free(g, cfg, l, a),
{
    crate::critic::debt::lemma_free(g, cfg, l, a);
}

proof fn lemma_frame_lifted(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty)
    requires
        d is Stop || params_ok(cfg) && (d is Data || d is StreamData),
    ensures
        lifted(g, cfg, l, a, d),
{
}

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
        crate::critic::debt::owing(g, cfg, l, a, until, Duty::Stop(id)),
{
    assert(owes_stop(g, a, id));
    lemma_may_free(g, cfg, l, a);
    crate::critic::debt::lemma_stop_owing(g, cfg, l, a, until, id);
}

proof fn lemma_data_owed(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64)
    requires
        may_do(g, cfg, l, a),
        params_ok(cfg),
        owes_data(g, cfg, a, n),
    ensures
        crate::critic::debt::owing(g, cfg, l, a, until, Duty::Data(n)),
{
    lemma_may_free(g, cfg, l, a);
    crate::critic::debt::lemma_credit_owing(g, cfg, l, a, until, n);
}

proof fn lemma_window_out(g: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, id: u64, n: u64)
    requires
        ({
            let fi = frames_in(g, a);
            &&& id % 4 == 0 && n == max_stream_data(kept_out(g, a), id, cfg.params@.initial_max_stream_data_bidi_remote)
            &&& high(fi, id) == n && bytes_in(fi, id).len() == n && 0 < n < h3::frame::VARINT_MAX
            &&& !(exists|m: nat| #[trigger] final_size(fi, id, m)) && !stopped_by(kept_out(g, a), id)
        }),
    ensures
        owes_stream_data(g, cfg, a, id, n),
{
}

/// And one that asked the client to stop sending on `id`, by its frame `n`, lost each packet that said so, and does not know the stream's end.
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
    reveal(crate::critic::debt::owing);
    lemma_frame_lifted(h.take(at), cfg, l, l.acts.take(i), Duty::Stop(id));
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Stop(id));
}

/// And one whose client has used all the credit `n` that packets not lost gave it, for the connection, with no byte missing.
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
    reveal(crate::critic::debt::owing);
    lemma_frame_lifted(h.take(at), cfg, l, l.acts.take(i), Duty::Data(n));
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::Data(n));
}

/// Or for a stream it did not end and was not asked to stop: a request longer than the window.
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
    lemma_window_out(h.take(at), cfg, l.acts.take(i), id, n);
    lemma_may_free(h.take(at), cfg, l, l.acts.take(i));
    crate::critic::debt::lemma_window_owing(h.take(at), cfg, l, l.acts.take(i), until, id, n);
    reveal(crate::critic::debt::owing);
    lemma_frame_lifted(h.take(at), cfg, l, l.acts.take(i), Duty::StreamData(id, n));
    lemma_waited_owing_rejects(h, cfg, l, at, i, until, Duty::StreamData(id, n));
}

proof fn lemma_undone_owed(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        may_do(g, cfg, l, a),
        owes_done(g, cfg, l, a),
    ensures
        crate::critic::debt::owing(g, cfg, l, a, until, Duty::Done),
{
    lemma_may_free(g, cfg, l, a);
    crate::critic::debt::lemma_done_owing(g, cfg, l, a, until);
}

/// And one whose handshake is complete, with room to send, and that sent no HANDSHAKE_DONE or lost each packet that had one.
pub proof fn lemma_waited_undone_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, i: int, until: Option<u64>)
    requires
        read_at(h, l, at, i, until),
        open_from(h, cfg, l, i),
        ({
            let (g, a) = (h.take(at), l.acts.take(i));
            &&& !ending(g, cfg, l, a) && !no_path(g, cfg, l, a) && !lapsed(g, cfg, l, a) && !spent(g, cfg, l, a) && may_go(g, cfg, l, a)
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
    lemma_undone_owed(h.take(at), cfg, l, l.acts.take(i), until);
    reveal(crate::critic::debt::owing);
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
