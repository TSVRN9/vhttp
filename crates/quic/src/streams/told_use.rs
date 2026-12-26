//! RFC 9000 §13.3 and §4.2, of streams with nothing they owe to send (`Streams::tx_clear`): the client was told of each STOP_SENDING
//! and of each limit we raised, by a frame that counts as sent or was acknowledged (`told.rs`); and no limit that is due to be raised
//! waits.
use super::*;
use crate::api_spec::ld_held::Claim;
use crate::sent::RecFrame;

verus! {

proof fn lemma_part_of(s: Streams, id: u64) -> (k: int)
    requires
        s.wf(),
        s.rx_trace(id).len() > 0,
        s.rx_spec(id).final_size is None,
    ensures
        0 <= k < s.entries@.len() && s.entries@[k].id == id,
        s.entries@[k].recv matches Some(r) && r.wf() && r.rfc() == s.rx_spec(id) && r.rfc().state is Recv && rx_told(id, r, s.marks@)
            && r.window_spec() == s.rx_window(id),
        s.tx_clear() ==> !ent_ctl(s.entries@[k]),
{
    if s.is_removed(id) {
        s.lemma_removed_final(id);
    }
    reveal(wf_entries);
    reveal(wf_limits);
    s.ids.lemma_wf();
    assert(s.rtr@.contains_key(id));
    assert(has_id(s.entries@, id));
    let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
    lemma_told_ent(s, k);
    assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
    let r = s.entries@[k].recv->0;
    assert(s.rtr@[id] == r.trace());
    r.lemma_wf();
    if s.tx_clear() {
        super::poll::lemma_clear_of(s);
    }
    k
}

/// We asked the client to stop sending on `id`, and do not know where the stream ends: it was told.
pub proof fn lemma_stop_told(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.rx_spec(id).stop is Some,
        s.rx_spec(id).final_size is None,
    ensures
        s.marks_spec().has(is(RecFrame::StopSending { id, code: s.rx_spec(id).stop->0 })),
{
    assert(s.rx_trace(id).len() > 0) by {
        if s.rx_trace(id).len() == 0 {
            assert(s.rx_spec(id) == recv_init(s.rx_window(id)));
        }
    }
    let k = lemma_part_of(s, id);
    s.entries@[k].recv->0.lemma_wf();
}

/// The client was told the limit of stream `id`, and half its window or more is left of it, or there is no larger one.
pub proof fn lemma_window_told(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.rx_trace(id).len() > 0,
        s.rx_spec(id).stop is None,
        s.rx_spec(id).final_size is None,
    ensures
        ({
            let (r, w) = (s.rx_spec(id), s.rx_window(id));
            &&& r.limit > w ==> s.marks_spec().has(is(RecFrame::MaxStreamData { id, max: r.limit as u64 }))
            &&& 2 * (r.limit - polled(r)) >= w || r.limit >= VARINT_MAX
            &&& r.limit <= u64::MAX
        }),
{
    let k = lemma_part_of(s, id);
    s.entries@[k].recv->0.lemma_wf();
    s.entries@[k].recv->0.lemma_undue();
}

/// The same of the connection's limit;
pub proof fn lemma_data_told(s: Streams)
    requires
        s.wf(),
        s.tx_clear(),
    ensures
        ({
            let c = s.conn_recv_spec();
            &&& c.limit_spec() > c.window_spec() ==> s.marks_spec().has(is(RecFrame::MaxData(c.limit_spec())))
            &&& 2 * (c.limit_spec() - c.consumed_spec()) >= c.window_spec() || c.limit_spec() == VARINT_MAX
            &&& c.window_spec() == s.init_max_data()
        }),
{
    lemma_told_conn(s);
    super::poll::lemma_clear_of(s);
    reveal(wf_limits);
    s.conn_recv.lemma_undue();
}

/// and of the streams it may open.
pub proof fn lemma_streams_told(s: Streams, bidi: bool)
    requires
        s.wf(),
        s.tx_clear(),
    ensures
        ({
            let c = s.ids_spec().peer_credit_spec(bidi);
            &&& c.limit_spec() > c.window_spec() ==> s.marks_spec().has(is(RecFrame::MaxStreams { bidi, max: c.limit_spec() }))
            &&& 2 * (c.limit_spec() - c.consumed_spec()) >= c.window_spec() || c.limit_spec() == c.cap_spec()
        }),
{
    lemma_told_conn(s);
    super::poll::lemma_clear_of(s);
    reveal(wf_limits);
    s.ids.lemma_wf();
    assert(s.ids.peer_side_ok(bidi));
    assert(s.ids.pending_max_streams_spec(bidi) is None);
    s.ids.peer_credit_spec(bidi).lemma_undue();
}

proof fn lemma_sum_eq(es: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < es.len() ==> val(#[trigger] es[k], 1) == val(es[k], 0),
    ensures
        sum(es, 1) == sum(es, 0),
    decreases es.len(),
{
    if es.len() > 0 {
        let q = es.drop_last();
        assert forall|k: int| 0 <= k < q.len() implies val(#[trigger] q[k], 1) == val(q[k], 0) by {
            assert(q[k] == es[k]);
        }
        lemma_sum_eq(q);
    }
}

/// Every stream gave back all the credit it took: so did the connection.
pub proof fn lemma_all_back(s: Streams)
    requires
        s.wf(),
        forall|x: u64| #[trigger] credited(s.rx_spec(x)) == counted(s.rx_spec(x)),
    ensures
        s.conn_recv_spec().consumed_spec() == s.conn_credit(),
{
    s.lemma_conn_credit();
    reveal(wf_flow);
    reveal(wf_entries);
    let es = s.entries@;
    assert forall|k: int| 0 <= k < es.len() implies val(#[trigger] es[k], 1) == val(es[k], 0) by {
        assert(entry_ok(es[k], s.rx_bidi, s.rx_uni));
        if let Some(r) = es[k].recv {
            assert(s.rtr@[es[k].id] == r.trace());
            assert(r.rfc() == s.rx_spec(es[k].id));
        }
    }
    lemma_sum_eq(es);
}

/// The client was told of our RESET_STREAM for stream `id`.
pub open spec fn reset_said(id: u64, m: Marks) -> bool {
    exists|code: u64, final_size: u64| m.has(#[trigger] is(RecFrame::ResetStream { id, code, final_size }))
}

/// The sending part of a stream that has sent, or it is removed.
proof fn lemma_sender_of(s: Streams, id: u64) -> (k: int)
    requires
        s.wf(),
        s.tx_clear(),
        s.ends_spec().contains_key(id),
        id % 4 == 0 && !s.is_removed(id) || id % 4 == 3 && has_id(s.entries@, id),
    ensures
        0 <= k < s.entries@.len() && s.entries@[k].id == id,
        s.entries@[k].send matches Some(p) && p.wf() && tx_told(id, p, s.marks@) && s.tx_part(id) == Some(p) && !p.data_owed_spec()
            && p.pending_reset_spec() is None && s.ends_spec()[id] == p.sent_end_spec() && (s.send_reset(id) == p.reset_spec() is Some),
{
    reveal(wf_entries);
    reveal(wf_limits);
    reveal(wf_grants);
    s.ids.lemma_wf();
    super::poll::lemma_clear_of(s);
    assert(created(s.ids, id));
    assert(has_id(s.entries@, id)) by {
        if s.ids.peer_created_spec(id) {
            assert(s.rtr@.contains_key(id));
        }
    }
    let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
    lemma_told_ent(s, k);
    assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
    lemma_part_at(s, k);
    assert(!ent_ctl(s.entries@[k]) && !ent_own(s.entries@[k]));
    k
}

/// RFC 9000 §13.3: each byte sent on a stream is in flight or was acknowledged, or the client was told of our RESET_STREAM.
pub proof fn lemma_sent_told(s: Streams, id: u64, o: nat)
    requires
        s.wf(),
        s.tx_clear(),
        s.ends_spec().contains_key(id),
        o < s.ends_spec()[id],
    ensures
        reset_said(id, s.marks_spec()) || s.marks_spec().got.contains(byte(id, o)) || !s.send_reset(id) && exists|p: (u64, u64)| #[trigger]
            s.tx_flight(id).contains(p) && p.0 <= o < p.1,
{
    lemma_ends_ids(s);
    if over(s, id) {
        lemma_gone_told(s, id);
    } else {
        let k = lemma_sender_of(s, id);
        let p = s.entries@[k].send->0;
        if is_reset(p.state()) {
            lemma_part_reset(id, p, s.marks@);
        } else {
            p.lemma_wf();
            p.lemma_byte_at(o);
            if p.ackd(o) {
                assert(s.marks@.got.contains(byte(id, o)));
            } else {
                let q = choose|q: (u64, u64)| #[trigger] p.flight_spec().contains(q) && q.0 <= o < q.1;
                assert(s.tx_flight(id).contains(q));
            }
        }
    }
}

/// So is the end of one whose bytes were all sent and ended.
pub proof fn lemma_end_told(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.ends_spec().contains_key(id),
        s.tx_part(id) is Some ==> s.send_reset(id) || s.fin_sent(id) && s.ends_spec()[id] >= s.wrote(id).len(),
    ensures
        reset_said(id, s.marks_spec()) || s.marks_spec().has(Claim::End { id }),
{
    lemma_ends_ids(s);
    if over(s, id) {
        lemma_gone_told(s, id);
    } else {
        let k = lemma_sender_of(s, id);
        let p = s.entries@[k].send->0;
        if is_reset(p.state()) {
            lemma_part_reset(id, p, s.marks@);
        } else {
            p.lemma_wf();
            reveal(wf_fins);
            assert(wrote_ok(s.entries@[k], s.fins@));
            p.lemma_end_at();
        }
    }
}

/// Every byte sent on stream `id` and its end were acknowledged.
pub open spec fn all_got(s: Streams, id: u64) -> bool {
    &&& s.marks_spec().got.contains(Claim::End { id })
    &&& forall|o: nat| o < s.ends_spec()[id] ==> s.marks_spec().got.contains(#[trigger] byte(id, o))
}

/// The client was told of the reset of each stream we reset that sent something, or acknowledged all of the stream.
pub proof fn lemma_reset_told(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.ends_spec().contains_key(id),
        s.send_reset(id),
    ensures
        reset_said(id, s.marks_spec()) || all_got(s, id),
{
    lemma_ends_ids(s);
    if over(s, id) {
        lemma_gone_told(s, id);
    } else {
        let k = lemma_sender_of(s, id);
        let p = s.entries@[k].send->0;
        p.lemma_wf();
        lemma_part_reset(id, p, s.marks@);
    }
}

/// Nothing past what was written was sent.
pub proof fn lemma_ends_wrote(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.ends_spec().contains_key(id),
        s.tx_part(id) is Some,
    ensures
        s.ends_spec()[id] <= s.wrote(id).len(),
{
    lemma_ends_ids(s);
    if id % 4 == 0 && s.is_removed(id) {
        reveal(wf_over);
        reveal(wf_entries);
        assert(has_id(s.entries@, id));
    }
    let k = lemma_sender_of(s, id);
    let p = s.entries@[k].send->0;
    p.lemma_wf();
    reveal(wf_fins);
    assert(wrote_ok(s.entries@[k], s.fins@));
}

/// A stream whose part has its FIN written has its end recorded.
pub proof fn lemma_fin_recorded(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_part(id) matches Some(p) && p.fin_written_spec(),
    ensures
        s.send_ended(id),
{
    let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
    lemma_part_at(s, k);
    reveal(wf_fins);
    assert(fin_of(s.entries@[k]));
}

proof fn lemma_part_reset(id: u64, p: SendStream, m: Marks)
    requires
        p.wf(),
        is_reset(p.state()),
        tx_told(id, p, m),
        p.pending_reset_spec() is None,
    ensures
        reset_said(id, m),
{
    p.lemma_wf();
    if p.state() is ResetRecvd {
        let (code, final_size) = choose|code: u64, final_size: u64| m.got.contains(#[trigger] is(RecFrame::ResetStream { id, code, final_size }));
        assert(m.has(is(RecFrame::ResetStream { id, code, final_size })));
    } else {
        let (code, final_size) = p.reset_spec()->0;
        assert(m.has(is(RecFrame::ResetStream { id, code, final_size })));
    }
}

/// Stream `id`, on which we sent, has no entry any more.
spec fn over(s: Streams, id: u64) -> bool {
    if id % 4 == 0 {
        s.is_removed(id)
    } else {
        !has_id(s.entries@, id)
    }
}

/// We send on request streams and our own.
proof fn lemma_ends_ids(s: Streams)
    requires
        s.wf(),
    ensures
        forall|id: u64| #[trigger] s.ends_spec().contains_key(id) ==> id % 4 == 0 || id % 4 == 3,
{
    reveal(wf_grants);
}

/// So is a stream that has none.
proof fn lemma_gone_told(s: Streams, id: u64)
    requires
        s.wf(),
        over(s, id),
        s.ends_spec().contains_key(id),
    ensures
        reset_said(id, s.marks_spec()) || s.marks_spec().got.contains(Claim::End { id }) && forall|o: nat| o < s.ends_spec()[id]
            ==> s.marks_spec().got.contains(#[trigger] byte(id, o)),
{
    reveal(wf_over);
    reveal(wf_entries);
    reveal(wf_grants);
    reveal(wf_limits);
    s.ids.lemma_wf();
    let m = s.marks@;
    assert(id % 4 == 3 ==> own_gone(s.entries@, s.ends@, id));
    assert(over_told(id, s.ends@[id], m));
    if reset_got(id, m) {
        let (code, final_size) = choose|code: u64, final_size: u64| m.got.contains(#[trigger] is(RecFrame::ResetStream { id, code, final_size }));
        assert(m.has(is(RecFrame::ResetStream { id, code, final_size })));
    }
}

} // verus!
