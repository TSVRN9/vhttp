//! RFC 9000 §13.3 and §4.2, of streams with nothing they owe to send (`Streams::tx_clear`): the client was told of each STOP_SENDING
//! and of each limit we raised, by a frame that counts as sent or was acknowledged (`told.rs`); and no limit that is due to be raised
//! waits.
use super::*;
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

} // verus!
