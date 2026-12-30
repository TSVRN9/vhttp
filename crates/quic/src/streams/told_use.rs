//! RFC 9000 §13.3 and §4.2, of streams with nothing they owe to send (`Streams::tx_clear`): the client was told of each STOP_SENDING
//! and of each limit we raised, by a frame that counts as sent or was acknowledged (`told.rs`); and no limit that is due to be raised
//! waits.
use super::*;
use super::spent;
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
    s.entries@[k].recv->0.lemma_part_undue();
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

/// And with no stream lagging it has not used up the limit, unless there is no more to give (RFC 9000 §4.2, `spent::wf_spent`).
pub proof fn lemma_data_room(s: Streams)
    requires
        s.wf(),
        s.tx_clear(),
        s.init_max_data() > 0,
        forall|x: u64| !lagging(#[trigger] s.rx_spec(x)),
    ensures
        s.conn_credit() < s.conn_recv_spec().limit_spec() || s.conn_recv_spec().limit_spec() == VARINT_MAX,
{
    lemma_data_told(s);
    s.lemma_conn_credit();
    super::poll::lemma_clear_of(s);
    reveal(wf_limits);
    reveal(wf_entries);
    s.conn_recv.lemma_wf();
    assert(spent::none_lags(s.entries@)) by {
        assert forall|i: int| 0 <= i < s.entries@.len() implies !spent::entry_lags(#[trigger] s.entries@[i]) by {
            let e = s.entries@[i];
            assert(entry_ok(e, s.rx_bidi, s.rx_uni));
            if let Some(r) = e.recv {
                assert(s.rtr@[e.id] == r.trace());
                assert(r.rfc() == s.rx_spec(e.id));
            }
        }
    }
    reveal(spent::wf_spent);
}

/// The same of a stream in Recv that we did not stop.
pub proof fn lemma_window_room(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.rx_window(id) > 0,
        s.rx_trace(id).len() > 0,
        s.rx_spec(id).stop is None,
        s.rx_spec(id).final_size is None,
        !lagging(s.rx_spec(id)),
    ensures
        s.rx_spec(id).high < s.rx_spec(id).limit || s.rx_spec(id).limit >= VARINT_MAX,
{
    lemma_window_told(s, id);
    let k = lemma_part_of(s, id);
    reveal(wf_entries);
    let e = s.entries@[k];
    assert(entry_ok(e, s.rx_bidi, s.rx_uni));
    let r = e.recv->0;
    r.lemma_wf();
    lemma_recv_inv(id, s.rx_window(id), s.rx_trace(id));
    lemma_polled_split(id, s.rx_spec(id));
    if s.rx_spec(id).high > 0 {
        assert(!ent_ctl(e));
        r.lemma_spent_room();
    }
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

pub(super) proof fn lemma_part_reset(id: u64, p: SendStream, m: Marks)
    requires
        p.wf(),
        is_reset(p.state()),
        tx_told(id, p, m),
        p.pending_reset_spec() is None,
    ensures
        reset_said(id, m) || p.state() is ResetRecvd && p.fin_written_spec() && over_told(id, p.sent_end_spec() as nat, m),
{
    p.lemma_wf();
    if p.state() is ResetRecvd && !reset_got(id, m) {
    } else if p.state() is ResetRecvd {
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

// =====================================================================================================================
// Why bytes never sent wait
// =====================================================================================================================

/// A STREAM piece of stream `id` is in flight.
pub open spec fn flying_on(s: Streams, id: u64) -> bool {
    exists|p: (u64, u64)| #[trigger] s.tx_flight(id).contains(p) && p.0 < p.1
}

/// The entry's part as `lemma_sender_of` has it.
pub(super) proof fn lemma_part_entry(s: Streams, id: u64) -> (k: int)
    requires
        s.wf(),
        s.tx_clear(),
        s.tx_part(id) is Some,
    ensures
        0 <= k < s.entries@.len() && s.entries@[k].id == id,
        s.entries@[k].send matches Some(p) && lemma_entry_says(s, k, p) && s.tx_part(id) == Some(p),
{
    let k = choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id;
    lemma_part_at(s, k);
    lemma_entry_of(s, k);
    k
}

pub(super) open(super) spec fn lemma_entry_says(s: Streams, k: int, p: SendStream) -> bool {
    let id = s.entries@[k].id;
    &&& p.wf() && p.flushed() && !p.data_owed_spec()
    &&& s.ends_spec().contains_key(id) && s.ends_spec()[id] == p.sent_end_spec()
    &&& s.send_reset(id) == p.reset_spec() is Some
    &&& s.wrote(id) == p.all_written()
    &&& s.tx_part(id) == Some(p)
    &&& p.cap_spec() == crate::send_stream::STREAM_SEND_CAP
}

proof fn lemma_entry_of(s: Streams, k: int)
    requires
        s.wf(),
        s.tx_clear(),
        0 <= k < s.entries@.len(),
    ensures
        s.entries@[k].send matches Some(p) ==> lemma_entry_says(s, k, p),
{
    reveal(wf_entries);
    reveal(wf_grants);
    reveal(wf_fins);
    super::poll::lemma_clear_of(s);
    lemma_told_ent(s, k);
    lemma_part_at(s, k);
    s.entries.lemma_wf();
    assert(super::emap::ent_ok(s.entries@[k]));
    assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
    assert(!ent_own(s.entries@[k]));
    assert(wrote_ok(s.entries@[k], s.fins@));
}

/// What the client's record and the stream's part `p` have in common, at rest.
pub open spec fn part_says(s: Streams, id: u64, p: SendStream) -> bool {
    &&& p.wf() && p.flushed() && !p.data_owed_spec() && p.reset_spec() is None
    &&& s.ends_spec().contains_key(id) && s.ends_spec()[id] == p.sent_end_spec()
    &&& s.wrote(id) == p.all_written()
    &&& s.tx_part(id) == Some(p)
    &&& cuts_said(id, p, s.marks_spec()) && tx_known(id, p, s.marks_spec()) && tx_told(id, p, s.marks_spec())
    &&& forall|q: (u64, u64)| #[trigger] p.flight_spec().contains(q) ==> s.tx_flight(id).contains(q)
}

pub proof fn lemma_part_says(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        s.tx_part(id) is Some,
        !s.send_reset(id),
    ensures
        part_says(s, id, s.tx_part(id)->0),
        !is_reset(s.tx_part(id)->0.state()),
{
    let k = lemma_part_entry(s, id);
    lemma_told_ent(s, k);
    s.entries@[k].send->0.lemma_wf();
}

/// Stream `j` has `MAX_FLUSH` short pieces out, and bytes never sent.
pub open spec fn shorts_wait(s: Streams, j: u64) -> bool {
    &&& s.tx_part(j) matches Some(p) && p.shorts_full() && p.acked_point_spec() < p.sent_end_spec() < p.all_written().len()
    &&& !s.send_reset(j)
}

/// The fewest of the bytes written, the stream's credit and the connection's that are left.
pub open spec fn left_of(s: Streams, p: SendStream) -> int {
    let (x, y, z) = (p.all_written().len() - p.sent_end_spec(), p.max_spec() - p.sent_end_spec(), s.conn_send_spec().max_spec() - s.conn_send_spec().used_spec());
    if x <= y && x <= z { x } else if y <= z { y } else { z }
}

/// RFC 9000 §4.1: why bytes written and never sent, on a stream with credit, wait for the client: fewer than `FLOOR` may go, behind
/// `MAX_FLUSH` short pieces, or its record of ranges acknowledged is full (`r.0`); or the connection has credit for fewer than `FLOOR`, and
/// stream `r.1` waits behind its short pieces.
pub proof fn lemma_new_waits(s: Streams, id: u64) -> (r: (Seq<nat>, u64))
    requires
        s.wf(),
        s.tx_clear(),
        s.tx_part(id) matches Some(p) && p.sent_end_spec() < p.max_spec(),
        !s.send_reset(id),
        s.ends_spec()[id] < s.wrote(id).len(),
        s.conn_send_spec().max_spec() > s.conn_send_spec().used_spec(),
    ensures
        ({
            let p = s.tx_part(id)->0;
            ||| shorts_wait(s, id) && left_of(s, p) < crate::ranges::FLOOR
            ||| p.gaps_full(r.0) && p.acked_point_spec() < p.sent_end_spec()
            ||| s.conn_send_spec().max_spec() - s.conn_send_spec().used_spec() < crate::ranges::FLOOR && shorts_wait(s, r.1)
        }),
{
    let k = lemma_part_entry(s, id);
    let p = s.entries@[k].send->0;
    super::poll::lemma_clear_of(s);
    assert(s.conn_send.wf()) by {
        reveal(wf_flow);
        reveal(wf_limits);
    }
    s.conn_send.lemma_wf();
    let av = s.conn_send.available_spec();
    if !p.dat_goes(av) {
        (p.lemma_new_held(av), id)
    } else {
        assert(ent_dat(s.entries@[k]));
        let i = choose|i: int| 0 <= i < s.entries@.len() && ent_dat(#[trigger] s.entries@[i]) && !s.entries@[i].send->0.slot_free();
        lemma_entry_of(s, i);
        let (j, q) = (s.entries@[i].id, s.entries@[i].send->0);
        q.lemma_due_next();
        q.lemma_due_left();
        q.lemma_shorts();
        (Seq::empty(), j)
    }
}

/// Stream `j` has bytes the client has yet to acknowledge: they hold its send buffer.
pub open spec fn holds_buffer(s: Streams, j: u64) -> bool {
    &&& s.tx_part(j) is Some && !s.send_reset(j)
    &&& flying_on(s, j) || s.ends_spec().contains_key(j) && s.ends_spec()[j] < s.wrote(j).len()
}

/// The streams of `js` do, each once, and none is `id`.
pub open spec fn holders(s: Streams, js: Seq<u64>, id: u64) -> bool {
    &&& js.no_duplicates() && !js.contains(id)
    &&& forall|i: int| 0 <= i < js.len() ==> holds_buffer(s, #[trigger] js[i])
}

/// The most one stream reserves.
spec fn whole() -> int {
    res_of(crate::send_stream::STREAM_SEND_CAP as nat) as int
}

/// Enough reserved by the first `n` entries but `id`'s has as many holders.
proof fn lemma_holders(s: Streams, id: u64, n: int) -> (js: Seq<u64>)
    requires
        s.wf(),
        s.tx_clear(),
        !s.stream_backlog_spec(),
        0 <= n <= s.entries@.len(),
    ensures
        holders(s, js, id),
        forall|j: u64| #[trigger] js.contains(j) ==> has_id(s.entries@.take(n), j),
        sum(s.entries@.take(n), 9) <= whole() * js.len() + if has_id(s.entries@.take(n), id) { val(s.entries@[ent_at(s, id)], 9) } else { 0 },
    decreases n,
{
    let a = s.entries@;
    if n == 0 {
        assert(a.take(0) =~= Seq::<Entry>::empty());
        Seq::empty()
    } else {
        let js = lemma_holders(s, id, n - 1);
        let e = a[n - 1];
        let (b, c) = (a.take(n - 1), a.take(n));
        assert(c.drop_last() =~= b && c.last() == e);
        lemma_entry_of(s, n - 1);
        assert(forall|j: int, k: int| 0 <= j < a.len() && 0 <= k < a.len() && j != k ==> (#[trigger] a[j]).id != (#[trigger] a[k]).id) by {
            reveal(wf_entries);
            s.entries.lemma_wf();
        }
        assert(!has_id(b, e.id)) by {
            if has_id(b, e.id) {
                let k = choose|k: int| 0 <= k < b.len() && (#[trigger] b[k]).id == e.id;
                assert(b[k] == a[k]);
            }
        }
        assert forall|j: u64| has_id(c, j) == (has_id(b, j) || j == e.id) by {
            if has_id(b, j) {
                let k = choose|k: int| 0 <= k < b.len() && (#[trigger] b[k]).id == j;
                assert(c[k] == b[k]);
            }
            if has_id(c, j) {
                let k = choose|k: int| 0 <= k < c.len() && (#[trigger] c[k]).id == j;
                if k < n - 1 {
                    assert(b[k] == c[k]);
                }
            }
            assert(c[n - 1].id == e.id);
        }
        assert(val(e, 9) <= whole()) by {
            lemma_reserved(s, n - 1);
        }
        if e.id == id {
            assert(ent_at(s, id) == n - 1);
            js
        } else if val(e, 9) == 0 {
            js
        } else {
            lemma_reserved(s, n - 1);
            let ks = js.push(e.id);
            assert forall|j: u64| #[trigger] ks.contains(j) implies has_id(c, j) by {
                let i = choose|i: int| 0 <= i < ks.len() && ks[i] == j;
                if i < js.len() {
                    assert(js[i] == j);
                    assert(js.contains(j));
                }
            }
            assert(!js.contains(e.id));
            assert(ks.no_duplicates());
            assert forall|i: int| 0 <= i < ks.len() implies holds_buffer(s, #[trigger] ks[i]) by {
                if i < js.len() {
                    assert(ks[i] == js[i]);
                }
            }
            assert(whole() * ks.len() == whole() * js.len() + whole()) by (nonlinear_arith)
                requires
                    ks.len() == js.len() + 1,
            ;
            ks
        }
    }
}

spec fn ent_at(s: Streams, id: u64) -> int {
    choose|k: int| 0 <= k < s.entries@.len() && (#[trigger] s.entries@[k]).id == id
}

/// An entry reserves no more than a whole queue's, and something only if it holds a buffer.
proof fn lemma_reserved(s: Streams, k: int)
    requires
        s.wf(),
        s.tx_clear(),
        !s.stream_backlog_spec(),
        0 <= k < s.entries@.len(),
    ensures
        0 <= val(s.entries@[k], 9) <= whole(),
        val(s.entries@[k], 9) > 0 ==> holds_buffer(s, s.entries@[k].id),
{
    lemma_entry_of(s, k);
    if let Some(p) = s.entries@[k].send {
        let id = s.entries@[k].id;
        p.lemma_reserve();
        if val(s.entries@[k], 9) > 0 {
            assert(!etd(s.entries@[k])) by {
                reveal(wf_entries);
                reveal(wf_limits);
                lemma_queue_ok(s.entries@, s.q);
                reveal(qinv);
                if s.entries@[k].queued {
                    lemma_q_some(s.entries@, k);
                }
            }
            p.lemma_td();
            {
                p.lemma_unsent_why();
                if p.sent_end_spec() >= p.all_written().len() {
                    let q = choose|q: (u64, u64)| #[trigger] p.flight_spec().contains(q) && q.0 < q.1;
                    assert(s.tx_flight(id).contains(q));
                }
            }
        }
    }
}

/// A queued entry counts.
proof fn lemma_q_some(a: Seq<Entry>, k: int)
    requires
        0 <= k < a.len(),
        a[k].queued,
    ensures
        qcount(a) > 0,
    decreases a.len(),
{
    if k < a.len() - 1 {
        lemma_q_some(a.drop_last(), k);
    }
}

/// A stream that we reset, or that was written on and has no sending part any more: the client was told of our RESET_STREAM, or it
/// acknowledged all of the stream.
pub proof fn lemma_over_told(s: Streams, id: u64)
    requires
        s.wf(),
        s.tx_clear(),
        id % 4 == 0 || id % 4 == 3,
        s.send_reset(id) || s.tx_part(id) is None && s.wrote(id).len() > 0,
    ensures
        reset_said(id, s.marks_spec()) || s.marks_spec().got.contains(Claim::End { id }),
{
    lemma_ends_ids(s);
    assert(s.ends_spec().contains_key(id) && (s.tx_part(id) is None ==> over(s, id))) by {
        reveal(wf_entries);
        reveal(wf_limits);
        reveal(wf_grants);
        reveal(wf_wrote);
        reveal(wf_over);
        s.ids.lemma_wf();
        if has_id(s.entries@, id) {
            let k = ent_at(s, id);
            lemma_part_at(s, k);
            assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
            assert(s.entries@[k].send is Some);
            assert(s.ends_spec().contains_key(s.entries@[k].id));
        } else {
            if s.send_reset(id) {
                assert(s.resets@.contains_key(id));
            }
            assert(created(s.ids, id)) by {
                if !created(s.ids, id) {
                    assert(wrote_at(s.fins@, id) == Seq::<u8>::empty());
                }
            }
            if id % 4 == 0 {
                assert(s.ids.peer_created_spec(id));
                assert(s.rtr@.contains_key(id));
                assert(s.removed@.contains(id));
            } else {
                assert(s.ids.local_uni_created_spec(id));
            }
        }
    }
    if s.send_reset(id) {
        lemma_reset_told(s, id);
    } else {
        lemma_gone_told(s, id);
    }
}

/// Our side of a request stream that a STOP_SENDING does not reset (RFC 9000 §3.5) was reset, or the client acknowledged all of it.
pub proof fn lemma_stop_met(s: Streams, id: u64)
    requires
        s.wf(),
        id % 4 == 0,
        s.tx_part(id) matches Some(p) ==> !(p.state() is Ready || p.state() is Send || p.state() is DataSent),
        s.tx_part(id) is None ==> s.ids_spec().peer_created_spec(id),
    ensures
        stop_met(s, id),
{
    reveal(wf_entries);
    reveal(wf_limits);
    s.ids.lemma_wf();
    if has_id(s.entries@, id) {
        let k = ent_at(s, id);
        lemma_part_at(s, k);
        lemma_told_ent(s, k);
        assert(entry_ok(s.entries@[k], s.rx_bidi, s.rx_uni));
        let p = s.entries@[k].send->0;
        p.lemma_wf();
    } else {
        assert(s.rtr@.contains_key(id));
        assert(s.removed@.contains(id));
        reveal(wf_over);
        assert(over_told(id, s.ends@[id], s.marks@));
    }
}

/// A stream with a code was reset.
pub proof fn lemma_coded(s: Streams, id: u64)
    ensures
        s.reset_code(id) is Some ==> s.send_reset(id),
{
}

/// How many whole queues `MAX_SEND_BUFFER` has room for.
pub const BUFFERS: usize = 10;

/// All but fewer than `FLOOR` of the bytes its queue has room for were sent past the first one the client has yet to acknowledge.
pub open spec fn queue_full(p: SendStream) -> bool {
    p.sent_end_spec() - p.acked_point_spec() > crate::send_stream::STREAM_SEND_CAP - crate::ranges::FLOOR
}

/// Nor can the application write more on a stream with fewer than `FLOOR` bytes written and not sent only when its own queue is full of
/// bytes the client has yet to acknowledge, or when `BUFFERS` other streams hold what the send queues may.
pub proof fn lemma_no_room(s: Streams, id: u64) -> (js: Seq<u64>)
    requires
        s.wf(),
        s.tx_clear(),
        !s.stream_backlog_spec(),
        s.send_room_spec(id) <= 0,
        !s.send_reset(id),
        s.tx_part(id) is Some ==> s.wrote(id).len() - s.ends_spec()[id] < crate::ranges::FLOOR,
    ensures
        holders(s, js, id),
        js.len() >= BUFFERS || s.tx_part(id) is Some && queue_full(s.tx_part(id)->0),
{
    let n = s.entries@.len() as int;
    let js = lemma_holders(s, id, n);
    s.lemma_room_is(id);
    assert(s.entries@.take(n) =~= s.entries@);
    assert(whole() == 98304 && MAX_SEND_BUFFER == 1048576) by (compute_only);
    if s.tx_part(id) is Some {
        let k = lemma_part_entry(s, id);
        let p = s.entries@[k].send->0;
        assert(ent_at(s, id) == k) by {
            reveal(wf_entries);
            s.entries.lemma_wf();
        }
        p.lemma_wf();
        p.lemma_reserve();
        let b = (MAX_SEND_BUFFER - s.tx_held() + p.held_spec()) as nat;
        if js.len() < BUFFERS {
            assert(whole() * js.len() <= whole() * 9) by (nonlinear_arith)
                requires
                    js.len() <= 9,
                    whole() == 98304,
            ;
            assert(b >= whole());
            assert(s.send_room_spec(id) == p.room_spec(b));
            p.lemma_queue_full(b);
        }
    } else {
        if has_id(s.entries@, id) {
            let k = ent_at(s, id);
            lemma_part_at(s, k);
        }
        if js.len() < BUFFERS {
            assert(whole() * js.len() <= whole() * 9) by (nonlinear_arith)
                requires
                    js.len() <= 9,
                    whole() == 98304,
            ;
        }
    }
    js
}

/// Nor on a stream that was reset: it holds nothing itself.
pub proof fn lemma_no_room_cut(s: Streams, id: u64) -> (js: Seq<u64>)
    requires
        s.wf(),
        s.tx_clear(),
        !s.stream_backlog_spec(),
        s.send_room_spec(id) <= 0,
        s.send_reset(id),
    ensures
        holders(s, js, id),
        js.len() >= BUFFERS,
{
    let n = s.entries@.len() as int;
    let js = lemma_holders(s, id, n);
    s.lemma_room_is(id);
    assert(s.entries@.take(n) =~= s.entries@);
    assert(whole() == 98304 && MAX_SEND_BUFFER == 1048576) by (compute_only);
    if js.len() < BUFFERS {
        assert(whole() * js.len() <= whole() * 9) by (nonlinear_arith)
            requires
                js.len() <= 9,
                whole() == 98304,
        ;
        if s.tx_part(id) is Some {
            let k = lemma_part_entry(s, id);
            let p = s.entries@[k].send->0;
            assert(ent_at(s, id) == k) by {
                reveal(wf_entries);
                s.entries.lemma_wf();
            }
            p.lemma_wf();
            lemma_reserved(s, k);
            let b = (MAX_SEND_BUFFER - s.tx_held() + p.held_spec()) as nat;
            assert(b >= whole());
            assert(s.send_room_spec(id) == p.room_spec(b));
            p.lemma_cut_room(b);
        } else if has_id(s.entries@, id) {
            lemma_part_at(s, ent_at(s, id));
        }
    }
    js
}

impl Streams {
    /// The connection's credit, as `lemma_send_limits` has the streams'.
    pub proof fn lemma_credit_said(&self)
        requires
            self.wf(),
        ensures
            self.conn_send_spec().max_spec() == crate::api_spec::grants::rfc_max_data(self.grants_spec().fs, self.grants_spec().data),
            self.conn_send_spec().used_spec() == crate::api_spec::grants::ends_sum(self.ends_spec()),
    {
        reveal(wf_grants);
    }
}

} // verus!
