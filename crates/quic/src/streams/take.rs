//! H34F-R15 (credit on poll): the application took one event of the connection's queue (`poll_stream_events`). A
//! receive event's bytes return their stream and connection credit (MAX_STREAM_DATA, MAX_DATA: RFC 9000 §4.1, as quinn
//! on read and ngtcp2 on `extend_max_*_offset`), and the stream's next delivery is ungated (EVCAP-R4); a `StopSending`
//! event's pendency clears (EVCAP-R2b). Then `gc`: the stream may now leave.
use super::*;
use super::spent;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

/// The most `on_polled_b` charges: the lookup, the entry read, the take's two descents (take the entry, put it back),
/// then `gc`'s (its own entry read and the removal).
pub open spec fn c_polled() -> nat {
    c_find() + 4 * c_swap() + c_gc()
}

/// The stream an event names.
pub open spec fn ev_id(e: SpecStreamEvent) -> u64 {
    match e {
        SpecStreamEvent::Data { id, .. } => id,
        SpecStreamEvent::Reset { id, .. } => id,
        SpecStreamEvent::StopSending { id, .. } => id,
    }
}

/// H34F-R15's step (`Streams::on_polled`): the application took event `e`. Nothing is pushed and no receive history
/// changes; `e`'s stream has its next queued event taken (a receive event) or its `StopSending` pendency cleared; a
/// removal is permanent and only of a released stream whose receiving part ended (`gc`, H34-R1); no sending part ends,
/// no peer limit moves, and the measures do not rise.
pub open spec fn poll_step(s0: Streams, s1: Streams, e: SpecStreamEvent) -> bool {
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events
    &&& forall|x: u64| rx_same_but_take(s0.rx_spec(x), #[trigger] s1.rx_spec(x))
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).taken == s0.rx_spec(x).taken + (if rx_event_id(e) == Some(x)
        && s0.rx_spec(x).taken < s0.rx_spec(x).events.len() {
        1nat
    } else {
        0nat
    })
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev && stop_id(e) != Some(x))
    &&& forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> s1.rx_ended(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> s0.is_removed(x) || s0.is_released(x)
    &&& forall|x: u64| #[trigger] s1.is_released(x) == s0.is_released(x)
    &&& send_step(s0, s1, Seq::<SpecStreamEvent>::empty(), None, None)
    &&& peer_limits_kept(s0, s1)
    &&& local_uni_kept(s0, s1)
    &&& inits_kept(s0, s1)
    &&& grants_kept(s0, s1)
    &&& tx_kept_but(s0, s1, None)
    &&& s1.failed_spec() == s0.failed_spec()
    &&& s1.measure() <= s0.measure()
    &&& hist_quiet(s0, s1)
    &&& told_same(s0, s1)
}

/// `b` is `a` but for what was taken and the `StopSending` pendency: a poll changes nothing else of a receiving part.
pub open spec fn rx_same_but_take(a: SpecRecv, b: SpecRecv) -> bool {
    b == (SpecRecv { taken: b.taken, stop_ev: b.stop_ev, ..a })
}

/// Nothing to take for `e`: its stream has no event queued (a receive event) or no `StopSending` pending.
spec fn nothing_to_take(s: Streams, e: SpecStreamEvent) -> bool {
    &&& rx_event_id(e) matches Some(x) ==> s.rx_spec(x).taken == s.rx_spec(x).events.len()
    &&& stop_id(e) matches Some(x) ==> !s.rx_spec(x).stop_ev
}

/// A stream without an entry, or of a type with no receiving part, has nothing to take (`removed_ok`; an unopened
/// stream's history is empty).
proof fn lemma_no_entry_nothing(s: Streams, e: SpecStreamEvent)
    requires
        s.wf(),
        !((ev_id(e) % 4 == 0 || ev_id(e) % 4 == 2) && has_id(s.entries@, ev_id(e))),
    ensures
        nothing_to_take(s, e),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let x = ev_id(e);
    s.ids.lemma_wf();
    if s.rtr@.contains_key(x) {
        assert(s.ids.peer_created_spec(x));
        assert(s.ids.peer_side_ok(x % 4 == 0));
        if !s.removed@.contains(x) {
            assert(has_id(s.entries@, x));
        }
    } else {
        assert(s.rx_trace(x) == Seq::<SpecRecvIn>::empty());
    }
}

/// Entry `i` holds `e`'s stream, whose receiving part (if any) has nothing to take for `e`.
proof fn lemma_nothing_at(s: Streams, i: int, e: SpecStreamEvent, stop: bool)
    requires
        s.wf(),
        0 <= i < s.entries@.len(),
        s.entries@[i].id == ev_id(e),
        stop == (e is StopSending),
        s.entries@[i].recv matches Some(r) ==> (if stop {
            !r.rfc().stop_ev
        } else {
            recv_queued(r.rfc()).len() == 0
        }),
        ev_id(e) % 4 == 0 || ev_id(e) % 4 == 2,
    ensures
        nothing_to_take(s, e),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let en = s.entries@[i];
    assert(entry_ok(en, s.rx_bidi, s.rx_uni));
    let r = en.recv->0;
    r.lemma_wf();
    assert(s.rx_spec(en.id) == r.rfc());
}

/// `on_polled` that takes nothing: no change, a step.
proof fn lemma_poll_noop(s: Streams, e: SpecStreamEvent)
    requires
        s.wf(),
        nothing_to_take(s, e),
    ensures
        poll_step(s, s, e),
{
    lemma_tidy_refl(s);
    s.lemma_rx_history();
    lemma_turn_refl(s);
    lemma_hist_same(s, s, ISet::empty());
    s.lemma_tx_history();
    assert(stop_fresh(s, s, Seq::<SpecStreamEvent>::empty()));
}

/// `on_polled`'s whole step from its pieces: the take (or the stop's clearing) and `gc`, composed.
proof fn lemma_poll_post(s0: Streams, s2: Streams, e: SpecStreamEvent)
    requires
        tidy_kept(s0, s2),
        s0.wf(),
        s2.wf(),
        qs4_kept(s0, s2),
        grants_kept(s0, s2),
        s2.resets == s0.resets,
        s2.failed == s0.failed,
        s2.measure() <= s0.measure(),
        forall|x: u64| #[trigger] s2.rx_spec(x).events == s0.rx_spec(x).events,
        forall|x: u64| rx_same_but_take(s0.rx_spec(x), #[trigger] s2.rx_spec(x)),
        forall|x: u64| #[trigger] s2.rx_spec(x).taken == s0.rx_spec(x).taken + (if rx_event_id(e) == Some(x)
            && s0.rx_spec(x).taken < s0.rx_spec(x).events.len() {
            1nat
        } else {
            0nat
        }),
        forall|x: u64| #[trigger] s2.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev && stop_id(e) != Some(x)),
        forall|x: u64| #[trigger] s0.is_removed(x) ==> s2.is_removed(x),
        forall|x: u64| #[trigger] s2.is_removed(x) ==> s0.is_removed(x) || s0.is_released(x),
        tx_kept_but(s0, s2, None),
    ensures
        poll_step(s0, s2, e),
{
    assert forall|x: u64| rx_part_kept(s0.rx_spec(x), #[trigger] s2.rx_spec(x)) by {
        assert(rx_same_but_take(s0.rx_spec(x), s2.rx_spec(x)));
    }
    assert forall|x: u64| part_on(s0.rx_spec(x), #[trigger] s2.rx_spec(x)) by {
        assert(rx_same_but_take(s0.rx_spec(x), s2.rx_spec(x)));
        lemma_recv_inv(x, s0.rx_window(x), s0.rx_trace(x));
    }
    lemma_turn_on(s0, s2);
    lemma_hist_same(s0, s2, ISet::empty());
    s2.lemma_rx_history();
    s2.lemma_tx_history();
    assert(stop_fresh(s0, s2, Seq::<SpecStreamEvent>::empty()));
    assert forall|x: u64| #[trigger] s0.fin_sent(x) implies s2.fin_sent(x) by {}
    assert forall|x: u64| #[trigger] s0.send_reset(x) implies s2.send_reset(x) by {}
}

/// `lemma_take_step`: the measure (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_take_measure(s0: Streams, s1: Streams, i: int, ne: Entry, k: u64, enq: bool, stop: bool)
    requires
        s0.wf(),
        s1.entries.wf(),
        0 <= i < s0.entries@.len(),
        s0.entries@[i].recv is Some,
        ne == (Entry { recv: ne.recv, queued: ne.queued, ..s0.entries@[i] }),
        ne.recv is Some,
        ne.recv->0.wf(),
        ne.recv->0.id_spec() == s0.entries@[i].recv->0.id_spec(),
        ne.recv->0.window_spec() == s0.entries@[i].recv->0.window_spec(),
        ne.recv->0.buffered_len_spec() == s0.entries@[i].recv->0.buffered_len_spec(),
        ne.recv->0.buffered_phys() == s0.entries@[i].recv->0.buffered_phys(),
        stop ==> k == 0 && ne.recv->0.rfc() == (SpecRecv { stop_ev: false, ..s0.entries@[i].recv->0.rfc() }),
        !stop ==> recv_queued(s0.entries@[i].recv->0.rfc()).len() > 0 && ne.recv->0.rfc() == recv_take(
            s0.entries@[i].recv->0.rfc(),
        ) && credited(ne.recv->0.rfc()) == credited(s0.entries@[i].recv->0.rfc()) + k,
        enq == (!stop && !s0.entries@[i].queued && eready(ne)),
        ne.queued == (s0.entries@[i].queued || enq),
        s1.entries@ == s0.entries@.update(i, ne),
        s1.rtr@ == s0.rtr@.insert(ne.id, ne.recv->0.trace()),
        s1.conn_recv.wf(),
        s1.conn_recv.consumed_spec() == s0.conn_recv.consumed_spec() + k,
        s1.conn_recv.limit_spec() == s0.conn_recv.limit_spec(),
        s1.conn_recv.window_spec() == s0.conn_recv.window_spec(),
        s1.conn_recv.cap_spec() == s0.conn_recv.cap_spec(),
        s1.q.wf(),
        s1.q@ == (if enq {
            s0.q@.push(ne.id)
        } else {
            s0.q@
        }),
        s1 == (Streams { entries: s1.entries, rtr: s1.rtr, conn_recv: s1.conn_recv, q: s1.q, ..s0 }),
    ensures
        s1.measure() <= s0.measure(),
{
    reveal(wf_entries);
    let a = s0.entries@;
    let t = s1.entries@;
    let e0 = a[i];
    let r0 = e0.recv->0;
    let r1 = ne.recv->0;
    assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
    r0.lemma_wf();
    r1.lemma_wf();
    if !stop {
        lemma_take_wt(r0.id_spec(), r0.rfc());
    }
    assert(etd(ne) == etd(e0));
    // The measure: the part's weight falls by one with each take, and the queue grows by at most that one.
    assert(ids_distinct(a));
    assert forall|kk: int| 0 <= kk < a.len() implies #[trigger] t[kk].id == a[kk].id by {}
    assert forall|kk: int| 0 <= kk < a.len() && kk != i implies (s0.rxw())(#[trigger] a[kk].id) == (s1.rxw())(
        a[kk].id,
    ) by {
        assert(a[kk].id != a[i].id);
        assert(s1.rx_trace(a[kk].id) == s0.rx_trace(a[kk].id));
    }
    lemma_ew_one(s0.rxw(), s1.rxw(), a, t, i);
    lemma_sum_update(a, i, ne, 11);
    assert(val(ne, 11) == val(e0, 11));
    lemma_entries_bound(s0);
}

/// Entry `i`'s receiving part took its next queued event (`k` bytes, credit returned to `conn_recv`) or cleared its
/// `StopSending` pendency (`k == 0`); its id joined the queue (`enq`) as the part became ready again. `wf` holds and
/// the measure does not rise: the take lowers the part's delivery weight by one (`lemma_take_wt`), which pays for the
/// queue slot.
#[verifier::spinoff_prover]
proof fn lemma_take_step(s0: Streams, s1: Streams, i: int, ne: Entry, k: u64, enq: bool, stop: bool)
    requires
        s0.wf(),
        s1.entries.wf(),
        0 <= i < s0.entries@.len(),
        s0.entries@[i].recv is Some,
        ne == (Entry { recv: ne.recv, queued: ne.queued, ..s0.entries@[i] }),
        ne.recv is Some,
        ne.recv->0.wf(),
        spent_ok(ne.recv->0),
        ne.recv->0.id_spec() == s0.entries@[i].recv->0.id_spec(),
        ne.recv->0.window_spec() == s0.entries@[i].recv->0.window_spec(),
        ne.recv->0.buffered_len_spec() == s0.entries@[i].recv->0.buffered_len_spec(),
        ne.recv->0.buffered_phys() == s0.entries@[i].recv->0.buffered_phys(),
        stop ==> k == 0 && ne.recv->0.rfc() == (SpecRecv { stop_ev: false, ..s0.entries@[i].recv->0.rfc() }),
        !stop ==> recv_queued(s0.entries@[i].recv->0.rfc()).len() > 0 && ne.recv->0.rfc() == recv_take(
            s0.entries@[i].recv->0.rfc(),
        ) && credited(ne.recv->0.rfc()) == credited(s0.entries@[i].recv->0.rfc()) + k,
        ent_claims_kept(s0.entries@[i], ne),
        s1.conn_recv.claim() is Some ==> s1.conn_recv.claim() == s0.conn_recv.claim(),
        enq == (!stop && !s0.entries@[i].queued && eready(ne)),
        ne.queued == (s0.entries@[i].queued || enq),
        s1.entries@ == s0.entries@.update(i, ne),
        s1.rtr@ == s0.rtr@.insert(ne.id, ne.recv->0.trace()),
        s1.conn_recv.wf(),
        s1.conn_recv.consumed_spec() == s0.conn_recv.consumed_spec() + k,
        s1.conn_recv.limit_spec() == s0.conn_recv.limit_spec(),
        s1.conn_recv.window_spec() == s0.conn_recv.window_spec(),
        s1.conn_recv.cap_spec() == s0.conn_recv.cap_spec(),
        s1.conn_recv.advertised() >= s0.conn_recv.advertised(),
        k > 0 ==> s0.conn_counted < s1.conn_recv.advertised() || s1.conn_recv.advertised() == s1.conn_recv.cap_spec(),
        s1.q.wf(),
        s1.q@ == (if enq {
            s0.q@.push(ne.id)
        } else {
            s0.q@
        }),
        s1 == (Streams { entries: s1.entries, rtr: s1.rtr, conn_recv: s1.conn_recv, q: s1.q, ..s0 }),
    ensures
        s1.wf(),
        s1.measure() <= s0.measure(),
        forall|j: u64| j != ne.id ==> #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        s1.rx_spec(ne.id) == ne.recv->0.rfc(),
        s0.rx_spec(ne.id) == s0.entries@[i].recv->0.rfc(),
        s1.n_entries() == s0.n_entries(),
        tops_kept(s0, s1),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s0.entries@;
    let t = s1.entries@;
    let e0 = a[i];
    let r0 = e0.recv->0;
    let r1 = ne.recv->0;
    assert(entry_ok(e0, s0.rx_bidi, s0.rx_uni));
    r0.lemma_wf();
    r1.lemma_wf();
    s0.conn_recv.lemma_wf();
    if !stop {
        lemma_take_wt(r0.id_spec(), r0.rfc());
    }
    // `wf`: the sums (lemma_recv_ok, nothing counted), the queue (lemma_enqueue).
    lemma_recv_ok(s0, i, ne, 0);
    lemma_queue_ok(a, s0.q);
    lemma_qinv_facts(a, s0.q@);
    assert(etd(ne) == etd(e0));
    if stop {
        assert(recv_ready(r1.rfc()) == recv_ready(r0.rfc()));
        assert(eready(ne) == eready(e0));
    }
    assert(enq == ((eready(ne) || etd(ne)) && !e0.queued));
    lemma_enqueue(s0, i, ne, enq);
    lemma_queue_ok(t, s1.q);
    assert(s0.rtr@[ne.id] == r0.trace());
    assert(s0.rx_spec(ne.id) == r0.rfc());
    assert(s1.rx_spec(ne.id) == r1.rfc());
    assert(wf_flow(t, s1.ids, s1.conn_recv, s1.conn_send, s1.conn_counted, s1.gone@, s1.tx_gone@));
    assert(wf_send_buf(t));
    if k == 0 {
        lemma_recv_inv(r0.id_spec(), r0.window_spec(), r0.trace());
        lemma_recv_inv(r1.id_spec(), r1.window_spec(), r1.trace());
        lemma_polled_split(r0.id_spec(), r0.rfc());
        lemma_polled_split(r1.id_spec(), r1.rfc());
        assert(spent::entry_lags(e0) ==> spent::entry_lags(ne));
    }
    spent::lemma_spent_fed(a, i, ne, s0.conn_recv, s1.conn_recv, s0.conn_counted, s0.conn_counted, k);
    lemma_take_measure(s0, s1, i, ne, k, enq, stop);
    lemma_part_at(s0, i);
    crate::streams::hist::lemma_tops_swap(s0, s1, i);
    lemma_told_conn(s0);
    lemma_grants_update(s0, s1, i, ne);
}

/// The take's credit fits the connection's limit: what is returned is at most what was counted.
proof fn lemma_take_room(s0: Streams, i: int, ne: Entry, k: u64)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        s0.entries@[i].recv is Some,
        ne == (Entry { recv: ne.recv, queued: ne.queued, ..s0.entries@[i] }),
        ne.recv is Some,
        ne.recv->0.wf(),
        spent_ok(ne.recv->0),
        ne.recv->0.id_spec() == s0.entries@[i].recv->0.id_spec(),
        ne.recv->0.window_spec() == s0.entries@[i].recv->0.window_spec(),
        counted(ne.recv->0.rfc()) == counted(s0.entries@[i].recv->0.rfc()),
        credited(ne.recv->0.rfc()) == credited(s0.entries@[i].recv->0.rfc()) + k,
    ensures
        s0.conn_recv.consumed_spec() + k <= s0.conn_recv.limit_spec(),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    s0.conn_recv.lemma_wf();
    lemma_recv_ok(s0, i, ne, 0);
}

/// The queue has room for the id the take re-queues.
proof fn lemma_take_q_room(s0: Streams, i: int, ne: Entry, enq: bool)
    requires
        s0.wf(),
        0 <= i < s0.entries@.len(),
        ne.id == s0.entries@[i].id,
        ne.send == s0.entries@[i].send,
        ne.recv is Some,
        enq == (!s0.entries@[i].queued && eready(ne)),
        ne.queued == (s0.entries@[i].queued || enq),
        enq,
    ensures
        s0.q.wf(),
        s0.q@.len() < IDQ_CAP,
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    lemma_queue_ok(s0.entries@, s0.q);
    lemma_qinv_facts(s0.entries@, s0.q@);
    assert(etd(ne) == etd(s0.entries@[i]));
    lemma_enqueue(s0, i, ne, enq);
}

/// `take_at`'s step from `s0` to `s1` on entry `i`, which became `ne`: `lemma_take_facts`'s requires on the take.
spec fn take_post(s0: Streams, s1: Streams, i: int, ne: Entry, stop: bool) -> bool {
    &&& 0 <= i < s0.entries@.len()
    &&& s0.entries@[i].recv is Some
    &&& ne.id == s0.entries@[i].id
    &&& ne.recv is Some
    &&& stop ==> ne.recv->0.rfc() == (SpecRecv { stop_ev: false, ..s0.entries@[i].recv->0.rfc() })
    &&& !stop ==> recv_queued(s0.entries@[i].recv->0.rfc()).len() > 0 && ne.recv->0.rfc() == recv_take(
        s0.entries@[i].recv->0.rfc(),
    )
    &&& forall|j: u64| j != ne.id ==> #[trigger] s1.rx_trace(j) == s0.rx_trace(j)
    &&& s1.rx_spec(ne.id) == ne.recv->0.rfc()
    &&& s0.rx_spec(ne.id) == s0.entries@[i].recv->0.rfc()
    &&& s1 == (Streams { entries: s1.entries, rtr: s1.rtr, conn_recv: s1.conn_recv, q: s1.q, ..s0 })
    &&& s1.conn_recv.limit_spec() == s0.conn_recv.limit_spec()
    &&& s1.measure() <= s0.measure()
    &&& tops_kept(s0, s1)
    &&& line_kept(s0.q@, s1.q@)
    &&& forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j)
    &&& s1.entries@.len() == s0.entries@.len()
    &&& s1.entries@[i].id == s0.entries@[i].id
}

/// The take (`s0` to `s1`, `lemma_take_step`) then `gc` (`s1` to `s2`): `lemma_poll_post`'s pieces.
proof fn lemma_take_facts(s0: Streams, s1: Streams, s2: Streams, e: SpecStreamEvent, i: int, ne: Entry, stop: bool)
    requires
        s0.wf(),
        s1.wf(),
        s2.wf(),
        0 <= i < s0.entries@.len(),
        s0.entries@[i].recv is Some,
        ne.id == s0.entries@[i].id,
        ne.id == ev_id(e),
        stop == (e is StopSending),
        ne.recv is Some,
        stop ==> ne.recv->0.rfc() == (SpecRecv { stop_ev: false, ..s0.entries@[i].recv->0.rfc() }),
        !stop ==> recv_queued(s0.entries@[i].recv->0.rfc()).len() > 0 && ne.recv->0.rfc() == recv_take(
            s0.entries@[i].recv->0.rfc(),
        ),
        forall|j: u64| j != ne.id ==> #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        s1.rx_spec(ne.id) == ne.recv->0.rfc(),
        s0.rx_spec(ne.id) == s0.entries@[i].recv->0.rfc(),
        s1.conn_recv.limit_spec() == s0.conn_recv.limit_spec(),
        s1 == (Streams { entries: s1.entries, rtr: s1.rtr, conn_recv: s1.conn_recv, q: s1.q, ..s0 }),
        s1.measure() <= s0.measure(),
        tops_kept(s0, s1),
        line_kept(s0.q@, s1.q@),
        forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j),
        s2.same_traces(s1),
        s2.resets == s1.resets,
        s2.failed == s1.failed,
        s2.fins == s1.fins,
        qs4_kept(s1, s2),
        grants_kept(s1, s2),
        s2.measure() == s1.measure(),
        forall|j: u64| #[trigger] s2.is_removed(j) == (s1.is_removed(j) || (j == ne.id && s2.is_removed(ne.id))),
        tx_kept_but(s1, s2, None),
    ensures
        qs4_kept(s0, s2),
        grants_kept(s0, s2),
        s2.resets == s0.resets,
        s2.failed == s0.failed,
        s2.measure() <= s0.measure(),
        forall|x: u64| #[trigger] s2.rx_spec(x).events == s0.rx_spec(x).events,
        forall|x: u64| rx_same_but_take(s0.rx_spec(x), #[trigger] s2.rx_spec(x)),
        forall|x: u64| #[trigger] s2.rx_spec(x).taken == s0.rx_spec(x).taken + (if rx_event_id(e) == Some(x)
            && s0.rx_spec(x).taken < s0.rx_spec(x).events.len() {
            1nat
        } else {
            0nat
        }),
        forall|x: u64| #[trigger] s2.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev && stop_id(e) != Some(x)),
        forall|x: u64| #[trigger] s0.is_removed(x) ==> s2.is_removed(x),
        forall|x: u64| #[trigger] s2.is_removed(x) ==> s0.is_removed(x) || s0.is_released(x),
        tx_kept_but(s0, s2, None),
{
    assert(s1.ends_spec() == s0.ends_spec() && s1.grants_spec() == s0.grants_spec());
    lemma_grants_trans(s0, s1, s2);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let id = ne.id;
    let r0 = s0.entries@[i].recv->0.rfc();
    assert(entry_ok(s0.entries@[i], s0.rx_bidi, s0.rx_uni));
    assert(s0.rx_window(id) == s1.rx_window(id));
    assert forall|x: u64| #[trigger] s2.rx_spec(x) == s1.rx_spec(x) by {
        assert(s2.rx_trace(x) == s1.rx_trace(x));
    }
    assert forall|x: u64| x != id implies #[trigger] s1.rx_spec(x) == s0.rx_spec(x) by {}
    if !stop {
        s0.entries@[i].recv->0.lemma_wf();
        lemma_take_bytes(id, r0);
    }
    s2.lemma_removed_released();
    assert forall|x: u64| #[trigger] s2.is_removed(x) implies s0.is_removed(x) || s0.is_released(x) by {
        assert(s2.is_released(x) == s0.is_released(x));
    }
    assert forall|x: u64| !#[trigger] s2.let_go(x) implies s2.tx_out(x) == s0.tx_out(x) by {
        assert(s1.send_reset(x) == s2.send_reset(x));
    }
}

impl Streams {
    /// `on_polled`'s take on entry `i` (split for the rlimit): the receiving part takes its next event (or its
    /// `StopSending` pendency), the credit returns, the id re-queues if the part is ready again.
    #[verifier::spinoff_prover]
    fn take_at(&mut self, id: u64, Ghost(i): Ghost<usize>, stop: bool) -> (r: Ghost<Entry>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == id,
            old(self).entries@[i as int].recv matches Some(rr) && (if stop {
                rr.rfc().stop_ev
            } else {
                recv_queued(rr.rfc()).len() > 0
            }),
        ensures
            tidy_but(*old(self), *final(self), Some(id)),
            final(self).wf(),
            take_post(*old(self), *final(self), i as int, r@, stop),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof {
            assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
            lemma_entries_bound(s0);
        }
        let mut en = Entry { id: id, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap(id, Ghost(i), &mut en);
        let ghost e0 = en;
        let mut r = en.recv.take().unwrap();
        let mut k: u64 = 0;
        if stop {
            r.take_stop();
        } else {
            k = r.take();
        }
        let enq = !stop && !en.queued && r.has_ready();
        en.recv = Some(r);
        if enq {
            en.queued = true;
        }
        let ghost ne = en;
        self.rtr = Ghost(self.rtr@.insert(id, ne.recv->0.trace()));
        proof {
            self.conn_recv.lemma_wf();
            lemma_take_room(s0, i as int, ne, k);
        }
        let spent = self.conn_counted >= self.conn_recv.limit();
        let ghost cr0 = self.conn_recv;
        self.conn_recv.on_consumed(k, spent);
        proof {
            RecvCredit::lemma_consumed_room(cr0, self.conn_recv, k, self.conn_counted);
        }
        let _ = self.entries.em_swap(id, Ghost(i), &mut en);
        if enq {
            proof {
                lemma_take_q_room(s0, i as int, ne, enq);
            }
            self.q.push(id);
        }
        let ghost s1 = *self;
        proof {
            assert(self.entries@ =~= s0.entries@.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            assert(e0 == s0.entries@[i as int]);
            lemma_queue_ok(s0.entries@, s0.q);
            lemma_take_step(s0, s1, i as int, ne, k, enq, stop);
            lemma_part_at(s0, i as int);
            lemma_part_at(s1, i as int);
            assert forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j) by {
                if j != id {
                    lemma_part_other(s0, s1, i as int, j);
                }
            }
        }
        proof {
            assert(take_post(s0, s1, i as int, ne, stop));
        }
        Ghost(ne)
    }

    /// `on_polled`'s take on entry `i` (split for the rlimit): the receiving part takes its next event (or its
    /// `StopSending` pendency), the credit returns, the id re-queues if the part is ready again.
    #[verifier::spinoff_prover]
    fn take_at_b(&mut self, id: u64, Ghost(i): Ghost<usize>, stop: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: Ghost<Entry>)
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            old(self).entries@[i as int].id == id,
            old(self).entries@[i as int].recv matches Some(rr) && (if stop {
                rr.rfc().stop_ev
            } else {
                recv_queued(rr.rfc()).len() > 0
            }),
            old(bud).n() >= 2 * c_swap(),
        ensures
            tidy_but(*old(self), *final(self), Some(id)),
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>(),
            final(self).wf(),
            take_post(*old(self), *final(self), i as int, r@, stop),
            old(bud).n() - final(bud).n() <= 2 * c_swap(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        proof {
            assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
            lemma_entries_bound(s0);
        }
        let mut en = Entry { id: id, recv: None, send: None, queued: false, released: false };
        let _ = self.entries.em_swap_b(id, Ghost(i), &mut en, Tracked(bud));
        let ghost e0 = en;
        let mut r = en.recv.take().unwrap();
        let mut k: u64 = 0;
        if stop {
            r.take_stop();
        } else {
            k = r.take();
        }
        let enq = !stop && !en.queued && r.has_ready();
        en.recv = Some(r);
        if enq {
            en.queued = true;
        }
        let ghost ne = en;
        self.rtr = Ghost(self.rtr@.insert(id, ne.recv->0.trace()));
        proof {
            self.conn_recv.lemma_wf();
            lemma_take_room(s0, i as int, ne, k);
        }
        let spent = self.conn_counted >= self.conn_recv.limit();
        let ghost cr0 = self.conn_recv;
        self.conn_recv.on_consumed(k, spent);
        proof {
            RecvCredit::lemma_consumed_room(cr0, self.conn_recv, k, self.conn_counted);
        }
        let _ = self.entries.em_swap_b(id, Ghost(i), &mut en, Tracked(bud));
        if enq {
            proof {
                lemma_take_q_room(s0, i as int, ne, enq);
            }
            self.q.push(id);
        }
        let ghost s1 = *self;
        proof {
            assert(self.entries@ =~= s0.entries@.update(i as int, ne));
            lemma_tidy_update(s0, *self, i as int, ne);
            assert(e0 == s0.entries@[i as int]);
            lemma_queue_ok(s0.entries@, s0.q);
            lemma_take_step(s0, s1, i as int, ne, k, enq, stop);
            lemma_part_at(s0, i as int);
            lemma_part_at(s1, i as int);
            assert forall|j: u64| #[trigger] s1.tx_out(j) == s0.tx_out(j) by {
                if j != id {
                    lemma_part_other(s0, s1, i as int, j);
                }
            }
        }
        proof {
            assert(take_post(s0, s1, i as int, ne, stop));
        }
        Ghost(ne)
    }

    /// The application took event `e` (H34F-R15): a receive event's bytes return their stream and connection credit
    /// and the stream's next delivery is ungated (re-queued if it has bytes or the FIN left); a `StopSending` event's
    /// pendency clears (EVCAP-R2b). Then `gc`. Nothing for a stream without an entry or with nothing queued. One lookup,
    /// at most three descents and one `gc`.
    pub fn on_polled(&mut self, e: &StreamEvent)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            poll_step(*old(self), *final(self), e@),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let (id, stop) = match e {
            StreamEvent::Data { id, .. } => (*id, false),
            StreamEvent::Reset { id, .. } => (*id, false),
            StreamEvent::StopSending { id, .. } => (*id, true),
        };
        if !(id % 4 == 0 || id % 4 == 2) {
            proof {
                lemma_no_entry_nothing(s0, e@);
                lemma_poll_noop(s0, e@);
            }
            return;
        }
        let (found, Ghost(i), _) = self.find(id);
        if !found {
            proof {
                lemma_no_entry_nothing(s0, e@);
                lemma_poll_noop(s0, e@);
            }
            return;
        }
        proof {
            assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
            lemma_entries_bound(s0);
        }
        let pending = match &self.entry(id, Ghost(i)).0.recv {
            Some(r) => if stop {
                r.stop_queued()
            } else {
                r.queued_events() > 0
            },
            None => false,
        };
        if !pending {
            proof {
                lemma_nothing_at(s0, i as int, e@, stop);
                lemma_poll_noop(s0, e@);
            }
            return;
        }
        let Ghost(ne) = self.take_at(id, Ghost(i), stop);
        let ghost s1 = *self;
        let _ = self.gc(id, Ghost(i));
        proof {
            lemma_take_facts(s0, s1, *self, e@, i as int, ne, stop);
            lemma_tidy_gc(s0, s1, *self, id);
            lemma_poll_post(s0, *self, e@);
        }
    }

    /// `on_polled` on the Budget API: within `c_polled()`.
    pub fn on_polled_b(&mut self, e: &StreamEvent, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_polled(),
        ensures
            final(bud).asked() <= old(bud).asked() + 6 * node_bytes::<()>(),
            final(self).wf(),
            poll_step(*old(self), *final(self), e@),
            old(bud).n() - final(bud).n() <= c_polled(),
    {
        proof { reveal(wf_limits); reveal(wf_flow); reveal(wf_send_buf); reveal(wf_entries); }
        let ghost s0 = *self;
        let ghost b0 = bud.n();
        let (id, stop) = match e {
            StreamEvent::Data { id, .. } => (*id, false),
            StreamEvent::Reset { id, .. } => (*id, false),
            StreamEvent::StopSending { id, .. } => (*id, true),
        };
        if !(id % 4 == 0 || id % 4 == 2) {
            proof {
                lemma_no_entry_nothing(s0, e@);
                lemma_poll_noop(s0, e@);
            }
            return;
        }
        let (found, Ghost(i)) = self.find_b(id, Tracked(bud));
        if !found {
            proof {
                lemma_no_entry_nothing(s0, e@);
                lemma_poll_noop(s0, e@);
            }
            return;
        }
        proof {
            assert(entry_ok(s0.entries@[i as int], s0.rx_bidi, s0.rx_uni));
            lemma_entries_bound(s0);
        }
        let pending = match &self.entry_b(id, Ghost(i), Tracked(bud)).recv {
            Some(r) => if stop {
                r.stop_queued()
            } else {
                r.queued_events() > 0
            },
            None => false,
        };
        if !pending {
            proof {
                lemma_nothing_at(s0, i as int, e@, stop);
                lemma_poll_noop(s0, e@);
            }
            return;
        }
        let Ghost(ne) = self.take_at_b(id, Ghost(i), stop, Tracked(bud));
        let ghost s1 = *self;
        let _ = self.gc_b(id, Ghost(i), Tracked(bud));
        proof {
            let d = (s1.n_entries() - self.n_entries()) as nat;
            assert(d * c_gc() <= c_gc()) by (nonlinear_arith)
                requires
                    d <= 1,
            ;
            assert(b0 - bud.n() <= c_polled());
            lemma_take_facts(s0, s1, *self, e@, i as int, ne, stop);
            lemma_tidy_gc(s0, s1, *self, id);
            lemma_poll_post(s0, *self, e@);
        }
    }
}


/// `a` or `b`, the smaller.
pub open spec fn nmin(a: nat, b: nat) -> nat {
    if a <= b {
        a
    } else {
        b
    }
}

/// H34F-R15's step for `poll_stream_events` (`on_polled_all`): `on_polled` over the events `q`, in order. Nothing is
/// pushed and no receive history changes; each stream has as many of its queued events taken as `q` holds of them,
/// and its `StopSending` pendency cleared if `q` holds that event; the rest as `poll_step`.
pub open spec fn poll_steps(s0: Streams, s1: Streams, q: Seq<SpecStreamEvent>) -> bool {
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events
    &&& forall|x: u64| rx_same_but_take(s0.rx_spec(x), #[trigger] s1.rx_spec(x))
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).taken == nmin(
        s0.rx_spec(x).taken + rx_of(q, x).len(),
        s0.rx_spec(x).events.len(),
    )
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev && stop_count(q, x) == 0)
    &&& forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> s1.rx_ended(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> s0.is_removed(x) || s0.is_released(x)
    &&& forall|x: u64| #[trigger] s1.is_released(x) == s0.is_released(x)
    &&& send_step(s0, s1, Seq::<SpecStreamEvent>::empty(), None, None)
    &&& peer_limits_kept(s0, s1)
    &&& local_uni_kept(s0, s1)
    &&& inits_kept(s0, s1)
    &&& grants_kept(s0, s1)
    &&& tx_kept_but(s0, s1, None)
    &&& s1.failed_spec() == s0.failed_spec()
    &&& s1.measure() <= s0.measure()
    &&& hist_quiet(s0, s1)
    &&& told_same(s0, s1)
}

/// No event taken: a `poll_steps` of none.
pub proof fn lemma_poll_steps_refl(s: Streams)
    requires
        s.wf(),
    ensures
        poll_steps(s, s, Seq::<SpecStreamEvent>::empty()),
{
    lemma_tidy_refl(s);
    let e = Seq::<SpecStreamEvent>::empty();
    s.lemma_rx_history();
    s.lemma_tx_history();
    lemma_stop_count_none(e);
    lemma_turn_refl(s);
    lemma_hist_same(s, s, ISet::empty());
    assert forall|x: u64| #[trigger] s.rx_spec(x).taken == nmin(
        s.rx_spec(x).taken + rx_of(e, x).len(),
        s.rx_spec(x).events.len(),
    ) by {
        assert(rx_of(e, x) =~= Seq::<SpecStreamEvent>::empty());
        lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
    }
    assert(stop_fresh(s, s, e));
}

/// `poll_steps` then `poll_step` is `poll_steps` of one more.
pub proof fn lemma_poll_steps_push(s0: Streams, s1: Streams, s2: Streams, q: Seq<SpecStreamEvent>, e: SpecStreamEvent)
    requires
        s0.wf(),
        poll_steps(s0, s1, q),
        poll_step(s1, s2, e),
    ensures
        poll_steps(s0, s2, q.push(e)),
{
    lemma_tidy_after(s0, s1, s2);
    let q2 = q.push(e);
    assert(q2.drop_last() =~= q);
    assert(q2.last() == e);
    assert forall|x: u64| #[trigger] s2.rx_spec(x).taken == nmin(
        s0.rx_spec(x).taken + rx_of(q2, x).len(),
        s0.rx_spec(x).events.len(),
    ) by {
        lemma_recv_inv(x, s0.rx_window(x), s0.rx_trace(x));
        assert(s1.rx_spec(x).taken == nmin(s0.rx_spec(x).taken + rx_of(q, x).len(), s0.rx_spec(x).events.len()));
        assert(s1.rx_spec(x).events == s0.rx_spec(x).events);
        if rx_event_id(e) == Some(x) {
            assert(rx_of(q2, x) == rx_of(q, x).push(e));
        } else {
            assert(rx_of(q2, x) == rx_of(q, x));
        }
    }
    assert forall|x: u64| #[trigger] s2.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev && stop_count(q2, x) == 0) by {
        assert(s1.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev && stop_count(q, x) == 0));
    }
    assert forall|x: u64| rx_same_but_take(s0.rx_spec(x), #[trigger] s2.rx_spec(x)) by {
        assert(rx_same_but_take(s0.rx_spec(x), s1.rx_spec(x)));
        assert(rx_same_but_take(s1.rx_spec(x), s2.rx_spec(x)));
    }
    let n = Seq::<SpecStreamEvent>::empty();
    lemma_send_trans(s0, s1, s2, n, n, None, None);
    lemma_hist_quiet_trans(s0, s1, s2);
    assert(n + n =~= n);
    assert forall|x: u64| #[trigger] s2.is_removed(x) implies s0.is_removed(x) || s0.is_released(x) by {
        if !s1.is_removed(x) {
            assert(s1.is_released(x));
        }
    }
}

/// The whole queue taken: every stream's queued events taken and its `StopSending` cleared, so the match holds of the
/// empty queue.
pub proof fn lemma_poll_steps_all(s0: Streams, s1: Streams, q: Seq<SpecStreamEvent>)
    requires
        s0.wf(),
        ev_match(s0, q),
        poll_steps(s0, s1, q),
    ensures
        ev_match(s1, Seq::<SpecStreamEvent>::empty()),
{
    reveal(ev_match);
    let e = Seq::<SpecStreamEvent>::empty();
    lemma_stop_count_none(e);
    assert forall|x: u64| #[trigger] rx_of(e, x) == recv_queued(s1.rx_spec(x)) by {
        lemma_recv_inv(x, s0.rx_window(x), s0.rx_trace(x));
        assert(rx_of(q, x) == recv_queued(s0.rx_spec(x)));
        assert(rx_of(e, x) =~= Seq::<SpecStreamEvent>::empty());
        assert(recv_queued(s1.rx_spec(x)) =~= Seq::<SpecStreamEvent>::empty());
    }
    assert forall|x: u64| x % 4 == 0 implies (#[trigger] stop_count(e, x) == 1) == s1.rx_spec(x).stop_ev by {
        assert((stop_count(q, x) == 1) == s0.rx_spec(x).stop_ev);
    }
}

impl Streams {
    /// `on_polled` for each event of `evs`, in order (`poll_stream_events`).
    pub fn on_polled_all(&mut self, evs: &Vec<StreamEvent>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            poll_steps(*old(self), *final(self), event_views(evs@)),
    {
        let ghost s0 = *self;
        proof {
            lemma_poll_steps_refl(s0);
            assert(event_views(evs@).take(0) =~= Seq::<SpecStreamEvent>::empty());
        }
        let n = evs.len();
        let mut k: usize = 0;
        while k < n
            invariant
                n == evs@.len(),
                k <= n,
                s0.wf(),
                self.wf(),
                poll_steps(s0, *self, event_views(evs@).take(k as int)),
            decreases n - k,
        {
            let ghost s1 = *self;
            self.on_polled(&evs[k]);
            proof {
                let v = event_views(evs@);
                assert(v[k as int] == evs@[k as int]@);
                lemma_poll_steps_push(s0, s1, *self, v.take(k as int), v[k as int]);
                assert(v.take(k as int).push(v[k as int]) =~= v.take(k + 1));
            }
            k = k + 1;
        }
        proof {
            assert(event_views(evs@).take(n as int) =~= event_views(evs@));
        }
    }

    /// `on_polled_all` on the Budget API: within `c_polled()` per event.
    pub fn on_polled_all_b(&mut self, evs: &Vec<StreamEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= evs@.len() * c_polled(),
        ensures
            final(bud).asked() <= old(bud).asked() + evs@.len() * (6 * node_bytes::<()>()),
            final(self).wf(),
            poll_steps(*old(self), *final(self), event_views(evs@)),
            old(bud).n() - final(bud).n() <= evs@.len() * c_polled(),
    {
        let ghost s0 = *self;
        let ghost b0 = bud.n();
        proof {
            lemma_poll_steps_refl(s0);
            assert(event_views(evs@).take(0) =~= Seq::<SpecStreamEvent>::empty());
        }
        let n = evs.len();
        let mut k: usize = 0;
        while k < n
            invariant
                bud.asked() <= old(bud).asked() + k * (6 * node_bytes::<()>()),
                n == evs@.len(),
                k <= n,
                s0.wf(),
                self.wf(),
                poll_steps(s0, *self, event_views(evs@).take(k as int)),
                b0 == old(bud).n(),
                b0 - bud.n() <= k * c_polled(),
                b0 >= n * c_polled(),
            decreases n - k,
        {
            let ghost s1 = *self;
            proof {
                assert(bud.n() >= c_polled()) by (nonlinear_arith)
                    requires
                        b0 - bud.n() <= k * c_polled(),
                        b0 >= n * c_polled(),
                        k < n,
                ;
            }
            self.on_polled_b(&evs[k], Tracked(bud));
            proof {
                let v = event_views(evs@);
                assert(v[k as int] == evs@[k as int]@);
                lemma_poll_steps_push(s0, s1, *self, v.take(k as int), v[k as int]);
                assert(v.take(k as int).push(v[k as int]) =~= v.take(k + 1));
                assert(k * c_polled() + c_polled() == (k + 1) * c_polled()) by (nonlinear_arith);
                assert(k * (6 * node_bytes::<()>()) + 6 * node_bytes::<()>() == (k + 1) * (6 * node_bytes::<()>())) by (nonlinear_arith);
            }
            k = k + 1;
        }
        proof {
            assert(event_views(evs@).take(n as int) =~= event_views(evs@));
        }
    }
}

} // verus!
