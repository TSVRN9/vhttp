//! H34F-R15 (rule 7, EVCAP-R2b/R4): the connection's event queue is exactly the streams' pending events, so its length
//! has a proved bound. Each stream's receive events in the queue are its receiving part's queued ones (`recv_queued`:
//! at most two, delivery waits while one is queued), and each `StopSending` event is its stream's one fresh reset, a
//! peer bidirectional stream's pending on its receiving part (`stop_ev`), so `gc` keeps the entry until the
//! application took it. Hence at most three events per entry, and one per own unidirectional stream: `EV_CAP`.
use super::*;

verus! {

/// The most events the connection holds: three per entry (a `Data`, a `Reset`, a `StopSending`) and one per own
/// unidirectional stream's `StopSending` (EVCAP-R2b).
pub open spec fn ev_cap() -> nat {
    3 * max_entries() + MAX_OWN_UNI as nat
}

/// `ev_cap()`, exec: the connection reserves its event queue at this length once (rule 7).
pub const EV_CAP: usize = 612;

pub proof fn lemma_ev_cap()
    ensures
        EV_CAP as nat == ev_cap(),
{
    assert(EV_CAP as nat == ev_cap()) by (compute_only);
}

/// The queue `q` holds exactly the streams' pending events (opaque: the lemmas below read it).
#[verifier::opaque]
pub open spec fn ev_match(s: Streams, q: Seq<SpecStreamEvent>) -> bool {
    &&& forall|x: u64| #[trigger] rx_of(q, x) == recv_queued(s.rx_spec(x))
    &&& forall|x: u64| #[trigger] stop_count(q, x) <= 1
    &&& forall|x: u64| #[trigger] stop_count(q, x) == 1 ==> s.send_reset(x) && (x % 4 == 0 || x % 4 == 3)
    &&& forall|x: u64| x % 4 == 0 ==> (#[trigger] stop_count(q, x) == 1) == s.rx_spec(x).stop_ev
}

/// No event, nothing pending: the fresh streams' queue (`on_peer_params`).
pub proof fn lemma_ev_match_fresh(s: Streams)
    requires
        s.wf(),
        forall|x: u64| #[trigger] s.rx_trace(x) == Seq::<SpecRecvIn>::empty(),
        forall|x: u64| !#[trigger] s.send_reset(x),
    ensures
        ev_match(s, Seq::empty()),
{
    reveal(ev_match);
    let q = Seq::<SpecStreamEvent>::empty();
    assert forall|x: u64| #[trigger] rx_of(q, x) == recv_queued(s.rx_spec(x)) && !s.rx_spec(x).stop_ev by {
        assert(s.rx_trace(x) == Seq::<SpecRecvIn>::empty());
        assert(s.rx_spec(x) == recv_init(s.rx_window(x)));
        assert(recv_queued(s.rx_spec(x)) =~= Seq::<SpecStreamEvent>::empty());
    }
}

/// `skip` past a prefix of `h`: appending to `h` appends to its suffix.
proof fn lemma_skip_add(h: Seq<SpecStreamEvent>, r: Seq<SpecStreamEvent>, t: int)
    requires
        0 <= t <= h.len(),
    ensures
        (h + r).skip(t) == h.skip(t) + r,
{
    assert((h + r).skip(t) =~= h.skip(t) + r);
}

/// An op's step (`peer_step_by`: its pushed events `n` extend the streams' histories, nothing is taken, a `StopSending`
/// in `n` is one fresh reset) keeps the match with `n` appended.
pub proof fn lemma_ev_match_step(
    s0: Streams,
    s1: Streams,
    q: Seq<SpecStreamEvent>,
    n: Seq<SpecStreamEvent>,
    fin: Option<u64>,
    rst: Option<u64>,
)
    requires
        s0.wf(),
        ev_match(s0, q),
        peer_step_by(s0, s1, n, fin, rst),
    ensures
        ev_match(s1, q + n),
{
    reveal(ev_match);
    reveal(peer_step_by);
    let q1 = q + n;
    assert forall|x: u64| #[trigger] rx_of(q1, x) == recv_queued(s1.rx_spec(x)) by {
        lemma_rx_of_add(q, n, x);
        lemma_recv_inv(x, s0.rx_window(x), s0.rx_trace(x));
        lemma_skip_add(s0.rx_spec(x).events, rx_of(n, x), s0.rx_spec(x).taken as int);
    }
    assert forall|x: u64| #[trigger] stop_count(q1, x) <= 1 by {
        lemma_stop_count_add(q, n, x);
        assert(stop_count(n, x) <= 1);
        if stop_count(n, x) == 1 {
            assert(!s0.send_reset(x));
        }
    }
    assert forall|x: u64| #[trigger] stop_count(q1, x) == 1 implies s1.send_reset(x) && (x % 4 == 0 || x % 4 == 3) by {
        lemma_stop_count_add(q, n, x);
        assert(stop_count(n, x) <= 1);
        if stop_count(q, x) == 1 {
            assert(s0.send_reset(x));
        }
    }
    assert forall|x: u64| x % 4 == 0 implies (#[trigger] stop_count(q1, x) == 1) == s1.rx_spec(x).stop_ev by {
        lemma_stop_count_add(q, n, x);
        assert(stop_count(n, x) <= 1);
        if stop_count(n, x) == 1 {
            assert(!s0.send_reset(x));
        }
    }
}

/// A plain step is a `peer_step_by` with no FIN and no reset of the op's own.
pub proof fn lemma_ev_match_peer(s0: Streams, s1: Streams, q: Seq<SpecStreamEvent>, n: Seq<SpecStreamEvent>)
    requires
        s0.wf(),
        ev_match(s0, q),
        peer_step(s0, s1, n),
    ensures
        ev_match(s1, q + n),
{
    lemma_peer_step_by(s0, s1, n, None, None);
    lemma_ev_match_step(s0, s1, q, n, None, None);
}

/// `release_step` pushes nothing, takes nothing and keeps every pending `StopSending`.
pub proof fn lemma_ev_match_release(s0: Streams, s1: Streams, q: Seq<SpecStreamEvent>, id: u64)
    requires
        ev_match(s0, q),
        release_step(s0, s1, id),
    ensures
        ev_match(s1, q),
{
    reveal(ev_match);
}

/// The application took the queue's head (`poll_step`): the match holds of the rest.
pub proof fn lemma_ev_match_poll(s0: Streams, s1: Streams, q: Seq<SpecStreamEvent>)
    requires
        s0.wf(),
        ev_match(s0, q),
        q.len() > 0,
        poll_step(s0, s1, q[0]),
    ensures
        ev_match(s1, q.drop_first()),
{
    reveal(ev_match);
    let e = q[0];
    let r = q.drop_first();
    assert(q =~= seq![e] + r);
    assert forall|x: u64| #[trigger] rx_of(r, x) == recv_queued(s1.rx_spec(x)) by {
        lemma_rx_of_add(seq![e], r, x);
        lemma_rx_of_one(e, x);
        let h = s0.rx_spec(x);
        lemma_recv_inv(x, s0.rx_window(x), s0.rx_trace(x));
        if rx_event_id(e) == Some(x) {
            assert(rx_of(q, x).len() > 0);
            assert(recv_queued(h).len() > 0);
            assert(h.taken < h.events.len());
            assert(recv_queued(s1.rx_spec(x)) =~= recv_queued(h).drop_first());
            assert(rx_of(q, x) =~= seq![e] + rx_of(r, x));
            assert(rx_of(r, x) =~= rx_of(q, x).drop_first());
        } else {
            assert(rx_of(q, x) =~= rx_of(r, x));
        }
    }
    assert forall|x: u64| #[trigger] stop_count(r, x) <= 1 && (stop_count(r, x) == 1 ==> s1.send_reset(x) && (x % 4
        == 0 || x % 4 == 3)) && (x % 4 == 0 ==> ((stop_count(r, x) == 1) == s1.rx_spec(x).stop_ev)) by {
        lemma_stop_count_add(seq![e], r, x);
        lemma_stop_count_one(e, x);
        assert(stop_count(q, x) <= 1);
        if stop_count(q, x) == 1 {
            assert(s0.send_reset(x));
        }
    }
}

/// One event's receive events for `x`: itself, if it is one of `x`'s.
proof fn lemma_rx_of_one(e: SpecStreamEvent, x: u64)
    ensures
        rx_of(seq![e], x) == (if rx_event_id(e) == Some(x) {
            seq![e]
        } else {
            Seq::<SpecStreamEvent>::empty()
        }),
{
    let n = seq![e];
    assert(n.drop_last() =~= Seq::<SpecStreamEvent>::empty());
    assert(rx_of(Seq::<SpecStreamEvent>::empty(), x) =~= Seq::<SpecStreamEvent>::empty());
    assert(n.last() == e);
    assert(Seq::<SpecStreamEvent>::empty() + seq![e] =~= seq![e]);
    assert(Seq::<SpecStreamEvent>::empty() + Seq::<SpecStreamEvent>::empty() =~= Seq::<SpecStreamEvent>::empty());
}

// ---- The bound ----

/// The events of `q` naming stream `x`: its receive events and its `StopSending`.
spec fn ev_cnt(q: Seq<SpecStreamEvent>, x: u64) -> nat {
    rx_of(q, x).len() + stop_count(q, x)
}

/// `ev_cnt` summed over the ids `ids` (with repeats).
spec fn ev_tot(q: Seq<SpecStreamEvent>, ids: Seq<u64>) -> nat
    decreases ids.len(),
{
    if ids.len() == 0 {
        0
    } else {
        ev_tot(q, ids.drop_last()) + ev_cnt(q, ids.last())
    }
}

/// How often `x` is in `ids`.
spec fn occ(ids: Seq<u64>, x: u64) -> nat
    decreases ids.len(),
{
    if ids.len() == 0 {
        0
    } else {
        occ(ids.drop_last(), x) + if ids.last() == x {
            1nat
        } else {
            0nat
        }
    }
}

/// Every event names `x` once: as a receive event or as a `StopSending`.
proof fn lemma_cnt_push(q: Seq<SpecStreamEvent>, e: SpecStreamEvent, x: u64)
    ensures
        ev_cnt(q.push(e), x) == ev_cnt(q, x) + if ev_id(e) == x {
            1nat
        } else {
            0nat
        },
{
    assert(q.push(e).drop_last() =~= q);
    assert(q.push(e).last() == e);
}

proof fn lemma_tot_push(q: Seq<SpecStreamEvent>, e: SpecStreamEvent, ids: Seq<u64>)
    ensures
        ev_tot(q.push(e), ids) == ev_tot(q, ids) + occ(ids, ev_id(e)),
    decreases ids.len(),
{
    if ids.len() > 0 {
        lemma_tot_push(q, e, ids.drop_last());
        lemma_cnt_push(q, e, ids.last());
    }
}

proof fn lemma_occ_pos(ids: Seq<u64>, k: int)
    requires
        0 <= k < ids.len(),
    ensures
        occ(ids, ids[k]) >= 1,
    decreases ids.len(),
{
    if k < ids.len() - 1 {
        lemma_occ_pos(ids.drop_last(), k);
        assert(ids.drop_last()[k] == ids[k]);
    } else {
        assert(ids.last() == ids[k]);
    }
}

/// Each event names an id of `ids`: the queue is at most the events counted per id.
proof fn lemma_tot_ge(q: Seq<SpecStreamEvent>, ids: Seq<u64>)
    requires
        forall|k: int| 0 <= k < q.len() ==> ids.contains(ev_id(#[trigger] q[k])),
    ensures
        q.len() <= ev_tot(q, ids),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        let e = q.last();
        assert forall|k: int| 0 <= k < p.len() implies ids.contains(ev_id(#[trigger] p[k])) by {
            assert(p[k] == q[k]);
        }
        lemma_tot_ge(p, ids);
        assert(q =~= p.push(e));
        lemma_tot_push(p, e, ids);
        assert(ids.contains(ev_id(q[q.len() - 1])));
        let k = choose|k: int| 0 <= k < ids.len() && ids[k] == ev_id(e);
        lemma_occ_pos(ids, k);
    }
}

/// `ev_tot` is at most `b` per id.
proof fn lemma_tot_le(q: Seq<SpecStreamEvent>, ids: Seq<u64>, b: nat)
    requires
        forall|k: int| 0 <= k < ids.len() ==> ev_cnt(q, #[trigger] ids[k]) <= b,
    ensures
        ev_tot(q, ids) <= ids.len() * b,
    decreases ids.len(),
{
    if ids.len() > 0 {
        let p = ids.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies ev_cnt(q, #[trigger] p[k]) <= b by {
            assert(p[k] == ids[k]);
        }
        lemma_tot_le(q, p, b);
        assert(ids.last() == ids[ids.len() - 1]);
        assert(p.len() * b + b == ids.len() * b) by (nonlinear_arith)
            requires
                p.len() + 1 == ids.len(),
        ;
    }
}

proof fn lemma_tot_add(q: Seq<SpecStreamEvent>, a: Seq<u64>, b: Seq<u64>)
    ensures
        ev_tot(q, a + b) == ev_tot(q, a) + ev_tot(q, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_tot_add(q, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// The entries' ids.
spec fn entry_ids(a: Seq<Entry>) -> Seq<u64> {
    a.map_values(|e: Entry| e.id)
}

/// Our unidirectional streams' ids.
spec fn own_uni_ids() -> Seq<u64> {
    seq![3u64, 7u64, 11u64]
}

/// The bound: the queue holds at most three events per entry and one per own unidirectional stream.
pub proof fn lemma_ev_bound(s: Streams, q: Seq<SpecStreamEvent>)
    requires
        s.wf(),
        ev_match(s, q),
    ensures
        q.len() <= ev_cap(),
{
    reveal(ev_match);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s.entries@;
    let ea = entry_ids(a);
    let ou = own_uni_ids();
    let ids = ea + ou;
    s.ids.lemma_wf();
    s.lemma_rx_history();
    // Every event names an entry or an own unidirectional stream.
    assert forall|k: int| 0 <= k < q.len() implies ids.contains(ev_id(#[trigger] q[k])) by {
        lemma_ev_named(s, q, k);
    }
    lemma_tot_ge(q, ids);
    lemma_tot_add(q, ea, ou);
    assert forall|k: int| 0 <= k < ea.len() implies ev_cnt(q, #[trigger] ea[k]) <= 3 by {
        let x = ea[k];
        lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
    }
    // An own unidirectional stream has no receive history, so only its `StopSending` counts.
    assert forall|k: int| 0 <= k < ou.len() implies ev_cnt(q, #[trigger] ou[k]) <= 1 by {
        let x = ou[k];
        assert(x % 4 == 3);
        lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
        assert(s.rx_spec(x).events.len() == 0);
        assert(recv_queued(s.rx_spec(x)) =~= Seq::<SpecStreamEvent>::empty());
    }
    lemma_tot_le(q, ea, 3);
    lemma_tot_le(q, ou, 1);
    lemma_entries_bound(s);
    assert(MAX_OWN_UNI == 3) by (compute_only);
    assert(ea.len() * 3 <= max_entries() * 3) by (nonlinear_arith)
        requires
            ea.len() <= max_entries(),
    ;
}

/// The event at `k` names an entry or an own unidirectional stream.
proof fn lemma_ev_named(s: Streams, q: Seq<SpecStreamEvent>, k: int)
    requires
        s.wf(),
        ev_match(s, q),
        0 <= k < q.len(),
    ensures
        (entry_ids(s.entries@) + own_uni_ids()).contains(ev_id(q[k])),
{
    reveal(ev_match);
    let ea = entry_ids(s.entries@);
    let ou = own_uni_ids();
    let ids = ea + ou;
    let e = q[k];
    let x = ev_id(e);
    if rx_event_id(e) == Some(x) {
        lemma_rx_of_has(q, k, x);
        assert(rx_of(q, x) == recv_queued(s.rx_spec(x)));
        lemma_pending_entry(s, x);
    } else {
        assert(stop_id(e) == Some(x));
        lemma_stop_count_has(q, k, x);
        assert(stop_count(q, x) <= 1);
        assert(stop_count(q, x) == 1);
        if x % 4 == 0 {
            assert(s.rx_spec(x).stop_ev);
            lemma_pending_entry(s, x);
        } else {
            assert(s.send_reset(x) && x % 4 == 3);
            lemma_own_uni_id(s, x);
            assert(ou[(x / 4) as int] == x);
            assert(ids[ea.len() + x / 4] == x);
            return;
        }
    }
    let j = choose|j: int| 0 <= j < ea.len() && ea[j] == x;
    assert(ids[j] == x);
}

/// A reset own unidirectional stream is one of the three (`MAX_OWN_UNI`).
proof fn lemma_own_uni_id(s: Streams, x: u64)
    requires
        s.wf(),
        s.send_reset(x),
        x % 4 == 3,
    ensures
        x == 3 || x == 7 || x == 11,
        x / 4 < 3,
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    s.ids.lemma_wf();
    assert(s.resets@.contains_key(x));
    assert(created(s.ids, x));
    assert(MAX_OWN_UNI == 3) by (compute_only);
}

/// A receive event of `x` at `k` makes `x`'s receive events non-empty.
proof fn lemma_rx_of_has(q: Seq<SpecStreamEvent>, k: int, x: u64)
    requires
        0 <= k < q.len(),
        rx_event_id(q[k]) == Some(x),
    ensures
        rx_of(q, x).len() > 0,
    decreases q.len(),
{
    if k < q.len() - 1 {
        lemma_rx_of_has(q.drop_last(), k, x);
    }
}

/// A `StopSending` of `x` at `k` counts.
proof fn lemma_stop_count_has(q: Seq<SpecStreamEvent>, k: int, x: u64)
    requires
        0 <= k < q.len(),
        stop_id(q[k]) == Some(x),
    ensures
        stop_count(q, x) > 0,
    decreases q.len(),
{
    if k < q.len() - 1 {
        lemma_stop_count_has(q.drop_last(), k, x);
    }
}

/// A stream with an event queued or a `StopSending` pending has an entry: a removed one has neither (`removed_ok`),
/// an unopened one no history.
proof fn lemma_pending_entry(s: Streams, x: u64)
    requires
        s.wf(),
        recv_queued(s.rx_spec(x)).len() > 0 || s.rx_spec(x).stop_ev,
    ensures
        entry_ids(s.entries@).contains(x),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
    if !s.rtr@.contains_key(x) {
        assert(s.rx_trace(x) == Seq::<SpecRecvIn>::empty());
        assert(recv_queued(s.rx_spec(x)) =~= Seq::<SpecStreamEvent>::empty());
    }
    assert(s.rtr@.contains_key(x));
    assert(!s.removed@.contains(x));
    let a = s.entries@;
    assert(has_id(a, x));
    let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).id == x;
    assert(entry_ids(a)[k] == x);
}

// ---- T7 (CONN-MEM): the queued payloads' bytes ----

/// A `Data` event's payload length; 0 for the others.
pub open spec fn ev_dlen(e: SpecStreamEvent) -> nat {
    match e {
        SpecStreamEvent::Data { data, .. } => data.len(),
        _ => 0,
    }
}

/// The payload bytes the events of `q` hold.
pub open spec fn sev_bytes(q: Seq<SpecStreamEvent>) -> nat
    decreases q.len(),
{
    if q.len() == 0 {
        0
    } else {
        sev_bytes(q.drop_last()) + ev_dlen(q.last())
    }
}

/// T7: the bytes the queue's `Data` payloads hold (each a `Vec<u8>` of its view's length).
pub open spec fn ev_bytes(q: Seq<StreamEvent>) -> nat {
    sev_bytes(event_views(q))
}

/// The most payload bytes the event queue holds: the connection window `local_tp_ok` allows (`LOCAL_MAX_DATA`), as the
/// queued bytes still hold their credit (H34F-R15).
pub const EV_DATA_CAP: usize = 0x10_0000;

/// What h3 is fed for held events (`h3s_events_load`): one unit each and their payload bytes (N4).
pub proof fn lemma_events_load_eq(q: Seq<SpecStreamEvent>)
    ensures
        crate::streams::h3s_events_load(q) == q.len() + sev_bytes(q),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_events_load_eq(q.drop_last());
    }
}

/// `data_of`'s length is the payloads' bytes.
pub proof fn lemma_data_of_len(q: Seq<SpecStreamEvent>)
    ensures
        data_of(q).len() == sev_bytes(q),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_data_of_len(q.drop_last());
    }
}

proof fn lemma_sev_push(q: Seq<SpecStreamEvent>, e: SpecStreamEvent)
    ensures
        sev_bytes(q.push(e)) == sev_bytes(q) + ev_dlen(e),
{
    assert(q.push(e).drop_last() =~= q);
}

/// `x`'s receive events' payload bytes.
spec fn dl(q: Seq<SpecStreamEvent>, x: u64) -> nat {
    sev_bytes(rx_of(q, x))
}

/// `dl` summed over the ids `ids` (with repeats).
spec fn wtot(q: Seq<SpecStreamEvent>, ids: Seq<u64>) -> nat
    decreases ids.len(),
{
    if ids.len() == 0 {
        0
    } else {
        wtot(q, ids.drop_last()) + dl(q, ids.last())
    }
}

proof fn lemma_dl_push(q: Seq<SpecStreamEvent>, e: SpecStreamEvent, x: u64)
    ensures
        dl(q.push(e), x) == dl(q, x) + if rx_event_id(e) == Some(x) {
            ev_dlen(e)
        } else {
            0nat
        },
{
    let p = q.push(e);
    assert(p.drop_last() =~= q);
    assert(p.last() == e);
    if rx_event_id(e) == Some(x) {
        assert(rx_of(p, x) == rx_of(q, x).push(e));
        lemma_sev_push(rx_of(q, x), e);
    } else {
        assert(rx_of(p, x) =~= rx_of(q, x));
    }
}

proof fn lemma_wtot_push(q: Seq<SpecStreamEvent>, e: SpecStreamEvent, ids: Seq<u64>)
    ensures
        wtot(q.push(e), ids) == wtot(q, ids) + match rx_event_id(e) {
            Some(x) => occ(ids, x) * ev_dlen(e),
            None => 0,
        },
    decreases ids.len(),
{
    let p = q.push(e);
    if ids.len() > 0 {
        let d = ids.drop_last();
        lemma_wtot_push(q, e, d);
        lemma_dl_push(q, e, ids.last());
        assert(wtot(p, ids) == wtot(p, d) + dl(p, ids.last()));
        assert(wtot(q, ids) == wtot(q, d) + dl(q, ids.last()));
        if let Some(x) = rx_event_id(e) {
            assert(occ(ids, x) * ev_dlen(e) == occ(d, x) * ev_dlen(e) + if ids.last() == x {
                ev_dlen(e)
            } else {
                0nat
            }) by (nonlinear_arith)
                requires
                    occ(ids, x) == occ(d, x) + if ids.last() == x {
                        1nat
                    } else {
                        0nat
                    },
            ;
        }
    } else if let Some(x) = rx_event_id(e) {
        assert(occ(ids, x) == 0);
        assert(occ(ids, x) * ev_dlen(e) == 0) by (nonlinear_arith)
            requires
                occ(ids, x) == 0,
        ;
    }
}

/// Each `Data` event names an id of `ids`: the payloads are at most those counted per id.
proof fn lemma_wtot_ge(q: Seq<SpecStreamEvent>, ids: Seq<u64>)
    requires
        forall|k: int| 0 <= k < q.len() ==> ids.contains(ev_id(#[trigger] q[k])),
    ensures
        sev_bytes(q) <= wtot(q, ids),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        let e = q.last();
        assert forall|k: int| 0 <= k < p.len() implies ids.contains(ev_id(#[trigger] p[k])) by {
            assert(p[k] == q[k]);
        }
        lemma_wtot_ge(p, ids);
        assert(q =~= p.push(e));
        lemma_wtot_push(p, e, ids);
        if ev_dlen(e) > 0 {
            assert(rx_event_id(e) == Some(ev_id(e)));
            assert(ids.contains(ev_id(q[q.len() - 1])));
            let k = choose|k: int| 0 <= k < ids.len() && ids[k] == ev_id(e);
            lemma_occ_pos(ids, k);
            assert(occ(ids, ev_id(e)) * ev_dlen(e) >= ev_dlen(e)) by (nonlinear_arith)
                requires
                    occ(ids, ev_id(e)) >= 1,
            ;
        }
    }
}

proof fn lemma_wtot_add(q: Seq<SpecStreamEvent>, a: Seq<u64>, b: Seq<u64>)
    ensures
        wtot(q, a + b) == wtot(q, a) + wtot(q, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_wtot_add(q, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// `unpolled` summed over the ids `ids`.
spec fn uns(s: Streams, ids: Seq<u64>) -> nat
    decreases ids.len(),
{
    if ids.len() == 0 {
        0
    } else {
        uns(s, ids.drop_last()) + unpolled(s.rx_spec(ids.last()))
    }
}

/// Matched, each id's receive events are its queued ones: their payloads are its `unpolled`.
proof fn lemma_wtot_uns(s: Streams, q: Seq<SpecStreamEvent>, ids: Seq<u64>)
    requires
        ev_match(s, q),
    ensures
        wtot(q, ids) == uns(s, ids),
    decreases ids.len(),
{
    if ids.len() > 0 {
        lemma_wtot_uns(s, q, ids.drop_last());
        reveal(ev_match);
        let x = ids.last();
        assert(rx_of(q, x) == recv_queued(s.rx_spec(x)));
        lemma_data_of_len(recv_queued(s.rx_spec(x)));
    }
}

/// The entries' `unpolled`: `sum(a, 12)`.
proof fn lemma_uns_entries(s: Streams, a: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < a.len() ==> val(#[trigger] a[k], 12) == unpolled(s.rx_spec(a[k].id)) as int,
    ensures
        uns(s, entry_ids(a)) == sum(a, 12),
    decreases a.len(),
{
    if a.len() > 0 {
        let p = a.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies val(#[trigger] p[k], 12) == unpolled(s.rx_spec(p[k].id)) as int by {
            assert(p[k] == a[k]);
        }
        lemma_uns_entries(s, p);
        assert(entry_ids(a).drop_last() =~= entry_ids(p));
        assert(entry_ids(a).last() == a.last().id);
        assert(a.last() == a[a.len() - 1]);
    }
}

/// An entry's `unpolled` is its stream's: its receiving part's, or 0 for one of ours (no receive history, E4).
proof fn lemma_val12(s: Streams, k: int)
    requires
        s.wf(),
        0 <= k < s.entries@.len(),
    ensures
        val(s.entries@[k], 12) == unpolled(s.rx_spec(s.entries@[k].id)) as int,
{
    lemma_send_pre(s, k);
    s.lemma_wf();
    let e = s.entries@[k];
    if let Some(r) = e.recv {
        reveal(wf_limits);
        assert(s.rx_trace(e.id) == r.trace());
        assert(s.rx_spec(e.id) == r.rfc());
    } else {
        assert(e.id % 4 == 3);
        assert(s.rx_trace(e.id) == Seq::<SpecRecvIn>::empty());
        lemma_recv_inv(e.id, s.rx_window(e.id), s.rx_trace(e.id));
        assert(s.rx_spec(e.id).events.len() == 0);
        assert(recv_queued(s.rx_spec(e.id)) =~= Seq::<SpecStreamEvent>::empty());
    }
}

/// An own unidirectional stream has no receive history: nothing unpolled.
proof fn lemma_uns_own(s: Streams, ids: Seq<u64>)
    requires
        s.wf(),
        forall|k: int| 0 <= k < ids.len() ==> (#[trigger] ids[k]) % 4 == 3,
    ensures
        uns(s, ids) == 0,
    decreases ids.len(),
{
    if ids.len() > 0 {
        let p = ids.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies (#[trigger] p[k]) % 4 == 3 by {
            assert(p[k] == ids[k]);
        }
        lemma_uns_own(s, p);
        let x = ids.last();
        assert(x == ids[ids.len() - 1]);
        s.lemma_wf();
        assert(s.rx_trace(x) == Seq::<SpecRecvIn>::empty());
        lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
        assert(s.rx_spec(x).events.len() == 0);
        assert(recv_queued(s.rx_spec(x)) =~= Seq::<SpecStreamEvent>::empty());
    }
}

/// T7: matched, the queue's payloads are the streams' unpolled bytes, so within the connection window.
pub proof fn lemma_ev_bytes_match(s: Streams, q: Seq<SpecStreamEvent>)
    requires
        s.wf(),
        ev_match(s, q),
    ensures
        sev_bytes(q) <= EV_DATA_CAP as nat,
{
    let a = s.entries@;
    let ea = entry_ids(a);
    let ou = own_uni_ids();
    assert forall|k: int| 0 <= k < q.len() implies (ea + ou).contains(ev_id(#[trigger] q[k])) by {
        lemma_ev_named(s, q, k);
    }
    lemma_wtot_ge(q, ea + ou);
    lemma_wtot_add(q, ea, ou);
    lemma_wtot_uns(s, q, ea);
    lemma_wtot_uns(s, q, ou);
    assert forall|k: int| 0 <= k < a.len() implies val(#[trigger] a[k], 12) == unpolled(s.rx_spec(a[k].id)) as int by {
        lemma_val12(s, k);
    }
    lemma_uns_entries(s, a);
    assert forall|k: int| 0 <= k < ou.len() implies (#[trigger] ou[k]) % 4 == 3 by {}
    lemma_uns_own(s, ou);
    s.lemma_wf();
    s.conn_recv_spec().lemma_wf();
    reveal(wf_limits);
}

} // verus!
