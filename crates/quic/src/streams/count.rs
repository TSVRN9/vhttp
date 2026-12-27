//! QS-4 (ruling L-H3S-R3): the transport's half of h3's stream-count fact (ruling G1), per peer stream type.
//!
//! - (a) `lemma_peer_room`: the peer streams the peer has open, or may still open under the MAX_STREAMS we sent, number
//!   at most our `initial_max_streams_*` (RFC 9000 §4.6), so at most `MAX_LOCAL_STREAMS` (= h3's
//!   `H3_MAX_PEER_STREAMS`).
//! - (b) `peer_step`, the relation every `&mut` Streams op ensures: each op's pushed events extend exactly the per-stream
//!   receive histories (`rx_spec(x).events`, RFC 9000 §3.2), a removed stream's receiving part is terminal, so its
//!   terminal event (FIN data or Reset) is in its history, which is what was pushed to the caller's event queue.
//!   Every pushed receive event names a stream under the peer limit at the op's start.
//!
//! RFC 9114 §6.2 / §7.2.4.2: h3 keeps per-stream state only for streams the transport lets the peer open; the glue
//! (H3-4) proves h3's tracked set within `peer_room` at each call from these two facts.
use super::*;

verus! {

broadcast use {crate::streams::hist::lemma_tops_self, crate::streams::hist::lemma_tops_steps};

/// The low bits of a peer-initiated stream ID of this type (RFC 9000 §2.1): client bidirectional 0, unidirectional 2.
pub open spec fn peer_bits(bidi: bool) -> u64 {
    if bidi {
        0
    } else {
        2
    }
}

/// The stream a receive event (Data, Reset) reports on; a StopSending event reports on our sending part.
pub open spec fn rx_event_id(e: SpecStreamEvent) -> Option<u64> {
    match e {
        SpecStreamEvent::Data { id, .. } => Some(id),
        SpecStreamEvent::Reset { id, .. } => Some(id),
        SpecStreamEvent::StopSending { .. } => None,
    }
}

/// Stream `x`'s receive events in `n`, in order.
pub open spec fn rx_of(n: Seq<SpecStreamEvent>, x: u64) -> Seq<SpecStreamEvent>
    decreases n.len(),
{
    if n.len() == 0 {
        Seq::empty()
    } else {
        rx_of(n.drop_last(), x) + if rx_event_id(n.last()) == Some(x) {
            seq![n.last()]
        } else {
            Seq::<SpecStreamEvent>::empty()
        }
    }
}

/// A pushed event: a receive event names a peer stream under the limit we sent (`s0`'s, the op's start: RFC 9000 §4.6).
pub open spec fn push_ok(s0: Streams, e: SpecStreamEvent) -> bool {
    match rx_event_id(e) {
        Some(x) => (x % 4 == 0 || x % 4 == 2) && x / 4 < s0.peer_limit(x % 4 == 0),
        None => true,
    }
}

/// QS-4b: the stream a `StopSending` event names (our sending part, which the peer's STOP_SENDING reset, RFC 9000 §3.5).
pub open spec fn stop_id(e: SpecStreamEvent) -> Option<u64> {
    match e {
        SpecStreamEvent::StopSending { id, .. } => Some(id),
        _ => None,
    }
}

/// QS-4b: `n` holds a `StopSending` event for stream `x`.
pub open spec fn stop_in(n: Seq<SpecStreamEvent>, x: u64) -> bool {
    exists|k: int| 0 <= k < n.len() && stop_id(#[trigger] n[k]) == Some(x)
}

/// EVCAP-R2b: the `StopSending` events for stream `x` in `n`.
pub open spec fn stop_count(n: Seq<SpecStreamEvent>, x: u64) -> nat
    decreases n.len(),
{
    if n.len() == 0 {
        0
    } else {
        stop_count(n.drop_last(), x) + if stop_id(n.last()) == Some(x) {
            1nat
        } else {
            0nat
        }
    }
}

/// EVCAP-R2b: a `StopSending` event in `n` is the one fresh reset of a sending part (RFC 9000 §3.5: the peer's
/// STOP_SENDING resets it once), on a stream with a sending part (a peer bidirectional or one of our unidirectional
/// streams).
pub open spec fn stop_fresh(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>) -> bool {
    forall|x: u64| #[trigger]
        stop_count(n, x) <= 1 && (stop_count(n, x) == 1 ==> !s0.send_reset(x) && s1.send_reset(x) && (x % 4 == 0
            || x % 4 == 3))
}

/// QS-4's receive-side step: one Streams op from `s0` to `s1` that pushed `n` (the views of the events it appended).
/// - Each stream's receive history grows by exactly its events in `n` (so each pushed receive event is its stream's
///   next RFC 9000 §3.2 event, and a stream whose receiving part became terminal had its terminal event in `n`).
/// - Removal is permanent, and a removed stream's receiving part is terminal: it leaves the open set only after its
///   terminal event was pushed, in this op or an earlier one.
/// - Every receive event in `n` names a peer stream under `s0`'s limit.
/// - The peer limits never fall (RFC 9000 §4.6: MAX_STREAMS only raises them), so a stream under `s0`'s limit stays
///   under it.
pub open spec fn peer_rx(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>) -> bool {
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x)
    // H34F-R15: only `poll_stream_events` takes events (`poll_step`).
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).taken == s0.rx_spec(x).taken
    // EVCAP-R2b: a peer bidirectional stream's `StopSending` event in `n` is queued on its receiving part.
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev || (x % 4 == 0 && stop_count(n, x)
        == 1))
    &&& forall|x: u64| #[trigger] s1.is_released(x) == s0.is_released(x)
    &&& forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> s1.rx_ended(x)
    &&& forall|k: int| 0 <= k < n.len() ==> #[trigger] push_ok(s0, n[k])
    &&& forall|b: bool| #[trigger] s1.peer_limit(b) >= s0.peer_limit(b)
    // Nor does the limit the peer gives our own streams (RFC 9000 §19.11).
    &&& s1.ids_spec().local_uni_limit_spec() >= s0.ids_spec().local_uni_limit_spec()
}

/// QS-4b's send-side step, the history of how each sending part ended (RFC 9000 §3.1), with its cause:
/// - our FIN (`fin_sent`): only the op's own FIN, `fin` (`write` with `fin`);
/// - a reset (`send_reset`): only the op's own reset, `rst` (`reset`), or the peer's STOP_SENDING, whose `StopSending`
///   event is in `n` (RFC 9000 §3.5);
/// - both records are permanent, and a removed peer bidirectional stream's send side ended through one of them (RFC
///   9000 §3.1: "Data Recvd" and "Reset Recvd" follow the FIN or a reset). The cause is recorded in the transport; h3
///   may not see it (a STOP_SENDING can open a stream h3 does not know yet, RCA h3s-contract-gaps §1). What bounds h3's
///   table is H34-R1: a peer stream leaves the open set only after the application releases it (`release_step`).
pub open spec fn send_step(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>, fin: Option<u64>, rst: Option<u64>) -> bool {
    &&& forall|x: u64| #[trigger] s0.fin_sent(x) ==> s1.fin_sent(x)
    &&& forall|x: u64| #[trigger] s1.fin_sent(x) ==> s0.fin_sent(x) || fin == Some(x)
    &&& forall|x: u64| #[trigger] s0.send_reset(x) ==> s1.send_reset(x)
    &&& forall|x: u64| #[trigger] s1.send_reset(x) ==> s0.send_reset(x) || rst == Some(x) || stop_in(n, x)
    &&& forall|x: u64| #[trigger] s1.reset_ours(x) ==> s0.reset_ours(x) || rst == Some(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> (x % 4 == 0 ==> s1.send_ended(x))
    &&& stop_fresh(s0, s1, n)
    // §4.1: no byte sent is forgotten, removed streams' included.
    &&& ends_up(s0, s1)
}

/// QS-4's step relation, with QS-4b's send side: one Streams op from `s0` to `s1` that pushed `n`, ending no sending
/// part of its own (every op but `write` and `reset`, `peer_app`).
#[verifier::opaque]
pub open spec fn peer_step(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>) -> bool {
    peer_rx(s0, s1, n) && send_step(s0, s1, n, None, None)
}

/// `peer_step` for an op that may end stream `fin`'s sending part with our FIN, or stream `rst`'s with our reset.
#[verifier::opaque]
pub open spec fn peer_step_by(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>, fin: Option<u64>, rst: Option<u64>) -> bool {
    peer_rx(s0, s1, n) && send_step(s0, s1, n, fin, rst)
}

/// H34-R1's step (`Streams::release`): the application let go of peer stream `id`. Nothing is pushed and no receive
/// history changes; no peer limit moves; only `id` joins the released set, and only while it is an open peer stream; a
/// removal is permanent and only `id` can be newly removed (its credit returns once both parts are terminal), after
/// the receiving part's terminal event; no sending part ends, and the delivery and sending measures do not rise.
pub open spec fn release_step(s0: Streams, s1: Streams, id: u64) -> bool {
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).taken == s0.rx_spec(x).taken
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).stop_ev == s0.rx_spec(x).stop_ev
    &&& forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> s1.rx_ended(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> s0.is_removed(x) || x == id
    &&& forall|x: u64| #[trigger] s1.is_released(x) == (s0.is_released(x) || (x == id && (id % 4 == 0 || id % 4 == 2)
        && s0.rx_live(id)))
    &&& rx_judges_kept(s0, s1)
    &&& local_uni_kept(s0, s1)
    &&& send_step(s0, s1, Seq::<SpecStreamEvent>::empty(), None, None)
    &&& peer_limits_kept(s0, s1)
    &&& inits_kept(s0, s1)
    &&& grants_kept(s0, s1)
    &&& tx_kept_but(s0, s1, None)
    // ruling RSF-R2: no stream's RESET_STREAM or STOP_SENDING pending moves (a part owing a frame is not removed).
    &&& forall|x: u64| #[trigger] s1.reset_pending(x) == s0.reset_pending(x)
    &&& forall|x: u64| #[trigger] s1.stop_pending(x) == s0.stop_pending(x)
    &&& s1.failed_spec() == s0.failed_spec()
    &&& s1.measure() <= s0.measure()
    &&& hist_quiet(s0, s1)
    &&& told_same(s0, s1)
}

/// `release`'s whole step from its pieces: the flag step and `gc`, composed (`release.rs`).
pub(super) proof fn lemma_release_post(s0: Streams, s2: Streams, id: u64)
    requires
        s0.wf(),
        s2.wf(),
        qs4_rx_kept(s0, s2),
        tidy_kept(s0, s2),
        told_same(s0, s2),
        local_uni_kept(s0, s2),
        grants_kept(s0, s2),
        s2.fins == s0.fins,
        s2.resets == s0.resets,
        s2.failed == s0.failed,
        s2.measure() <= s0.measure(),
        forall|j: u64| #[trigger] s2.rx_trace(j) == s0.rx_trace(j),
        tx_kept_but(s0, s2, None),
        forall|j: u64| #[trigger] s2.reset_pending(j) == s0.reset_pending(j),
        forall|j: u64| #[trigger] s2.stop_pending(j) == s0.stop_pending(j),
        forall|j: u64| #[trigger] s2.is_removed(j) == (s0.is_removed(j) || (j == id && s2.is_removed(id))),
        forall|x: u64| #[trigger] s2.is_released(x) == (s0.is_released(x) || (x == id && (id % 4 == 0 || id % 4
            == 2) && s0.rx_live(id))),
    ensures
        release_step(s0, s2, id),
{
    lemma_rx_same(s0, s2);
    s2.lemma_rx_history();
    s2.lemma_tx_history();
    lemma_turn_same(s0, s2);
    lemma_hist_same(s0, s2, ISet::empty());
    assert forall|x: u64| #[trigger] s2.rx_spec(x).events == s0.rx_spec(x).events by {}
    assert forall|x: u64| #[trigger] s0.fin_sent(x) implies s2.fin_sent(x) by {}
    assert forall|x: u64| #[trigger] s0.send_reset(x) implies s2.send_reset(x) by {}
}

/// `release` that finds nothing to release: no change, a step.
pub(super) proof fn lemma_release_noop(s: Streams, id: u64)
    requires
        s.wf(),
        (id % 4 == 0 || id % 4 == 2) && s.rx_live(id) ==> s.is_released(id),
    ensures
        release_step(s, s, id),
{
    lemma_tidy_refl(s);
    s.lemma_rx_history();
    s.lemma_tx_history();
    lemma_turn_refl(s);
    lemma_hist_same(s, s, ISet::empty());
}

/// Both peer limits and the connection's data limit as in `s0` (every op but `poll_frames`, which commits a MAX_STREAMS
/// and a MAX_DATA).
pub open spec fn peer_limits_kept(s0: Streams, s1: Streams) -> bool {
    &&& s1.peer_limit(true) == s0.peer_limit(true)
    &&& s1.peer_limit(false) == s0.peer_limit(false)
    // §4.1: nor does the MAX_DATA enforced move, so it is the one sent (`credits_sent`).
    &&& s1.conn_recv_spec().limit_spec() == s0.conn_recv_spec().limit_spec()
    // §4.6: no stream that is over stays behind.
    &&& tidy_kept(s0, s1)
}

/// What every internal `&mut` fn on the frame, delivery, ACK and application paths keeps, for `peer_step`: the receive
/// windows (`rx_spec`'s), the peer limits and the FIN records (QS-4b; `write_at`/`write_new` alone add one).
pub(super) open spec fn qs4_kept(s0: Streams, s1: Streams) -> bool {
    qs4_rest(s0, s1) && told_same(s0, s1)
}

/// `qs4_kept` but for what was told: a loss or an acknowledgement moves that.
pub(super) open spec fn qs4_rest(s0: Streams, s1: Streams) -> bool {
    &&& local_uni_kept(s0, s1)
    &&& qs4_rx_kept(s0, s1)
    &&& s1.fins == s0.fins
    &&& s1.released == s0.released
}

/// The streams of ours created (§19.4 to §19.13: a frame for one not created is an error): every op but `open_uni`
/// keeps them.
pub open spec fn local_uni_kept(s0: Streams, s1: Streams) -> bool {
    s1.ids_spec().local_uni_spec().used_spec() == s0.ids_spec().local_uni_spec().used_spec()
}

/// None of ours created is lost.
pub open spec fn local_uni_grew(s0: Streams, s1: Streams) -> bool {
    s0.ids_spec().local_uni_spec().used_spec() <= s1.ids_spec().local_uni_spec().used_spec()
}

/// What a received frame is judged by stands: the limits enforced, what each stream received, and the streams of ours
/// created, of which a `write` may add one; and what we may send is held to: the client's credit and the bytes sent
/// (`grants_kept`). Every op but a received frame and `poll_frames`.
pub open spec fn judges_kept(s0: Streams, s1: Streams) -> bool {
    peer_limits_kept(s0, s1) && rx_judges_kept(s0, s1) && local_uni_grew(s0, s1) && grants_kept(s0, s1) && got_kept(s0, s1)
}

/// What a receiving part's frames are judged by (§4.1, §4.5): its largest offset, final size and limit.
pub open spec fn rx_judges_same(a: SpecRecv, b: SpecRecv) -> bool {
    b.high == a.high && b.final_size == a.final_size && b.limit == a.limit && stop_stays(a, b)
}

/// A stream we stopped stays stopped, by the same STOP_SENDING, and one that is here whole, or was reset, stays so.
pub open spec fn stop_stays(a: SpecRecv, b: SpecRecv) -> bool {
    &&& a.stop is Some ==> b.stop == a.stop
    &&& all_here(a) ==> all_here(b)
}

/// The client reset the stream, or all it sent there came (RFC 9000 §3.2: "Data Recvd", "Data Read", "Reset Read").
pub open spec fn all_here(r: SpecRecv) -> bool {
    !(r.state is Recv) && !(r.state is SizeKnown)
}

/// No stream received anything and no stream's limit moved: every op but a received frame and `poll_frames`.
pub open spec fn rx_judges_kept(s0: Streams, s1: Streams) -> bool {
    forall|x: u64| rx_judges_same(s0.rx_spec(x), #[trigger] s1.rx_spec(x))
}

/// QS-4b (QS4-R3): our advertised `initial_max_streams_*` (the MAX_STREAMS windows) unchanged, the peer's limit for our
/// own streams not lowered. Every op keeps them;
/// the connection's `wf` ties them to its transport parameters.
pub open spec fn inits_kept(s0: Streams, s1: Streams) -> bool {
    &&& s1.init_max_streams(true) == s0.init_max_streams(true)
    &&& s1.init_max_streams(false) == s0.init_max_streams(false)
    // RFC 9000 §19.11: a MAX_STREAMS that does not raise the peer's limit is ignored, so our own streams' never falls.
    &&& s1.ids_spec().local_uni_limit_spec() >= s0.ids_spec().local_uni_limit_spec()
    // T4: the initial stream windows we advertised (§4.1), which a stream's limit starts from.
    &&& forall|j: u64| #[trigger] s1.rx_window(j) == s0.rx_window(j)
}

/// `qs4_kept` but the FIN records.
pub(super) open spec fn qs4_rx_kept(s0: Streams, s1: Streams) -> bool {
    qs4_rx_part(s0, s1) && line_kept(s0.q@, s1.q@)
}

/// `qs4_kept` of a delivery, which serves the head of the queue and puts it behind.
pub(super) open spec fn qs4_head_kept(s0: Streams, s1: Streams) -> bool {
    &&& local_uni_kept(s0, s1)
    &&& qs4_rx_part(s0, s1)
    &&& s1.fins == s0.fins
    &&& s1.released == s0.released
}

/// `qs4_rx_kept` but the queue.
pub(super) open spec fn qs4_rx_part(s0: Streams, s1: Streams) -> bool {
    &&& inits_kept(s0, s1)
    &&& s1.rx_bidi == s0.rx_bidi
    &&& s1.rx_uni == s0.rx_uni
    &&& s1.ids.peer_limit_spec(true) == s0.ids.peer_limit_spec(true)
    &&& s1.ids.peer_limit_spec(false) == s0.ids.peer_limit_spec(false)
    &&& s1.conn_recv.limit_spec() == s0.conn_recv.limit_spec()
    &&& tops_kept(s0, s1)
}

/// QS-4b: an op that ends no sending part itself: the FIN records unchanged, the reset records grown only by a
/// `StopSending` in `n`, the peer limits not lowered.
pub open spec fn send_kept(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>) -> bool {
    &&& forall|x: u64| #[trigger] s1.fin_sent(x) == s0.fin_sent(x)
    &&& forall|x: u64| #[trigger] s0.send_reset(x) ==> s1.send_reset(x)
    &&& forall|x: u64| #[trigger] s1.send_reset(x) ==> s0.send_reset(x) || stop_in(n, x)
    &&& forall|x: u64| #[trigger] s1.reset_ours(x) ==> s0.reset_ours(x)
    &&& forall|b: bool| #[trigger] s1.peer_limit(b) >= s0.peer_limit(b)
    &&& s1.ids_spec().local_uni_limit_spec() >= s0.ids_spec().local_uni_limit_spec()
    &&& ends_up(s0, s1)
}

impl Streams {
    /// Stream `x`'s receiving part is terminal (RFC 9000 §3.2 "Data Read" or "Reset Read"): its history ends with its
    /// terminal event (`lemma_rx_history`).
    pub open spec fn rx_ended(&self, x: u64) -> bool {
        terminal(self.rx_spec(x).state)
    }

    /// The MAX_STREAMS value we sent for this type, which `stream_id.rs` enforces (RFC 9000 §4.6).
    pub open spec fn peer_limit(&self, b: bool) -> u64 {
        self.ids_spec().peer_limit_spec(b)
    }

    /// The peer streams of this type the peer has open or may still open: IDs under the limit we sent, not removed
    /// (`lemma_peer_room` gives its members).
    pub closed spec fn peer_room(&self, b: bool) -> Set<u64> {
        kset(peer_bits(b), self.ids.peer_limit_spec(b) as nat).difference(self.removed@)
    }

    /// The open peer streams of this type: opened, not removed (`rx_live`).
    pub closed spec fn peer_open(&self, b: bool) -> Set<u64> {
        kset(peer_bits(b), self.ids.peer_opened_spec(b) as nat).difference(self.removed@)
    }

    /// QS-4b (QS4-R3): the limits `on_peer_stream` enforces are never below the windows, our advertised
    /// `initial_max_streams_*` (RFC 9000 §4.6: a MAX_STREAMS only raises them).
    pub proof fn lemma_limit_floor(&self)
        requires
            self.wf(),
        ensures
            forall|b: bool| #[trigger] self.peer_limit(b) >= self.init_max_streams(b),
    {
        reveal(wf_limits);
        self.ids.lemma_wf();
    }

    /// (a): the open peer streams of each type are within the room, and the room within our `initial_max_streams_*`
    /// (RFC 9000 §4.6: MAX_STREAMS credit is returned only as streams are removed, `peer_side_ok`).
    pub proof fn lemma_peer_room(&self)
        requires
            self.wf(),
        ensures
            forall|b: bool|
                {
                    &&& #[trigger] self.peer_room(b).len() <= self.init_max_streams(b) <= local_streams_max(b)
                    &&& self.peer_open(b).subset_of(self.peer_room(b))
                    &&& self.peer_open(b).len() <= self.peer_room(b).len()
                },
            forall|b: bool, x: u64| #[trigger] self.peer_room(b).contains(x) <==> (x % 4 == peer_bits(b) && x / 4
                < self.peer_limit(b) && !self.is_removed(x)),
            forall|b: bool, x: u64| #[trigger] self.peer_open(b).contains(x) <==> (x % 4 == peer_bits(b)
                && self.rx_live(x)),
    {
        assert forall|b: bool|
            {
                &&& #[trigger] self.peer_room(b).len() <= self.init_max_streams(b) <= local_streams_max(b)
                &&& self.peer_open(b).subset_of(self.peer_room(b))
                &&& self.peer_open(b).len() <= self.peer_room(b).len()
            } by {
            self.lemma_peer_room_one(b);
        }
        reveal(wf_limits);
        self.ids.lemma_wf();
        assert(MAX_STREAMS_LIMIT <= 0x1000_0000_0000_0000) by (compute_only);
        assert(self.ids.peer_side_ok(true) && self.ids.peer_side_ok(false));
        assert forall|b: bool, x: u64| #[trigger] self.peer_room(b).contains(x) <==> (x % 4 == peer_bits(b) && x / 4
            < self.peer_limit(b) && !self.is_removed(x)) by {
            lemma_kset_has(peer_bits(b), self.ids.peer_limit_spec(b) as nat, x);
        }
        assert forall|b: bool, x: u64| #[trigger] self.peer_open(b).contains(x) <==> (x % 4 == peer_bits(b)
            && self.rx_live(x)) by {
            lemma_kset_has(peer_bits(b), self.ids.peer_opened_spec(b) as nat, x);
        }
    }

    /// What has room was not removed.
    pub proof fn lemma_room_kept(&self, x: u64)
        ensures
            self.peer_room(true).contains(x) ==> !self.is_removed(x),
    {
    }

    proof fn lemma_peer_room_one(&self, b: bool)
        requires
            self.wf(),
        ensures
            self.peer_room(b).len() <= self.init_max_streams(b) <= local_streams_max(b),
            self.peer_open(b).subset_of(self.peer_room(b)),
            self.peer_open(b).len() <= self.peer_room(b).len(),
    {
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_entries);
        self.ids.lemma_wf();
        assert(self.ids.peer_side_ok(b));
        let c = peer_bits(b);
        let o = self.ids.peer_opened_spec(b) as nat;
        assert(self.peer_open(b) == kset(c, o).difference(self.removed@));
        let l = self.ids.peer_limit_spec(b) as nat;
        let cons = self.ids.peer_credit_spec(b).consumed_spec() as nat;
        assert(l <= MAX_STREAMS_LIMIT);
        assert(MAX_STREAMS_LIMIT <= 0x1000_0000_0000_0000) by (compute_only);
        // The removed streams of this type, all opened.
        let ko = kset(c, o);
        let kl = kset(c, l);
        let rm = ko.intersect(self.removed@);
        lemma_kset(c, o);
        lemma_kset(c, l);
        assert forall|x: u64| #[trigger] ko.contains(x) == (x % 4 == c && x / 4 < o) by {
            lemma_kset_has(c, o, x);
        }
        assert forall|x: u64| #[trigger] kl.contains(x) == (x % 4 == c && x / 4 < l) by {
            lemma_kset_has(c, l, x);
        }
        // Every removed stream was opened, so the removed ones of this type are the same within the limit.
        assert(kl.intersect(self.removed@) =~= rm) by {
            assert forall|x: u64| #[trigger] self.removed@.contains(x) && x % 4 == c implies x / 4 < o by {
                assert(self.rtr@.contains_key(x));
                assert(self.ids.peer_created_spec(x));
            }
        }
        // The opened, unremoved ones each have an entry, so they are at most the entries of this type.
        let live = ko.difference(self.removed@);
        let ent = ent_ids(self.entries@, c);
        lemma_ent_ids(self.entries@, b);
        assert(live.subset_of(ent)) by {
            assert forall|x: u64| #[trigger] live.contains(x) implies ent.contains(x) by {
                assert(self.ids.peer_created_spec(x));
                assert(self.rtr@.contains_key(x));
                lemma_ent_ids_has(self.entries@, c, x);
            }
        }
        vstd::set_lib::lemma_len_subset(live, ent);
        assert(ko.difference(rm) =~= live);
        lemma_split_len(ko, rm);
        // |rm| = o - |live| >= o - Σ = consumed.
        assert(rm.len() >= cons);
        assert(kl.difference(rm) =~= self.peer_room(b));
        lemma_split_len(kl, rm);
        assert(live.subset_of(self.peer_room(b)));
        vstd::set_lib::lemma_len_subset(live, self.peer_room(b));
        assert(self.init_max_streams(b) == self.ids.peer_credit_spec(b).window_spec());
    }

    /// `lemma_rx_history`'s first part, from the receive model alone (split for the rlimit).
    proof fn lemma_rx_events(&self)
        ensures
            forall|x: u64| #![trigger self.rx_spec(x)] recv_inv(x, self.rx_spec(x)),
    {
        assert forall|x: u64| #![trigger self.rx_spec(x)] recv_inv(x, self.rx_spec(x)) by {
            lemma_recv_inv(x, self.rx_window(x), self.rx_trace(x));
        }
    }

    /// Each stream's receive history is a well-formed RFC 9000 §3.2 event sequence of that stream (terminal event only
    /// last), its receiving part is terminal exactly when the history ends with one, and a stream with any history is
    /// a peer stream we let the peer open (under the limit we sent).
    #[verifier::spinoff_prover]
    pub proof fn lemma_rx_history(&self)
        requires
            self.wf(),
        ensures
            forall|x: u64| #[trigger]
                recv_events_ok(self.rx_spec(x).events, x) && (self.rx_ended(x) <==> (self.rx_spec(x).events.len() > 0
                    && ends_stream(self.rx_spec(x).events.last()))),
            forall|x: u64| #[trigger]
                self.rx_spec(x).events.len() > 0 ==> self.ids_spec().peer_created_spec(x) && (x % 4 == 0 || x % 4
                    == 2) && x / 4 < self.peer_limit(x % 4 == 0),
            forall|x: u64| #[trigger] self.is_removed(x) ==> self.rx_ended(x),
            // SAT-OPEN: a stream that took any receive input is one the peer opened.
            forall|x: u64| #[trigger] self.rx_trace(x).len() > 0 ==> self.ids_spec().peer_created_spec(x),
            forall|x: u64| #[trigger] self.rx_spec(x).err is None,
    {
        self.lemma_rx_events();
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_send_buf);
        reveal(wf_entries);
        self.lemma_wf();
        self.ids.lemma_wf();
        assert forall|x: u64| #[trigger]
            recv_events_ok(self.rx_spec(x).events, x) && (self.rx_ended(x) <==> (self.rx_spec(x).events.len() > 0
                && ends_stream(self.rx_spec(x).events.last()))) by {
            assert(recv_inv(x, self.rx_spec(x)));
        }
        assert forall|x: u64| #[trigger] self.rx_spec(x).events.len() > 0 implies self.ids_spec().peer_created_spec(x)
            && (x % 4 == 0 || x % 4 == 2) && x / 4 < self.peer_limit(x % 4 == 0) by {
            if !self.rtr@.contains_key(x) {
                assert(self.rx_trace(x) == Seq::<SpecRecvIn>::empty());
                assert(self.rx_spec(x) == recv_init(self.rx_window(x)));
            }
            assert(self.ids.peer_side_ok(x % 4 == 0));
        }
        assert forall|x: u64| #[trigger] self.rx_trace(x).len() > 0 implies self.ids_spec().peer_created_spec(x) by {
            assert(self.rtr@.contains_key(x));
        }
        assert forall|x: u64| #[trigger] self.rx_spec(x).err is None by {
            if self.rtr@.contains_key(x) && !self.removed@.contains(x) {
                let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).id == x;
                assert(entry_ok(self.entries@[k], self.rx_bidi, self.rx_uni));
                self.entries@[k].recv->0.lemma_wf();
            } else if !self.rtr@.contains_key(x) {
                assert(self.rx_trace(x) == Seq::<SpecRecvIn>::empty());
            }
        }
    }
}

/// The IDs of type `c` whose index is below `n`.
pub open spec fn kset(c: u64, n: nat) -> Set<u64>
    decreases n,
{
    if n == 0 {
        Set::empty()
    } else {
        kset(c, (n - 1) as nat).insert((4 * (n - 1) + c) as u64)
    }
}

pub(super) proof fn lemma_kset_has(c: u64, n: nat, x: u64)
    requires
        c < 4,
        n <= 0x1000_0000_0000_0000,
    ensures
        kset(c, n).contains(x) == (x % 4 == c && x / 4 < n),
    decreases n,
{
    if n > 0 {
        lemma_kset_has(c, (n - 1) as nat, x);
    }
}

/// `kset` grows with its bound.
proof fn lemma_kset_mono(c: u64, n0: nat, n1: nat, x: u64)
    requires
        n0 <= n1,
        kset(c, n0).contains(x),
    ensures
        kset(c, n1).contains(x),
    decreases n1,
{
    if n1 > n0 {
        lemma_kset_mono(c, n0, (n1 - 1) as nat, x);
    }
}

/// QS-4b, for H3-4: a peer bidirectional (request) stream in `s0`'s room whose sending part this step does not end
/// (not by our FIN, our reset, or a `StopSending` event in `n`), and had not ended, is still in the room with its
/// sending part not ended. Its removal would need an ended send side (`send_step`); the limit only rises (`peer_rx`).
pub proof fn lemma_room_kept(
    s0: Streams,
    s1: Streams,
    n: Seq<SpecStreamEvent>,
    fin: Option<u64>,
    rst: Option<u64>,
    x: u64,
)
    requires
        peer_step_by(s0, s1, n, fin, rst),
        x % 4 == 0,
        s0.peer_room(true).contains(x),
        !s0.send_ended(x),
        fin != Some(x),
        rst != Some(x),
        !stop_in(n, x),
    ensures
        s1.peer_room(true).contains(x),
        !s1.send_ended(x),
{
    reveal(peer_step_by);
    assert(s1.peer_limit(true) >= s0.peer_limit(true));
    lemma_kset_mono(peer_bits(true), s0.ids.peer_limit_spec(true) as nat, s1.ids.peer_limit_spec(true) as nat, x);
    assert(!s1.is_removed(x));
}

pub(super) proof fn lemma_kset(c: u64, n: nat)
    requires
        c < 4,
        n <= 0x1000_0000_0000_0000,
    ensures
        kset(c, n).len() == n,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_kset(c, m);
        let y = (4 * m + c) as u64;
        lemma_kset_has(c, m, y);
    }
}

/// The IDs of type `c` with an entry in `s`.
pub(super) open(super) spec fn ent_ids(s: Seq<Entry>, c: u64) -> Set<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Set::empty()
    } else if s.last().id % 4 == c {
        ent_ids(s.drop_last(), c).insert(s.last().id)
    } else {
        ent_ids(s.drop_last(), c)
    }
}

pub(super) proof fn lemma_ent_ids_has(s: Seq<Entry>, c: u64, x: u64)
    ensures
        ent_ids(s, c).contains(x) == (x % 4 == c && has_id(s, x)),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        lemma_ent_ids_has(p, c, x);
        if has_id(s, x) {
            let k = choose|k: int| 0 <= k < s.len() && (#[trigger] s[k]).id == x;
            if k < p.len() {
                assert(p[k] == s[k]);
            }
        }
        if has_id(p, x) {
            let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == x;
            assert(s[k] == p[k]);
        }
        assert(s[s.len() - 1] == s.last());
    } else {
        assert(!has_id(s, x));
    }
}

proof fn lemma_ent_ids(s: Seq<Entry>, b: bool)
    ensures
        ent_ids(s, peer_bits(b)).len() <= sum(s, kq(b)),
    decreases s.len(),
{
    let c = peer_bits(b);
    if s.len() > 0 {
        let p = s.drop_last();
        let e = s.last();
        lemma_ent_ids(p, b);
        assert(sum(s, kq(b)) == sum(p, kq(b)) + val(e, kq(b)));
        if e.id % 4 == c {
            assert(val(e, kq(b)) == 1);
        } else {
            assert(val(e, kq(b)) == 0);
        }
    }
}

/// `b ⊆ a`: `a` splits into `a \\ b` and `b`.
proof fn lemma_split_len(a: Set<u64>, b: Set<u64>)
    requires
        b.subset_of(a),
    ensures
        a.difference(b).len() + b.len() == a.len(),
{
    assert(a.difference(b).disjoint(b));
    vstd::set_lib::lemma_set_disjoint_lens(a.difference(b), b);
    assert(a.difference(b) + b =~= a);
}

/// The view events `ev1` appended to `ev0`.
pub open spec fn ev_pushed(ev0: Seq<StreamEvent>, ev1: Seq<StreamEvent>) -> Seq<SpecStreamEvent> {
    event_views(ev1).skip(ev0.len() as int)
}

/// `ev1` is `ev0` with events appended.
pub open spec fn ev_appended(ev0: Seq<StreamEvent>, ev1: Seq<StreamEvent>) -> bool {
    event_views(ev1) == event_views(ev0) + ev_pushed(ev0, ev1)
}

/// The stream events' load: each event one unit, a data event its bytes besides (ruling H34F-R14: what h3 is fed).
pub open spec fn h3s_events_load(e: Seq<SpecStreamEvent>) -> nat
    decreases e.len(),
{
    if e.len() == 0 {
        0
    } else {
        h3s_events_load(e.drop_last()) + match e.last() {
            SpecStreamEvent::Data { data, .. } => data.len() + 1,
            _ => 1nat,
        }
    }
}

/// `h3s_events_load` adds over a concatenation.
pub proof fn lemma_events_load_cat(a: Seq<SpecStreamEvent>, b: Seq<SpecStreamEvent>)
    ensures
        h3s_events_load(a + b) == h3s_events_load(a) + h3s_events_load(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_events_load_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

pub(super) proof fn lemma_rx_of_add(a: Seq<SpecStreamEvent>, b: Seq<SpecStreamEvent>, x: u64)
    ensures
        rx_of(a + b, x) == rx_of(a, x) + rx_of(b, x),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rx_of(a, x) + rx_of(b, x) =~= rx_of(a, x));
    } else {
        lemma_rx_of_add(a, b.drop_last(), x);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let t = if rx_event_id(b.last()) == Some(x) {
            seq![b.last()]
        } else {
            Seq::<SpecStreamEvent>::empty()
        };
        assert(rx_of(a, x) + rx_of(b.drop_last(), x) + t =~= rx_of(a, x) + (rx_of(b.drop_last(), x) + t));
    }
}

/// `n` holds receive events of stream `x` only: they are its own, and nobody else's.
proof fn lemma_rx_of_own(n: Seq<SpecStreamEvent>, x: u64)
    requires
        forall|k: int| 0 <= k < n.len() ==> rx_event_id(#[trigger] n[k]) == Some(x),
    ensures
        rx_of(n, x) == n,
        forall|j: u64| j != x ==> #[trigger] rx_of(n, j) == Seq::<SpecStreamEvent>::empty(),
    decreases n.len(),
{
    if n.len() > 0 {
        let p = n.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies rx_event_id(#[trigger] p[k]) == Some(x) by {
            assert(p[k] == n[k]);
        }
        lemma_rx_of_own(p, x);
        assert(rx_event_id(n[n.len() - 1]) == Some(x));
        assert(p.push(n.last()) =~= n);
        assert forall|j: u64| j != x implies #[trigger] rx_of(n, j) == Seq::<SpecStreamEvent>::empty() by {
            assert(rx_of(p, j) == Seq::<SpecStreamEvent>::empty());
            assert(rx_of(n, j) =~= Seq::<SpecStreamEvent>::empty());
        }
    } else {
        assert(rx_of(n, x) =~= n);
    }
}

/// `n` holds no receive event.
proof fn lemma_rx_of_none(n: Seq<SpecStreamEvent>)
    requires
        forall|k: int| 0 <= k < n.len() ==> rx_event_id(#[trigger] n[k]) is None,
    ensures
        forall|j: u64| #[trigger] rx_of(n, j) == Seq::<SpecStreamEvent>::empty(),
    decreases n.len(),
{
    if n.len() > 0 {
        let p = n.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies rx_event_id(#[trigger] p[k]) is None by {
            assert(p[k] == n[k]);
        }
        lemma_rx_of_none(p);
        assert(rx_event_id(n[n.len() - 1]) is None);
        assert forall|j: u64| #[trigger] rx_of(n, j) == Seq::<SpecStreamEvent>::empty() by {
            assert(rx_of(n, j) =~= rx_of(p, j));
        }
    }
}

/// A receiving part's events only grow as inputs are appended (RFC 9000 §3.2's states are only left forward).
pub proof fn lemma_recv_ext(id: u64, w: u64, t: Seq<SpecRecvIn>, u: Seq<SpecRecvIn>)
    ensures
        rfc_recv(id, w, t).events.is_prefix_of(rfc_recv(id, w, t + u).events),
    decreases u.len(),
{
    if u.len() == 0 {
        assert(t + u =~= t);
    } else {
        let p = u.drop_last();
        lemma_recv_ext(id, w, t, p);
        assert(t + u =~= (t + p).push(u.last()));
        lemma_recv_step_ok(id, w, t + p, u.last());
    }
}

/// A StopSending event of `a` or of `b` is one of `a + b`.
proof fn lemma_stop_in_add(a: Seq<SpecStreamEvent>, b: Seq<SpecStreamEvent>, x: u64)
    ensures
        stop_in(a, x) || stop_in(b, x) ==> stop_in(a + b, x),
{
    if stop_in(a, x) {
        let k = choose|k: int| 0 <= k < a.len() && stop_id(#[trigger] a[k]) == Some(x);
        assert((a + b)[k] == a[k]);
    } else if stop_in(b, x) {
        let k = choose|k: int| 0 <= k < b.len() && stop_id(#[trigger] b[k]) == Some(x);
        assert((a + b)[a.len() + k] == b[k]);
    }
}

/// `stop_count` adds over a concatenation.
pub proof fn lemma_stop_count_add(a: Seq<SpecStreamEvent>, b: Seq<SpecStreamEvent>, x: u64)
    ensures
        stop_count(a + b, x) == stop_count(a, x) + stop_count(b, x),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_stop_count_add(a, b.drop_last(), x);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// `n` holds no `StopSending` event: it counts none for any stream.
pub proof fn lemma_stop_count_none(n: Seq<SpecStreamEvent>)
    requires
        forall|k: int| 0 <= k < n.len() ==> stop_id(#[trigger] n[k]) is None,
    ensures
        forall|x: u64| #[trigger] stop_count(n, x) == 0,
    decreases n.len(),
{
    if n.len() > 0 {
        let p = n.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies stop_id(#[trigger] p[k]) is None by {
            assert(p[k] == n[k]);
        }
        lemma_stop_count_none(p);
        assert(stop_id(n[n.len() - 1]) is None);
        assert forall|x: u64| #[trigger] stop_count(n, x) == 0 by {
            assert(n.drop_last() == p);
            assert(n.last() == n[n.len() - 1]);
            assert(stop_count(p, x) == 0);
        }
    }
}

/// One event counts once for its stream's `StopSending`, if it is one.
pub proof fn lemma_stop_count_one(e: SpecStreamEvent, x: u64)
    ensures
        stop_count(seq![e], x) == (if stop_id(e) == Some(x) {
            1nat
        } else {
            0nat
        }),
{
    let n = seq![e];
    assert(n.drop_last() =~= Seq::<SpecStreamEvent>::empty());
    assert(stop_count(Seq::<SpecStreamEvent>::empty(), x) == 0);
    assert(n.last() == e);
}

/// With no `StopSending` event pushed, `stop_fresh` holds.
pub proof fn lemma_stop_fresh_none(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>)
    requires
        forall|k: int| 0 <= k < n.len() ==> stop_id(#[trigger] n[k]) is None,
    ensures
        stop_fresh(s0, s1, n),
        forall|x: u64| #[trigger] stop_count(n, x) == 0,
{
    lemma_stop_count_none(n);
}

/// Receive inputs other than `Take`, `PeerStop` and `TakeStop` keep what was taken and the queued `StopSending`.
pub proof fn lemma_ins_keep(id: u64, w: u64, t: Seq<SpecRecvIn>, u: Seq<SpecRecvIn>)
    requires
        forall|k: int| 0 <= k < u.len() ==> !(#[trigger] u[k] is Take || u[k] is PeerStop || u[k] is TakeStop),
    ensures
        rfc_recv(id, w, t + u).taken == rfc_recv(id, w, t).taken,
        rfc_recv(id, w, t + u).stop_ev == rfc_recv(id, w, t).stop_ev,
    decreases u.len(),
{
    if u.len() == 0 {
        assert(t + u =~= t);
    } else {
        let p = u.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies !(#[trigger] p[k] is Take || p[k] is PeerStop
            || p[k] is TakeStop) by {
            assert(p[k] == u[k]);
        }
        lemma_ins_keep(id, w, t, p);
        assert(t + u =~= (t + p).push(u.last()));
        assert(u.last() == u[u.len() - 1]);
        lemma_credited_push(id, w, t + p, u.last());
        lemma_stop_ev_push(id, w, t + p, u.last());
    }
}

/// `peer_rx` composes, the peer limits kept across the first step and each step's `StopSending` events fresh.
proof fn lemma_rx_trans(s0: Streams, s1: Streams, s2: Streams, n1: Seq<SpecStreamEvent>, n2: Seq<SpecStreamEvent>)
    requires
        peer_rx(s0, s1, n1),
        peer_rx(s1, s2, n2),
        peer_limits_kept(s0, s1),
        stop_fresh(s0, s1, n1),
        stop_fresh(s1, s2, n2),
        forall|x: u64| #[trigger] s0.send_reset(x) ==> s1.send_reset(x),
    ensures
        peer_rx(s0, s2, n1 + n2),
{
    assert forall|x: u64| #[trigger] s2.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev || (x % 4 == 0 && stop_count(
        n1 + n2,
        x,
    ) == 1)) by {
        lemma_stop_count_add(n1, n2, x);
        assert(stop_count(n1, x) <= 1);
        assert(stop_count(n2, x) <= 1);
        if stop_count(n1, x) == 1 {
            assert(s1.send_reset(x));
        }
    }
    assert forall|x: u64| #[trigger] s2.rx_spec(x).taken == s0.rx_spec(x).taken by {
        assert(s1.rx_spec(x).taken == s0.rx_spec(x).taken);
    }
    assert forall|x: u64| #[trigger] s2.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n1 + n2, x) by {
        lemma_rx_of_add(n1, n2, x);
        assert(s0.rx_spec(x).events + rx_of(n1, x) + rx_of(n2, x) =~= s0.rx_spec(x).events + (rx_of(n1, x) + rx_of(
            n2,
            x,
        )));
    }
    let n = n1 + n2;
    assert forall|k: int| 0 <= k < n.len() implies #[trigger] push_ok(s0, n[k]) by {
        if k < n1.len() {
            assert(n[k] == n1[k]);
        } else {
            assert(n[k] == n2[k - n1.len()]);
            assert(push_ok(s1, n2[k - n1.len()]));
        }
    }
    assert forall|b: bool| #[trigger] s2.peer_limit(b) >= s0.peer_limit(b) by {
        assert(s1.peer_limit(b) >= s0.peer_limit(b));
    }
}

/// `send_step` composes: the second step ends no sending part of its own.
pub(super) proof fn lemma_send_trans(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    n1: Seq<SpecStreamEvent>,
    n2: Seq<SpecStreamEvent>,
    fin: Option<u64>,
    rst: Option<u64>,
)
    requires
        send_step(s0, s1, n1, fin, rst),
        send_step(s1, s2, n2, None, None),
    ensures
        send_step(s0, s2, n1 + n2, fin, rst),
{
    assert forall|x: u64| #[trigger] s2.send_reset(x) implies s0.send_reset(x) || rst == Some(x) || stop_in(n1 + n2, x) by {
        lemma_stop_in_add(n1, n2, x);
    }
    assert forall|x: u64| #[trigger]
        stop_count(n1 + n2, x) <= 1 && (stop_count(n1 + n2, x) == 1 ==> !s0.send_reset(x) && s2.send_reset(x) && (x
            % 4 == 0 || x % 4 == 3)) by {
        lemma_stop_count_add(n1, n2, x);
        assert(stop_count(n1, x) <= 1);
        assert(stop_count(n2, x) <= 1);
        if stop_count(n1, x) == 1 {
            assert(s1.send_reset(x));
        }
        if s0.send_reset(x) {
            assert(s1.send_reset(x));
        }
    }
    assert forall|x: u64| #[trigger] s2.fin_sent(x) implies s0.fin_sent(x) || fin == Some(x) by {
        assert(s1.fin_sent(x));
    }
}

/// Composition: two steps, the peer limits kept across the first, are one step.
pub proof fn lemma_peer_step_trans(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    n1: Seq<SpecStreamEvent>,
    n2: Seq<SpecStreamEvent>,
)
    requires
        peer_step(s0, s1, n1),
        peer_step(s1, s2, n2),
        peer_limits_kept(s0, s1),
    ensures
        peer_step(s0, s2, n1 + n2),
{
    reveal(peer_step);
    lemma_rx_trans(s0, s1, s2, n1, n2);
    lemma_send_trans(s0, s1, s2, n1, n2, None, None);
}

/// Composition when the second step pushes nothing (`poll_frames`: it may raise the peer limits, which only
/// matters for pushed receive events), so the limits need not be kept across the first.
pub proof fn lemma_peer_step_trans_empty(s0: Streams, s1: Streams, s2: Streams, n1: Seq<SpecStreamEvent>)
    requires
        peer_step(s0, s1, n1),
        peer_step(s1, s2, Seq::<SpecStreamEvent>::empty()),
    ensures
        peer_step(s0, s2, n1),
{
    reveal(peer_step);
    let e = Seq::<SpecStreamEvent>::empty();
    assert(n1 + e =~= n1);
    assert forall|x: u64| #[trigger] s2.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n1, x) by {
        assert(rx_of(e, x) =~= Seq::<SpecStreamEvent>::empty());
        assert(s1.rx_spec(x).events + rx_of(e, x) =~= s1.rx_spec(x).events);
    }
    assert forall|b: bool| #[trigger] s2.peer_limit(b) >= s0.peer_limit(b) by {
        assert(s1.peer_limit(b) >= s0.peer_limit(b));
    }
    assert forall|x: u64| #[trigger] s2.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev || (x % 4 == 0 && stop_count(n1, x)
        == 1)) by {
        assert(stop_count(e, x) == 0);
        assert(s1.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev || (x % 4 == 0 && stop_count(n1, x) == 1)));
    }
    assert forall|x: u64| #[trigger] s2.rx_spec(x).taken == s0.rx_spec(x).taken by {
        assert(s1.rx_spec(x).taken == s0.rx_spec(x).taken);
    }
    lemma_send_trans(s0, s1, s2, n1, e, None, None);
}

/// A step that ends no sending part of its own is one that may (`peer_step_by`, any `fin` and `rst`).
pub proof fn lemma_peer_step_by(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>, fin: Option<u64>, rst: Option<u64>)
    requires
        peer_step(s0, s1, n),
    ensures
        peer_step_by(s0, s1, n, fin, rst),
{
    reveal(peer_step);
    reveal(peer_step_by);
}

/// Composition of an op that may end a sending part of its own with one that ends none.
pub proof fn lemma_peer_step_by_trans(
    s0: Streams,
    s1: Streams,
    s2: Streams,
    n1: Seq<SpecStreamEvent>,
    n2: Seq<SpecStreamEvent>,
    fin: Option<u64>,
    rst: Option<u64>,
)
    requires
        peer_step_by(s0, s1, n1, fin, rst),
        peer_step(s1, s2, n2),
        peer_limits_kept(s0, s1),
    ensures
        peer_step_by(s0, s2, n1 + n2, fin, rst),
{
    reveal(peer_step);
    reveal(peer_step_by);
    lemma_rx_trans(s0, s1, s2, n1, n2);
    lemma_send_trans(s0, s1, s2, n1, n2, fin, rst);
}

/// QS-4b: `send_kept` and a well-formed `s1` give the send-side step.
proof fn lemma_send_kept(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>)
    requires
        s1.wf(),
        send_kept(s0, s1, n),
        stop_fresh(s0, s1, n),
    ensures
        send_step(s0, s1, n, None, None),
{
    s1.lemma_tx_history();
}

/// A step that leaves every receive history as it was and pushes no receive event (it may push StopSending events).
pub proof fn lemma_peer_step_quiet(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>)
    requires
        s1.wf(),
        forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events,
        forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x),
        forall|k: int| 0 <= k < n.len() ==> rx_event_id(#[trigger] n[k]) is None,
        send_kept(s0, s1, n),
        stop_fresh(s0, s1, n),
        forall|x: u64| #[trigger] s1.rx_spec(x).taken == s0.rx_spec(x).taken,
        forall|x: u64| #[trigger] s1.rx_spec(x).stop_ev == (s0.rx_spec(x).stop_ev || (x % 4 == 0 && stop_count(n, x)
            == 1)),
        forall|x: u64| #[trigger] s1.is_released(x) == s0.is_released(x),
    ensures
        peer_step(s0, s1, n),
{
    reveal(peer_step);
    s1.lemma_rx_history();
    lemma_send_kept(s0, s1, n);
    lemma_rx_of_none(n);
    assert forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x) by {
        assert(s0.rx_spec(x).events + rx_of(n, x) =~= s0.rx_spec(x).events);
    }
    assert forall|k: int| 0 <= k < n.len() implies #[trigger] push_ok(s0, n[k]) by {}
}

/// Receiving parts untouched, nothing pushed: a step.
pub proof fn lemma_peer_step_same_rx(s0: Streams, s1: Streams)
    requires
        s1.wf(),
        forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events,
        forall|x: u64| #[trigger] s1.rx_spec(x).taken == s0.rx_spec(x).taken,
        forall|x: u64| #[trigger] s1.rx_spec(x).stop_ev == s0.rx_spec(x).stop_ev,
        forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x),
        send_kept(s0, s1, Seq::<SpecStreamEvent>::empty()),
        forall|x: u64| #[trigger] s1.is_released(x) == s0.is_released(x),
    ensures
        peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
{
    let n = Seq::<SpecStreamEvent>::empty();
    lemma_stop_fresh_none(s0, s1, n);
    lemma_peer_step_quiet(s0, s1, n);
}

/// Nothing changed, nothing pushed: a step.
pub proof fn lemma_peer_step_refl(s: Streams, n: Seq<SpecStreamEvent>)
    requires
        s.wf(),
        n == Seq::<SpecStreamEvent>::empty(),
    ensures
        peer_step(s, s, n),
        peer_limits_kept(s, s),
{
    lemma_tidy_refl(s);
    lemma_stop_fresh_none(s, s, n);
    lemma_peer_step_quiet(s, s, n);
}

/// A step that appends `n` to stream `x`'s receive history and leaves every other one as it was.
pub proof fn lemma_peer_step_one(s0: Streams, s1: Streams, x: u64, n: Seq<SpecStreamEvent>)
    requires
        s1.wf(),
        peer_limits_kept(s0, s1),
        forall|j: u64| j != x ==> #[trigger] s1.rx_spec(j).events == s0.rx_spec(j).events,
        s1.rx_spec(x).events == s0.rx_spec(x).events + n,
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
        send_kept(s0, s1, n),
        forall|x: u64| #[trigger] s1.is_released(x) == s0.is_released(x),
        forall|j: u64| #[trigger] s1.rx_spec(j).taken == s0.rx_spec(j).taken,
        forall|j: u64| #[trigger] s1.rx_spec(j).stop_ev == s0.rx_spec(j).stop_ev,
    ensures
        peer_step(s0, s1, n),
{
    reveal(peer_step);
    s1.lemma_rx_history();
    let h = s1.rx_spec(x).events;
    let h0 = s0.rx_spec(x).events;
    assert(recv_events_ok(h, x));
    assert forall|k: int| 0 <= k < n.len() implies rx_event_id(#[trigger] n[k]) == Some(x) by {
        assert(n[k] == h[h0.len() + k]);
        assert(recv_event_ok(h[h0.len() + k], x, h0.len() + k == h.len() - 1));
    }
    assert forall|k: int| 0 <= k < n.len() implies stop_id(#[trigger] n[k]) is None by {
        assert(rx_event_id(n[k]) == Some(x));
    }
    lemma_stop_fresh_none(s0, s1, n);
    lemma_send_kept(s0, s1, n);
    lemma_rx_of_own(n, x);
    assert forall|j: u64| #[trigger] s1.rx_spec(j).events == s0.rx_spec(j).events + rx_of(n, j) by {
        if j != x {
            assert(s0.rx_spec(j).events + rx_of(n, j) =~= s0.rx_spec(j).events);
        }
    }
    assert forall|k: int| 0 <= k < n.len() implies #[trigger] push_ok(s0, n[k]) by {
        assert(rx_event_id(n[k]) == Some(x));
        assert(h.len() > 0);
    }
}

/// Receive windows and traces as in `s0` give `s0`'s receive specs.
proof fn lemma_rx_same(s0: Streams, s1: Streams)
    requires
        qs4_rx_kept(s0, s1),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
    ensures
        forall|j: u64| #[trigger] s1.rx_spec(j) == s0.rx_spec(j),
{
    assert forall|j: u64| #[trigger] s1.rx_spec(j) == s0.rx_spec(j) by {
        assert(s1.rx_window(j) == s0.rx_window(j));
    }
}

/// QS-4b: the same FIN and reset records, the peer limits kept: `send_kept` with anything pushed.
proof fn lemma_records_same(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>)
    requires
        qs4_head_kept(s0, s1),
        s1.resets == s0.resets,
        ends_up(s0, s1),
        tidy_kept(s0, s1),
    ensures
        send_kept(s0, s1, n),
        peer_limits_kept(s0, s1),
{
}

/// One frame (`on_frame`'s `frame_post`) is a step: its events extend its own stream's receive history, the frame's
/// `rx_trace_after` (RFC 9000 §3.2), or are a StopSending event, which no receive history holds and which records the
/// reset the peer's STOP_SENDING made (RFC 9000 §3.5).
pub(super) proof fn lemma_frame_step(
    s0: Streams,
    s1: Streams,
    f: SpecFrame,
    ev0: Seq<StreamEvent>,
    ev1: Seq<StreamEvent>,
    r: Result<(), u64>,
)
    requires
        s1.wf(),
        frame_post(s0, s1, f, event_views(ev0), event_views(ev1), r),
        rfc_stream_frame_check(s0.ids_spec(), f) is Some ==> s1 == s0.latched(),
        qs4_kept(s0, s1),
        tidy_kept(s0, s1),
    ensures
        peer_step(s0, s1, ev_pushed(ev0, ev1)),
        ev_appended(ev0, ev1),
        peer_limits_kept(s0, s1),
        // H34F-R14.
        h3s_events_load(ev_pushed(ev0, ev1)) <= crate::crypto_count::frame_load(f),
        hist_step(s0, s1, iset![f], None),
{
    lemma_frame_hist(s0, s1, f, event_views(ev0), event_views(ev1), r);
    lemma_frame_load(s0, s1, f, ev0, ev1, r);
    let v0 = event_views(ev0);
    let v1 = event_views(ev1);
    let n = ev_pushed(ev0, ev1);
    assert(v0.len() == ev0.len());
    if r is Err {
        assert(n =~= Seq::<SpecStreamEvent>::empty());
    } else {
        assert(n =~= frame_events(s0, s1, f));
    }
    assert(v0 + n =~= v1);
    assert forall|j: u64| #[trigger] s1.rx_window(j) == s0.rx_window(j) by {}
    // QS-4b: a reset is new only for a STOP_SENDING that was taken (an `Err` is the table's, which changes nothing),
    // and then its `StopSending` event is `n`.
    assert forall|j: u64| #[trigger] s1.send_reset(j) implies s0.send_reset(j) || stop_in(n, j) by {
        if !s0.send_reset(j) {
            if rfc_stream_frame_check(s0.ids_spec(), f) is Some {
                assert(s1.resets == s0.resets);
            }
            assert(r is Ok);
            assert(stop_id(n[0]) == Some(j));
        }
    }
    if f is StopSending || frame_stream_id(f) is None || r is Err {
        lemma_frame_quiet(s0, s1, f, r, n);
    } else {
        lemma_frame_on_stream(s0, s1, f, r, n, frame_stream_id(f)->0);
    }
}

/// One frame adds at most its own bytes to what its stream holds, and writes nothing.
proof fn lemma_frame_hist(
    s0: Streams,
    s1: Streams,
    f: SpecFrame,
    v0: Seq<SpecStreamEvent>,
    v1: Seq<SpecStreamEvent>,
    r: Result<(), u64>,
)
    requires
        frame_post(s0, s1, f, v0, v1, r),
        qs4_kept(s0, s1),
        s1.wf(),
    ensures
        hist_step(s0, s1, iset![f], None),
{
    reveal(hist_core);
    reveal(tops_kept);
    let src = iset![f];
    assert(src.contains(f));
    assert forall|x: u64| ins_from(s0.rx_spec(x).ins, #[trigger] s1.rx_spec(x).ins, x, src) && s1.rx_spec(x).stop == s0.rx_spec(x).stop by {
        let w = s0.rx_window(x);
        let t0 = s0.rx_trace(x);
        let i0 = s0.rx_spec(x).ins;
        let i1 = s1.rx_spec(x).ins;
        assert(s1.rx_window(x) == w);
        assert(s1.rx_trace(x) == rx_trace_after(s0, f, r, x) + stop_ins(s0, s1, f, x));
        let u = (if r is Ok && frame_stream_id(f) == Some(x) && frame_recv_in(f) is Some && !s0.is_removed(x) {
            frame_recv_ins(f)
        } else {
            Seq::empty()
        }) + stop_ins(s0, s1, f, x);
        assert(s1.rx_trace(x) =~= t0 + u);
        if u.len() == 0 {
            assert(t0 + u =~= t0);
        } else {
            lemma_ins_push(x, w, t0, u[0]);
            if u.len() == 1 {
                assert(t0 + u =~= t0.push(u[0]));
            } else {
                assert(u.len() == 2);
                assert(t0 + u =~= t0.push(u[0]).push(u[1]));
                lemma_ins_push(x, w, t0.push(u[0]), u[1]);
            }
        }
        assert forall|k: int| 0 <= k < i1.len() implies i0.contains(#[trigger] i1[k]) || frame_in(src, x, i1[k]) by {
            if k < i0.len() {
                assert(i0[k] == i1[k]);
            } else {
                assert(src.contains(f));
            }
        }
    }
    assert forall|x: u64| part_on(s0.rx_spec(x), #[trigger] s1.rx_spec(x)) by {
        let w = s0.rx_window(x);
        let t0 = s0.rx_trace(x);
        let u = (if r is Ok && frame_stream_id(f) == Some(x) && frame_recv_in(f) is Some && !s0.is_removed(x) {
            frame_recv_ins(f)
        } else {
            Seq::empty()
        }) + stop_ins(s0, s1, f, x);
        assert(s1.rx_window(x) == w);
        assert(s1.rx_trace(x) == rx_trace_after(s0, f, r, x) + stop_ins(s0, s1, f, x));
        assert(s1.rx_trace(x) =~= t0 + u);
        if u.len() == 0 {
            assert(t0 + u =~= t0);
        } else {
            lemma_part_on_push(x, w, t0, u[0]);
            if u.len() == 1 {
                assert(t0 + u =~= t0.push(u[0]));
            } else {
                assert(t0 + u =~= t0.push(u[0]).push(u[1]));
                lemma_part_on_push(x, w, t0.push(u[0]), u[1]);
                lemma_part_on_trans(rfc_recv(x, w, t0), rfc_recv(x, w, t0.push(u[0])), rfc_recv(x, w, t0.push(u[0]).push(u[1])));
            }
        }
    }
    lemma_turn_on(s0, s1);
    assert(stopped_by(s0, s1, None)) by {
        assert forall|x: u64| stop_moved(s0.rx_spec(x).stop, (#[trigger] s1.rx_spec(x)).stop, false) by {
            assert(ins_from(s0.rx_spec(x).ins, s1.rx_spec(x).ins, x, src));
        }
    }
    assert forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(None, x) by {
        assert(s0.wrote(x) + write_on(None, x) =~= s0.wrote(x));
    }
}

/// `lemma_frame_step` for a frame accepted on stream `x` that is not a STOP_SENDING: its receive inputs extend `x`'s
/// trace only.
proof fn lemma_frame_on_stream(s0: Streams, s1: Streams, f: SpecFrame, r: Result<(), u64>, n: Seq<SpecStreamEvent>,
    x: u64)
    requires
        s1.wf(),
        !(f is StopSending),
        frame_stream_id(f) == Some(x),
        r is Ok,
        r == match rfc_stream_frame_check(s0.ids_spec(), f) {
            Some(c) => Err(c),
            None => rx_outcome(s0, f),
        },
        forall|j: u64| #[trigger] s1.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s1, f, j),
        forall|j: u64| #[trigger] s1.rx_window(j) == s0.rx_window(j),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
        n == frame_events(s0, s1, f),
        send_kept(s0, s1, n),
        peer_limits_kept(s0, s1),
        forall|y: u64| #[trigger] s1.is_released(y) == s0.is_released(y),
    ensures
        peer_step(s0, s1, n),
{
        let u = if frame_recv_in(f) is Some && !s0.is_removed(x) {
        frame_recv_ins(f)
    } else {
        Seq::<SpecRecvIn>::empty()
    };
    assert(s1.rx_trace(x) == rx_trace_after(s0, f, r, x) + stop_ins(s0, s1, f, x));
    assert(s1.rx_trace(x) =~= s0.rx_trace(x) + u);
    lemma_recv_ext(x, s0.rx_window(x), s0.rx_trace(x), u);
    assert forall|k: int| 0 <= k < u.len() implies !(#[trigger] u[k] is Take || u[k] is PeerStop
        || u[k] is TakeStop) by {}
    lemma_ins_keep(x, s0.rx_window(x), s0.rx_trace(x), u);
    let h0 = s0.rx_spec(x).events;
    let h1 = s1.rx_spec(x).events;
    assert(n == h1.skip(h0.len() as int));
    assert(h1 =~= h0 + n);
    assert forall|j: u64| j != x implies #[trigger] s1.rx_spec(j) == s0.rx_spec(j) by {
        assert(s1.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s1, f, j));
        assert(s1.rx_trace(j) =~= s0.rx_trace(j));
    }
    assert forall|j: u64| #[trigger] s1.rx_spec(j).taken == s0.rx_spec(j).taken && s1.rx_spec(j).stop_ev
        == s0.rx_spec(j).stop_ev by {
        if j != x {
            assert(s1.rx_spec(j) == s0.rx_spec(j));
        }
    }
    lemma_peer_step_one(s0, s1, x, n);
}

/// `lemma_frame_step` for a frame that appends no receive input: a STOP_SENDING (whose fresh reset of a peer
/// bidirectional stream queues its `StopSending` event on the receiving part, EVCAP-R2b), a frame on no stream, or one
/// refused.
proof fn lemma_frame_quiet(s0: Streams, s1: Streams, f: SpecFrame, r: Result<(), u64>, n: Seq<SpecStreamEvent>)
    requires
        s1.wf(),
        f is StopSending || frame_stream_id(f) is None || r is Err,
        r == match rfc_stream_frame_check(s0.ids_spec(), f) {
            Some(c) => Err(c),
            None => rx_outcome(s0, f),
        },
        forall|j: u64| #[trigger] s1.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s1, f, j),
        forall|j: u64| #[trigger] s1.rx_window(j) == s0.rx_window(j),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
        forall|j: u64| #[trigger] s1.send_reset(j) && !s0.send_reset(j) ==> r is Ok && f is StopSending
            && frame_stream_id(f) == Some(j),
        r is Err ==> n == Seq::<SpecStreamEvent>::empty(),
        r is Ok ==> n == frame_events(s0, s1, f),
        send_kept(s0, s1, n),
        forall|x: u64| #[trigger] s1.is_released(x) == s0.is_released(x),
    ensures
        peer_step(s0, s1, n),
{
    s1.lemma_rx_history();
    assert forall|j: u64| #![trigger s1.rx_spec(j)] s1.rx_spec(j).events == s0.rx_spec(j).events && s1.rx_spec(j).taken
        == s0.rx_spec(j).taken && s1.rx_spec(j).stop_ev == (s0.rx_spec(j).stop_ev || (j % 4 == 0 && stop_count(n, j)
        == 1)) by {
        assert(s1.rx_trace(j) == rx_trace_after(s0, f, r, j) + stop_ins(s0, s1, f, j));
        assert(rx_trace_after(s0, f, r, j) == s0.rx_trace(j));
        if stop_ins(s0, s1, f, j).len() > 0 {
            assert(s1.rx_trace(j) =~= s0.rx_trace(j).push(SpecRecvIn::PeerStop));
            lemma_recv_push(j, s0.rx_window(j), s0.rx_trace(j), SpecRecvIn::PeerStop);
            lemma_stop_ev_push(j, s0.rx_window(j), s0.rx_trace(j), SpecRecvIn::PeerStop);
            assert(s1.rx_spec(j).err is None);
            assert(n =~= seq![SpecStreamEvent::StopSending { id: j, code: f->StopSending_error_code }]);
            lemma_stop_count_one(n[0], j);
            assert(stop_count(n, j) == 1);
        } else {
            assert(s1.rx_trace(j) =~= s0.rx_trace(j));
            if r is Ok && f is StopSending && s1.send_reset(j) && !s0.send_reset(j) {
                assert(j % 4 != 0);
            } else if n.len() > 0 {
                assert(n =~= seq![n[0]]);
                lemma_stop_count_one(n[0], j);
                assert(stop_count(n, j) == 0);
            }
        }
    }
    assert forall|x: u64| #[trigger]
        stop_count(n, x) <= 1 && (stop_count(n, x) == 1 ==> !s0.send_reset(x) && s1.send_reset(x) && (x % 4 == 0
            || x % 4 == 3)) by {
        if n.len() > 0 {
            assert(n =~= seq![n[0]]);
            lemma_stop_count_one(n[0], x);
        }
    }
    assert forall|k: int| 0 <= k < n.len() implies rx_event_id(#[trigger] n[k]) is None by {}
    lemma_peer_step_quiet(s0, s1, n);
}

/// `deliver_at_head`'s QS-4 facts: only stream `x`'s receive history grows, by exactly the events appended.
pub(super) open spec fn head_step(s0: Streams, s1: Streams, x: u64, ev0: Seq<StreamEvent>, ev1: Seq<StreamEvent>) -> bool {
    &&& forall|j: u64| j != x ==> #[trigger] s1.rx_spec(j) == s0.rx_spec(j)
    &&& s1.rx_spec(x).events == s0.rx_spec(x).events + ev_pushed(ev0, ev1)
    &&& ev_appended(ev0, ev1)
    &&& s1.rx_spec(x).taken == s0.rx_spec(x).taken
    &&& s1.rx_spec(x).stop_ev == s0.rx_spec(x).stop_ev
    &&& rx_part_kept(s0.rx_spec(x), s1.rx_spec(x))
    &&& rx_judges_same(s0.rx_spec(x), s1.rx_spec(x))
}

/// `head_step` from the entry's receiving part before (`r0`) and after (`r1`) `deliver_entry`, if it has one.
pub(super) proof fn lemma_head_step(
    s0: Streams,
    s1: Streams,
    x: u64,
    r0: RecvStream,
    r1: RecvStream,
    ev0: Seq<StreamEvent>,
    ev1: Seq<StreamEvent>,
    has: bool,
)
    requires
        qs4_head_kept(s0, s1),
        forall|j: u64| j != x ==> #[trigger] s1.rx_spec(j) == s0.rx_spec(j),
        has ==> {
            &&& s0.rx_trace(x) == r0.trace()
            &&& s1.rx_trace(x) == r1.trace()
            &&& r0.id_spec() == x
            &&& r1.id_spec() == x
            &&& r0.window_spec() == s0.rx_window(x)
            &&& r1.window_spec() == r0.window_spec()
            &&& event_views(ev1) == event_views(ev0) + r1.rfc().events.skip(r0.rfc().events.len() as int)
            &&& r0.rfc().events.is_prefix_of(r1.rfc().events)
            &&& r1.rfc().taken == r0.rfc().taken
            &&& r1.rfc().stop_ev == r0.rfc().stop_ev
            &&& rx_part_kept(r0.rfc(), r1.rfc())
            &&& rx_judges_same(r0.rfc(), r1.rfc())
        },
        has || (ev1 == ev0 && s1.rx_trace(x) == s0.rx_trace(x)),
    ensures
        head_step(s0, s1, x, ev0, ev1),
{
    assert(event_views(ev0).len() == ev0.len());
    assert(s1.rx_window(x) == s0.rx_window(x));
    if has {
        assert(s0.rx_spec(x) == r0.rfc());
        assert(s1.rx_spec(x) == r1.rfc());
        assert(ev_pushed(ev0, ev1) =~= r1.rfc().events.skip(r0.rfc().events.len() as int));
        assert(s1.rx_spec(x).events =~= s0.rx_spec(x).events + ev_pushed(ev0, ev1));
        assert(event_views(ev1) =~= event_views(ev0) + ev_pushed(ev0, ev1));
    } else {
        assert(ev_pushed(ev0, ev1) =~= Seq::<SpecStreamEvent>::empty());
        assert(s1.rx_spec(x).events =~= s0.rx_spec(x).events + ev_pushed(ev0, ev1));
        assert(event_views(ev1) =~= event_views(ev0) + ev_pushed(ev0, ev1));
    }
}

/// `deliver_some`: its head's step (`head_step`), then `gc`, is a step.
pub(super) proof fn lemma_deliver_step(s0: Streams, s2: Streams, s1: Streams, x: u64, ev0: Seq<StreamEvent>, ev1: Seq<StreamEvent>)
    requires
        s1.wf(),
        head_step(s0, s2, x, ev0, ev1),
        qs4_head_kept(s0, s2),
        told_same(s0, s2),
        turn_served(s0, s2),
        qs4_kept(s2, s1),
        tidy_kept(s0, s1),
        s1.resets == s0.resets,
        grants_kept(s0, s2),
        grants_kept(s2, s1),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s2.rx_trace(j),
        forall|j: u64| #[trigger] s2.is_removed(j) ==> s1.is_removed(j),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
    ensures
        told_same(s0, s1),
        turn_served(s0, s1),
        peer_step(s0, s1, ev_pushed(ev0, ev1)),
        peer_limits_kept(s0, s1),
        hist_served(s0, s1),
        rx_judges_kept(s0, s1),
        local_uni_kept(s0, s1),
{
    lemma_grants_trans(s0, s2, s1);
    lemma_rx_same(s2, s1);
    lemma_turn_same(s2, s1);
    lemma_served_then(s0, s2, s1);
    lemma_core_same(s0, s1);
    lemma_records_same(s0, s1, ev_pushed(ev0, ev1));
    assert forall|j: u64| #[trigger] s1.rx_spec(j).taken == s0.rx_spec(j).taken && s1.rx_spec(j).stop_ev
        == s0.rx_spec(j).stop_ev by {
        assert(s1.rx_spec(j) == s2.rx_spec(j));
    }
    assert forall|j: u64| rx_judges_same(s0.rx_spec(j), #[trigger] s1.rx_spec(j)) by {
        assert(s1.rx_spec(j) == s2.rx_spec(j));
    }
    lemma_peer_step_one(s0, s1, x, ev_pushed(ev0, ev1));
}

/// Nothing delivered: the state and the events as they were make a step.
pub(super) proof fn lemma_deliver_none(s0: Streams, ev0: Seq<StreamEvent>)
    requires
        s0.wf(),
    ensures
        peer_step(s0, s0, ev_pushed(ev0, ev0)),
        ev_appended(ev0, ev0),
        peer_limits_kept(s0, s0),
        hist_served(s0, s0),
{
    lemma_turn_refl(s0);
    lemma_hist_same(s0, s0, ISet::empty());
    assert(ev_pushed(ev0, ev0) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(ev0) + ev_pushed(ev0, ev0) =~= event_views(ev0));
    lemma_tidy_refl(s0);
    lemma_records_same(s0, s0, ev_pushed(ev0, ev0));
    lemma_stop_fresh_none(s0, s0, ev_pushed(ev0, ev0));
    lemma_peer_step_quiet(s0, s0, ev_pushed(ev0, ev0));
}

/// An op that changes no receive trace and no FIN or reset record (the ACK, loss and flush paths) is a step that
/// pushes nothing.
pub(super) proof fn lemma_quiet_step(s0: Streams, s1: Streams)
    requires
        s1.wf(),
        qs4_rest(s0, s1),
        tidy_kept(s0, s1),
        grants_kept(s0, s1),
        s1.resets == s0.resets,
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
        got_kept(s0, s1),
    ensures
        peer_quiet(s0, s1),
{
    reveal(peer_quiet);
    lemma_rx_same(s0, s1);
    lemma_records_same(s0, s1, Seq::<SpecStreamEvent>::empty());
    lemma_stop_fresh_none(s0, s1, Seq::<SpecStreamEvent>::empty());
    lemma_peer_step_quiet(s0, s1, Seq::<SpecStreamEvent>::empty());
    lemma_turn_same(s0, s1);
    lemma_hist_same(s0, s1, ISet::empty());
}

/// `stop_sending`: a local STOP_SENDING input sets the receiving part's flag and nothing else (RFC 9000 §3.5), so
/// no receive history changes.
pub(super) proof fn lemma_stop_step(s0: Streams, s1: Streams, id: u64, code: u64)
    requires
        s1.wf(),
        qs4_kept(s0, s1),
        tidy_kept(s0, s1),
        grants_kept(s0, s1),
        s1.resets == s0.resets,
        forall|j: u64| j != id ==> #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        s1.rx_trace(id) == s0.rx_trace(id) || s1.rx_trace(id) == s0.rx_trace(id).push(SpecRecvIn::Stop { code }),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
    ensures
        peer_stopped(s0, s1, id),
{
    reveal(peer_stopped);
    lemma_recv_push(id, s0.rx_window(id), s0.rx_trace(id), SpecRecvIn::Stop { code });
    lemma_credited_push(id, s0.rx_window(id), s0.rx_trace(id), SpecRecvIn::Stop { code });
    lemma_stop_ev_push(id, s0.rx_window(id), s0.rx_trace(id), SpecRecvIn::Stop { code });
    assert forall|j: u64| #[trigger] s1.rx_spec(j).events == s0.rx_spec(j).events && s1.rx_spec(j).taken
        == s0.rx_spec(j).taken && s1.rx_spec(j).stop_ev == s0.rx_spec(j).stop_ev by {
        assert(s1.rx_window(j) == s0.rx_window(j));
    }
    lemma_records_same(s0, s1, Seq::<SpecStreamEvent>::empty());
    lemma_stop_fresh_none(s0, s1, Seq::<SpecStreamEvent>::empty());
    lemma_peer_step_quiet(s0, s1, Seq::<SpecStreamEvent>::empty());
    lemma_ins_push(id, s0.rx_window(id), s0.rx_trace(id), SpecRecvIn::Stop { code });
    assert forall|j: u64| rx_part_same(s0.rx_spec(j), #[trigger] s1.rx_spec(j)) && stop_moved(s0.rx_spec(j).stop, s1.rx_spec(j).stop, Some(id)
        == Some(j)) by {
        assert(s1.rx_window(j) == s0.rx_window(j));
    }
    assert forall|j: u64| part_on(s0.rx_spec(j), #[trigger] s1.rx_spec(j)) by {
        assert(s1.rx_window(j) == s0.rx_window(j));
        lemma_part_on_push(id, s0.rx_window(id), s0.rx_trace(id), SpecRecvIn::Stop { code });
    }
    lemma_turn_on(s0, s1);
    lemma_hist_stop(s0, s1, ISet::empty(), Some(id));
}

/// `peer_quiet` of `stop_sending`, which may stop reading stream `id`.
#[verifier::opaque]
pub open spec fn peer_stopped(s0: Streams, s1: Streams, id: u64) -> bool {
    &&& peer_step(s0, s1, Seq::<SpecStreamEvent>::empty())
    &&& peer_limits_kept(s0, s1)
    &&& rx_judges_kept(s0, s1)
    &&& local_uni_kept(s0, s1)
    &&& grants_kept(s0, s1)
    &&& hist_by(s0, s1, ISet::empty(), None, ISet::empty(), Some(id))
    &&& told_same(s0, s1)
}

pub proof fn lemma_peer_stopped(s0: Streams, s1: Streams, id: u64)
    requires
        peer_stopped(s0, s1, id),
    ensures
        peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
        peer_limits_kept(s0, s1),
        rx_judges_kept(s0, s1),
        local_uni_kept(s0, s1),
        grants_kept(s0, s1),
        hist_by(s0, s1, ISet::empty(), None, ISet::empty(), Some(id)),
        told_same(s0, s1),
{
    reveal(peer_stopped);
}

/// A step that appends nothing and keeps the peer limits (the ACK, loss and application ops), as one opaque fact so
/// callers' contexts stay small; `lemma_peer_quiet` opens it.
#[verifier::opaque]
pub open spec fn peer_quiet(s0: Streams, s1: Streams) -> bool {
    &&& peer_step(s0, s1, Seq::<SpecStreamEvent>::empty())
    &&& peer_limits_kept(s0, s1)
    &&& rx_judges_kept(s0, s1)
    &&& local_uni_kept(s0, s1)
    &&& hist_quiet(s0, s1)
    &&& grants_kept(s0, s1)
    &&& got_kept(s0, s1)
}

pub proof fn lemma_peer_quiet(s0: Streams, s1: Streams)
    requires
        peer_quiet(s0, s1),
    ensures
        peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
        peer_limits_kept(s0, s1),
        hist_quiet(s0, s1),
        rx_judges_kept(s0, s1),
        local_uni_kept(s0, s1),
        grants_kept(s0, s1),
        got_kept(s0, s1),
{
    reveal(peer_quiet);
}

/// QS-4b: `write` (`fin`: the stream whose FIN it wrote) and `reset` (`rst`: the stream it reset): a step that appends
/// nothing, keeps the peer limits, and may end the op's own stream's sending part, as one opaque fact
/// (`lemma_peer_app` opens it).
#[verifier::opaque]
pub open spec fn peer_app(s0: Streams, s1: Streams, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>) -> bool {
    &&& peer_step_by(s0, s1, Seq::<SpecStreamEvent>::empty(), fin, rst)
    &&& peer_limits_kept(s0, s1)
    &&& rx_judges_kept(s0, s1)
    &&& local_uni_grew(s0, s1)
    &&& hist_step(s0, s1, ISet::empty(), w)
    &&& grants_kept(s0, s1)
    &&& told_same(s0, s1)
}

pub proof fn lemma_peer_app(s0: Streams, s1: Streams, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
    requires
        peer_app(s0, s1, fin, rst, w),
    ensures
        peer_step_by(s0, s1, Seq::<SpecStreamEvent>::empty(), fin, rst),
        peer_limits_kept(s0, s1),
        hist_step(s0, s1, ISet::empty(), w),
        rx_judges_kept(s0, s1),
        local_uni_grew(s0, s1),
        grants_kept(s0, s1),
        told_same(s0, s1),
{
    reveal(peer_app);
}

/// `peer_app` followed by `peer_quiet` (`write` then `flush`) is `peer_app`.
pub proof fn lemma_peer_app_quiet(s0: Streams, s1: Streams, s2: Streams, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
    requires
        peer_app(s0, s1, fin, rst, w),
        peer_quiet(s1, s2),
        told_same(s1, s2),
    ensures
        peer_app(s0, s2, fin, rst, w),
{
    lemma_tidy_after(s0, s1, s2);
    reveal(peer_app);
    reveal(peer_quiet);
    lemma_hist_trans(s0, s1, s2, ISet::empty(), ISet::empty(), ISet::empty(), w, None);
    lemma_grants_trans(s0, s1, s2);
    lemma_peer_step_by_trans(s0, s1, s2, Seq::<SpecStreamEvent>::empty(), Seq::<SpecStreamEvent>::empty(), fin, rst);
    assert(Seq::<SpecStreamEvent>::empty() + Seq::<SpecStreamEvent>::empty() =~= Seq::<SpecStreamEvent>::empty());
}

/// A quiet step is an app step that ends nothing.
pub proof fn lemma_quiet_app(s0: Streams, s1: Streams, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
    requires
        peer_quiet(s0, s1),
        told_same(s0, s1),
        w matches Some(d) ==> d.1.len() == 0,
    ensures
        peer_app(s0, s1, fin, rst, w),
{
    reveal(peer_app);
    reveal(peer_quiet);
    lemma_hist_empty_write(s0, s1, w);
    lemma_peer_step_by(s0, s1, Seq::<SpecStreamEvent>::empty(), fin, rst);
}

/// QS-4b: an application op (`write`, `reset`) that changes no receive trace, keeps the peer limits, and grows the FIN
/// records only by `fin` and the reset records only by `rst`.
pub(super) proof fn lemma_app_step(s0: Streams, s1: Streams, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
    requires
        s1.wf(),
        qs4_rx_kept(s0, s1),
        tidy_kept(s0, s1),
        told_same(s0, s1),
        local_uni_grew(s0, s1),
        grants_kept(s0, s1),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
        s0.fins@.fins.subset_of(s1.fins@.fins),
        forall|x: u64| #[trigger] s1.fins@.fins.contains(x) ==> s0.fins@.fins.contains(x) || fin == Some(x),
        codes_kept(s0, s1),
        stops_from(s0, s1, ISet::empty()),
        forall|x: u64| #[trigger] s1.resets@.contains_key(x) ==> s0.resets@.contains_key(x) || rst == Some(x),
        s1.released == s0.released,
        forall|x: u64| #[trigger] s1.wrote(x) == s0.wrote(x) + write_on(w, x),
        w is None ==> s1.tx_hist() == s0.tx_hist(),
    ensures
        peer_app(s0, s1, fin, rst, w),
{
    reveal(peer_app);
    reveal(peer_step_by);
    assert(hist_step(s0, s1, ISet::empty(), w)) by {
        lemma_rx_same(s0, s1);
        lemma_turn_same(s0, s1);
        lemma_hist_app(s0, s1, w);
    }
    let n = Seq::<SpecStreamEvent>::empty();
    lemma_rx_same(s0, s1);
    s1.lemma_rx_history();
    s1.lemma_tx_history();
    lemma_rx_of_none(n);
    lemma_stop_fresh_none(s0, s1, n);
    assert forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x) by {
        assert(s0.rx_spec(x).events + rx_of(n, x) =~= s0.rx_spec(x).events);
    }
    assert forall|x: u64| #[trigger] s0.fin_sent(x) implies s1.fin_sent(x) by {
        assert(s0.fins@.fins.contains(x));
    }
    assert forall|x: u64| #[trigger] s0.send_reset(x) implies s1.send_reset(x) by {
        assert(s0.reset_code(x) is Some && s1.reset_code(x) == s0.reset_code(x));
    }
}

} // verus!
