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

/// QS-4's step relation: one Streams op from `s0` to `s1` that pushed `n` (the views of the events it appended).
/// - Each stream's receive history grows by exactly its events in `n` (so each pushed receive event is its stream's
///   next RFC 9000 §3.2 event, and a stream whose receiving part became terminal had its terminal event in `n`).
/// - Removal is permanent, and a removed stream's receiving part is terminal: it leaves the open set only after its
///   terminal event was pushed, in this op or an earlier one.
/// - Every receive event in `n` names a peer stream under `s0`'s limit.
#[verifier::opaque]
pub open spec fn peer_step(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>) -> bool {
    &&& forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x)
    &&& forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x)
    &&& forall|x: u64| #[trigger] s1.is_removed(x) ==> s1.rx_ended(x)
    &&& forall|k: int| 0 <= k < n.len() ==> #[trigger] push_ok(s0, n[k])
}

/// Both peer limits as in `s0` (every op but `poll_frames`, which commits a MAX_STREAMS).
pub open spec fn peer_limits_kept(s0: Streams, s1: Streams) -> bool {
    &&& s1.peer_limit(true) == s0.peer_limit(true)
    &&& s1.peer_limit(false) == s0.peer_limit(false)
}

/// What every internal `&mut` fn on the frame, delivery, ACK and application paths keeps, for `peer_step`: the receive
/// windows (`rx_spec`'s) and the peer limits.
pub(super) open spec fn qs4_kept(s0: Streams, s1: Streams) -> bool {
    &&& s1.rx_bidi == s0.rx_bidi
    &&& s1.rx_uni == s0.rx_uni
    &&& s1.ids.peer_limit_spec(true) == s0.ids.peer_limit_spec(true)
    &&& s1.ids.peer_limit_spec(false) == s0.ids.peer_limit_spec(false)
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

    /// (a): the open peer streams of each type are within the room, and the room within our `initial_max_streams_*`
    /// (RFC 9000 §4.6: MAX_STREAMS credit is returned only as streams are removed, `peer_side_ok`).
    pub proof fn lemma_peer_room(&self)
        requires
            self.wf(),
        ensures
            forall|b: bool|
                {
                    &&& #[trigger] self.peer_room(b).len() <= self.init_max_streams(b) <= MAX_LOCAL_STREAMS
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
                &&& #[trigger] self.peer_room(b).len() <= self.init_max_streams(b) <= MAX_LOCAL_STREAMS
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

    proof fn lemma_peer_room_one(&self, b: bool)
        requires
            self.wf(),
        ensures
            self.peer_room(b).len() <= self.init_max_streams(b) <= MAX_LOCAL_STREAMS,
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

    /// Each stream's receive history is a well-formed RFC 9000 §3.2 event sequence of that stream (terminal event only
    /// last), its receiving part is terminal exactly when the history ends with one, and a stream with any history is
    /// a peer stream we let the peer open (under the limit we sent).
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
    {
        reveal(wf_limits);
        reveal(wf_flow);
        reveal(wf_send_buf);
        reveal(wf_entries);
        self.lemma_wf();
        self.ids.lemma_wf();
        assert forall|x: u64| #[trigger]
            recv_events_ok(self.rx_spec(x).events, x) && (self.rx_ended(x) <==> (self.rx_spec(x).events.len() > 0
                && ends_stream(self.rx_spec(x).events.last()))) by {
            lemma_recv_inv(x, self.rx_window(x), self.rx_trace(x));
        }
        assert forall|x: u64| #[trigger] self.rx_spec(x).events.len() > 0 implies self.ids_spec().peer_created_spec(x)
            && (x % 4 == 0 || x % 4 == 2) && x / 4 < self.peer_limit(x % 4 == 0) by {
            if !self.rtr@.contains_key(x) {
                assert(self.rx_trace(x) == Seq::<SpecRecvIn>::empty());
                assert(self.rx_spec(x) == recv_init(self.rx_window(x)));
            }
            assert(self.ids.peer_side_ok(x % 4 == 0));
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

proof fn lemma_kset_has(c: u64, n: nat, x: u64)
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

proof fn lemma_kset(c: u64, n: nat)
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
spec fn ent_ids(s: Seq<Entry>, c: u64) -> Set<u64>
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

proof fn lemma_ent_ids_has(s: Seq<Entry>, c: u64, x: u64)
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

proof fn lemma_rx_of_add(a: Seq<SpecStreamEvent>, b: Seq<SpecStreamEvent>, x: u64)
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
}

/// A step that leaves every receive history as it was and pushes no receive event (it may push StopSending events).
pub proof fn lemma_peer_step_quiet(s0: Streams, s1: Streams, n: Seq<SpecStreamEvent>)
    requires
        s1.wf(),
        forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events,
        forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x),
        forall|k: int| 0 <= k < n.len() ==> rx_event_id(#[trigger] n[k]) is None,
    ensures
        peer_step(s0, s1, n),
{
    reveal(peer_step);
    s1.lemma_rx_history();
    lemma_rx_of_none(n);
    assert forall|x: u64| #[trigger] s1.rx_spec(x).events == s0.rx_spec(x).events + rx_of(n, x) by {
        assert(s0.rx_spec(x).events + rx_of(n, x) =~= s0.rx_spec(x).events);
    }
    assert forall|k: int| 0 <= k < n.len() implies #[trigger] push_ok(s0, n[k]) by {}
}

/// A step that appends `n` to stream `x`'s receive history and leaves every other one as it was.
pub proof fn lemma_peer_step_one(s0: Streams, s1: Streams, x: u64, n: Seq<SpecStreamEvent>)
    requires
        s1.wf(),
        peer_limits_kept(s0, s1),
        forall|j: u64| j != x ==> #[trigger] s1.rx_spec(j).events == s0.rx_spec(j).events,
        s1.rx_spec(x).events == s0.rx_spec(x).events + n,
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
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
        qs4_kept(s0, s1),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
    ensures
        forall|j: u64| #[trigger] s1.rx_spec(j) == s0.rx_spec(j),
{
    assert forall|j: u64| #[trigger] s1.rx_spec(j) == s0.rx_spec(j) by {
        assert(s1.rx_window(j) == s0.rx_window(j));
    }
}

/// One frame (`on_frame`'s `post_rest`) is a step: its events extend its own stream's receive history, the frame's
/// `rx_trace_after` (RFC 9000 §3.2), or are a StopSending event, which no receive history holds.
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
        post_rest(s0, s1, f, event_views(ev0), event_views(ev1), r),
        qs4_kept(s0, s1),
    ensures
        peer_step(s0, s1, ev_pushed(ev0, ev1)),
        ev_appended(ev0, ev1),
        peer_limits_kept(s0, s1),
{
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
    if f is StopSending || frame_stream_id(f) is None || r is Err {
        assert forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j) by {
            assert(s1.rx_trace(j) == rx_trace_after(s0, f, r, j));
        }
        lemma_rx_same(s0, s1);
        assert forall|k: int| 0 <= k < n.len() implies rx_event_id(#[trigger] n[k]) is None by {}
        lemma_peer_step_quiet(s0, s1, n);
    } else {
        let x = frame_stream_id(f)->0;
        let u = if frame_recv_in(f) is Some && !s0.is_removed(x) {
            frame_recv_ins(f)
        } else {
            Seq::<SpecRecvIn>::empty()
        };
        assert(s1.rx_trace(x) == rx_trace_after(s0, f, r, x));
        assert(s1.rx_trace(x) =~= s0.rx_trace(x) + u);
        lemma_recv_ext(x, s0.rx_window(x), s0.rx_trace(x), u);
        let h0 = s0.rx_spec(x).events;
        let h1 = s1.rx_spec(x).events;
        assert(n == h1.skip(h0.len() as int));
        assert(h1 =~= h0 + n);
        assert forall|j: u64| j != x implies #[trigger] s1.rx_spec(j).events == s0.rx_spec(j).events by {
            assert(s1.rx_trace(j) == rx_trace_after(s0, f, r, j));
        }
        lemma_peer_step_one(s0, s1, x, n);
    }
}

/// `deliver_at_head`'s QS-4 facts: only stream `x`'s receive history grows, by exactly the events appended.
pub(super) open spec fn head_step(s0: Streams, s1: Streams, x: u64, ev0: Seq<StreamEvent>, ev1: Seq<StreamEvent>) -> bool {
    &&& forall|j: u64| j != x ==> #[trigger] s1.rx_spec(j).events == s0.rx_spec(j).events
    &&& s1.rx_spec(x).events == s0.rx_spec(x).events + ev_pushed(ev0, ev1)
    &&& ev_appended(ev0, ev1)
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
        qs4_kept(s0, s1),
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
        qs4_kept(s0, s2),
        qs4_kept(s2, s1),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s2.rx_trace(j),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
    ensures
        peer_step(s0, s1, ev_pushed(ev0, ev1)),
        peer_limits_kept(s0, s1),
{
    lemma_rx_same(s2, s1);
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
{
    assert(ev_pushed(ev0, ev0) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(ev0) + ev_pushed(ev0, ev0) =~= event_views(ev0));
    lemma_peer_step_quiet(s0, s0, ev_pushed(ev0, ev0));
}

/// An op that changes no receive trace (the ACK, loss and application paths) is a step that pushes nothing.
pub(super) proof fn lemma_quiet_step(s0: Streams, s1: Streams)
    requires
        s1.wf(),
        qs4_kept(s0, s1),
        forall|j: u64| #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
    ensures
        peer_quiet(s0, s1),
{
    reveal(peer_quiet);
    lemma_rx_same(s0, s1);
    lemma_peer_step_quiet(s0, s1, Seq::<SpecStreamEvent>::empty());
}

/// `stop_sending`: a local STOP_SENDING input sets the receiving part's flag and nothing else (RFC 9000 §3.5), so
/// no receive history changes.
pub(super) proof fn lemma_stop_step(s0: Streams, s1: Streams, id: u64)
    requires
        s1.wf(),
        qs4_kept(s0, s1),
        forall|j: u64| j != id ==> #[trigger] s1.rx_trace(j) == s0.rx_trace(j),
        s1.rx_trace(id) == s0.rx_trace(id) || s1.rx_trace(id) == s0.rx_trace(id).push(SpecRecvIn::Stop),
        forall|j: u64| #[trigger] s0.is_removed(j) ==> s1.is_removed(j),
    ensures
        peer_quiet(s0, s1),
{
    reveal(peer_quiet);
    lemma_recv_push(id, s0.rx_window(id), s0.rx_trace(id), SpecRecvIn::Stop);
    assert forall|j: u64| #[trigger] s1.rx_spec(j).events == s0.rx_spec(j).events by {
        assert(s1.rx_window(j) == s0.rx_window(j));
    }
    lemma_peer_step_quiet(s0, s1, Seq::<SpecStreamEvent>::empty());
}

/// A step that appends nothing and keeps the peer limits (the ACK, loss and application ops), as one opaque fact so
/// callers' contexts stay small; `lemma_peer_quiet` opens it.
#[verifier::opaque]
pub open spec fn peer_quiet(s0: Streams, s1: Streams) -> bool {
    peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()) && peer_limits_kept(s0, s1)
}

pub proof fn lemma_peer_quiet(s0: Streams, s1: Streams)
    requires
        peer_quiet(s0, s1),
    ensures
        peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
        peer_limits_kept(s0, s1),
{
    reveal(peer_quiet);
}

} // verus!
