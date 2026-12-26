//! No stream waits for ever behind the others (docs/master-theorem.md, E6): how many deliveries byte `n` of a stream is away from being
//! handed to the application (`turns_left`). `deliver_some` serves the queue's head and puts it back at the tail, so a stream's next visit
//! is its place in the queue away, and each visit hands over `B_PUMP` bytes. No op raises that number (`turn_by`, a clause of `hist_by`:
//! others only join behind), and each delivery lowers it (`turn_served`). It is at most `TURNS_MOST` (`lemma_turns_most`), whatever the
//! other streams receive.
use super::*;
use crate::conn::B_PUMP;

verus! {

/// Byte `n` came in order and is not handed over, or the end at `n` is there and is not.
pub open spec fn to_read(r: SpecRecv, n: nat) -> bool {
    &&& !terminal(r.state)
    &&& r.delivered <= n
    &&& n < rfc_contiguous(rfc_received(r.ins)) || r.state is DataRecvd && r.final_size == Some(n)
}

/// Byte `n` was handed over, or the stream is over.
pub open spec fn was_read(r: SpecRecv, n: nat) -> bool {
    terminal(r.state) || r.delivered > n
}

/// The most `turns_left` is: nine visits to a stream (a window of 64 KiB and its end), each behind every other stream.
pub const TURNS_MOST: u64 = 1007;

impl Streams {
    /// How many streams the queue serves before `x`. One that is not in it joins behind all.
    pub closed spec fn place(&self, x: u64) -> nat {
        if self.q@.contains(x) {
            self.q@.index_of(x) as nat
        } else {
            IDQ_CAP as nat
        }
    }

    /// The deliveries before byte `n` of stream `x` is handed over: the visits to `x` still to come, each a round of the queue.
    pub open spec fn turns_left(&self, x: u64, n: nat) -> nat {
        ((n - self.rx_spec(x).delivered) as nat / B_PUMP as nat) * (IDQ_CAP as nat + 1) + self.place(x)
    }
}

/// `turn_by` of byte `n` of stream `x`.
pub open spec fn turn_one(s0: Streams, s1: Streams, x: u64, n: nat) -> bool {
    to_read(s0.rx_spec(x), n) && !was_read(s1.rx_spec(x), n) ==> to_read(s1.rx_spec(x), n) && s1.turns_left(x, n) <= s0.turns_left(x, n)
}

/// What was handed over is, and what is over stays so.
pub open spec fn part_up(a: SpecRecv, b: SpecRecv) -> bool {
    a.delivered <= b.delivered && (terminal(a.state) ==> terminal(b.state))
}

/// A stream closed and dropped stays so.
pub open spec fn removed_stay(s0: Streams, s1: Streams) -> bool {
    forall|x: u64| #[trigger] s0.is_removed(x) ==> s1.is_removed(x)
}

/// What waited to be handed over is no further from it, if it still waits.
#[verifier::opaque]
pub open spec fn turn_by(s0: Streams, s1: Streams) -> bool {
    &&& removed_stay(s0, s1)
    &&& forall|x: u64| part_up(s0.rx_spec(x), #[trigger] s1.rx_spec(x))
    &&& forall|x: u64, n: nat| #[trigger] turn_one(s0, s1, x, n)
}

/// `turn_served` of byte `n` of stream `x`.
pub open spec fn turn_down(s0: Streams, s1: Streams, x: u64, n: nat) -> bool {
    to_read(s0.rx_spec(x), n) && s0.rx_spec(x).taken == s0.rx_spec(x).events.len() && !was_read(s1.rx_spec(x), n) ==> to_read(s1.rx_spec(x), n)
        && s1.turns_left(x, n) < s0.turns_left(x, n)
}

/// A delivery: what waited, with nothing of its stream left for the application to take, is nearer. (A stream whose last bytes the
/// application has not taken has no turn: it leaves the queue, and joins it again behind all once they are taken.)
#[verifier::opaque]
pub open spec fn turn_served(s0: Streams, s1: Streams) -> bool {
    &&& removed_stay(s0, s1)
    &&& forall|x: u64| part_up(s0.rx_spec(x), #[trigger] s1.rx_spec(x))
    &&& forall|x: u64, n: nat| #[trigger] turn_down(s0, s1, x, n)
}

/// The queue `q1` is `q0` with more behind.
pub open spec fn line_kept(q0: Seq<u64>, q1: Seq<u64>) -> bool {
    &&& q0.len() <= q1.len()
    &&& forall|i: int| #![trigger q0[i]] #![trigger q1[i]] 0 <= i < q0.len() ==> q1[i] == q0[i]
}

/// A receiving part after an op that does not serve the queue: it holds what it held, handed over as far or further, unless it is over.
pub open spec fn part_on(a: SpecRecv, b: SpecRecv) -> bool {
    &&& part_up(a, b)
    &&& terminal(b.state) || {
        &&& a.ins.is_prefix_of(b.ins)
        &&& a.state is DataRecvd ==> b.state is DataRecvd && b.final_size == a.final_size
    }
}

pub proof fn lemma_turn_refl(s: Streams)
    ensures
        turn_by(s, s),
{
    reveal(turn_by);
}

pub proof fn lemma_turn_trans(s0: Streams, s1: Streams, s2: Streams)
    requires
        turn_by(s0, s1),
        turn_by(s1, s2),
    ensures
        turn_by(s0, s2),
{
    reveal(turn_by);
    assert forall|x: u64| part_up(s0.rx_spec(x), #[trigger] s2.rx_spec(x)) by {
        assert(part_up(s0.rx_spec(x), s1.rx_spec(x)));
    }
    assert forall|x: u64, n: nat| #[trigger] turn_one(s0, s2, x, n) by {
        assert(turn_one(s0, s1, x, n) && turn_one(s1, s2, x, n));
        assert(part_up(s1.rx_spec(x), s2.rx_spec(x)));
    }
}

/// A delivery, then anything but one.
pub proof fn lemma_served_then(s0: Streams, s1: Streams, s2: Streams)
    requires
        turn_served(s0, s1),
        turn_by(s1, s2),
    ensures
        turn_served(s0, s2),
{
    reveal(turn_by);
    reveal(turn_served);
    assert forall|x: u64| part_up(s0.rx_spec(x), #[trigger] s2.rx_spec(x)) by {
        assert(part_up(s0.rx_spec(x), s1.rx_spec(x)));
    }
    assert forall|x: u64, n: nat| #[trigger] turn_down(s0, s2, x, n) by {
        assert(turn_down(s0, s1, x, n) && turn_one(s1, s2, x, n));
        assert(part_up(s1.rx_spec(x), s2.rx_spec(x)));
    }
}

/// Any input keeps what a part holds.
pub proof fn lemma_part_on_push(id: u64, w: u64, t: Seq<SpecRecvIn>, i: SpecRecvIn)
    ensures
        part_on(rfc_recv(id, w, t), rfc_recv(id, w, t.push(i))),
{
    lemma_recv_push(id, w, t, i);
    lemma_recv_inv(id, w, t);
    lemma_recv_inv(id, w, t.push(i));
    let s = rfc_recv(id, w, t);
    if s.err is None {
        reveal(rfc_recv_step);
        reveal(recv_data);
        reveal(recv_reset);
        reveal(recv_take);
        reveal(recv_deliver);
    }
}

pub proof fn lemma_part_on_trans(a: SpecRecv, b: SpecRecv, c: SpecRecv)
    requires
        part_on(a, b),
        part_on(b, c),
    ensures
        part_on(a, c),
{
    if !terminal(c.state) {
        assert(a.ins.is_prefix_of(c.ins)) by {
            assert(c.ins.subrange(0, a.ins.len() as int) =~= b.ins.subrange(0, a.ins.len() as int));
        }
    }
}

/// More received never lowers the end of what came in order.
pub proof fn lemma_more_in_order(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>)
    requires
        a.is_prefix_of(b),
    ensures
        rfc_contiguous(rfc_received(a)) <= rfc_contiguous(rfc_received(b)),
{
    lemma_received_prefix(a, b);
    lemma_contiguous_mono(rfc_received(a), rfc_received(b));
}

proof fn lemma_received_prefix(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>)
    requires
        a.is_prefix_of(b),
    ensures
        forall|k: nat| #[trigger] rfc_received(a).contains_key(k) ==> rfc_received(b).contains_key(k),
    decreases b.len(),
{
    if a.len() < b.len() {
        assert(a.is_prefix_of(b.drop_last()));
        lemma_received_prefix(a, b.drop_last());
    } else {
        assert(a =~= b);
    }
}

/// The place of an id does not move while others join behind.
proof fn lemma_line_place(q0: Seq<u64>, q1: Seq<u64>, x: u64)
    requires
        line_kept(q0, q1),
        q1.no_duplicates(),
        q0.contains(x),
    ensures
        q1.contains(x),
        q1.index_of(x) == q0.index_of(x),
        0 <= q0.index_of(x) < q0.len(),
{
    let i = q0.index_of(x);
    assert(0 <= i < q0.len() && q0[i] == x);
    assert(q1[i] == x);
    let j = q1.index_of(x);
    assert(0 <= j < q1.len() && q1[j] == x);
}

/// The queue is a queue: no id twice, no more than its slots.
proof fn lemma_wf_line(s: Streams)
    requires
        s.wf(),
    ensures
        s.q@.no_duplicates(),
        s.q@.len() <= IDQ_CAP,
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    lemma_queue_ok(s.entries@, s.q);
    lemma_qinv_facts(s.entries@, s.q@);
    s.q.lemma_len();
}

/// **Every op but a delivery**: others join behind, and nothing of a part is lost.
pub(super) proof fn lemma_turn_on(s0: Streams, s1: Streams)
    requires
        s1.wf(),
        removed_stay(s0, s1),
        line_kept(s0.q@, s1.q@),
        forall|x: u64| part_on(s0.rx_spec(x), #[trigger] s1.rx_spec(x)),
    ensures
        turn_by(s0, s1),
{
    reveal(turn_by);
    lemma_wf_line(s1);
    assert forall|x: u64| part_up(s0.rx_spec(x), #[trigger] s1.rx_spec(x)) by {
        assert(part_on(s0.rx_spec(x), s1.rx_spec(x)));
    }
    assert forall|x: u64, n: nat| #[trigger] turn_one(s0, s1, x, n) by {
        let (r0, r1) = (s0.rx_spec(x), s1.rx_spec(x));
        assert(part_on(r0, r1));
        if to_read(r0, n) && !was_read(r1, n) {
            lemma_more_in_order(r0.ins, r1.ins);
            lemma_visits_most(n, r0.delivered, r1.delivered);
            if s0.q@.contains(x) {
                lemma_line_place(s0.q@, s1.q@, x);
            }
            if s1.q@.contains(x) {
                assert(0 <= s1.q@.index_of(x) < s1.q@.len());
            }
        }
    }
}

/// An op that leaves every receiving part as it was.
pub(super) proof fn lemma_turn_same(s0: Streams, s1: Streams)
    requires
        s1.wf(),
        removed_stay(s0, s1),
        line_kept(s0.q@, s1.q@),
        forall|x: u64| #[trigger] s1.rx_spec(x) == s0.rx_spec(x),
    ensures
        turn_by(s0, s1),
{
    lemma_turn_on(s0, s1);
}

/// The bytes handed over are those of the events.
pub(super) proof fn lemma_same_delivered(s0: Streams, s1: Streams, x: u64)
    requires
        s1.rx_spec(x).events == s0.rx_spec(x).events,
    ensures
        s1.rx_spec(x).delivered == s0.rx_spec(x).delivered,
{
    let (r0, r1) = (s0.rx_spec(x), s1.rx_spec(x));
    lemma_recv_inv(x, s0.rx_window(x), s0.rx_trace(x));
    lemma_recv_inv(x, s1.rx_window(x), s1.rx_trace(x));
    assert(rfc_prefix(rfc_received(r0.ins), r0.delivered).len() == r0.delivered);
    assert(rfc_prefix(rfc_received(r1.ins), r1.delivered).len() == r1.delivered);
}

/// What `n` bytes to go are after a visit that hands over `B_PUMP`.
proof fn lemma_one_visit(n: nat, d: nat)
    requires
        d + B_PUMP <= n,
    ensures
        ((n - d) as nat / B_PUMP as nat) * (IDQ_CAP as nat + 1) == ((n - d - B_PUMP) as nat / B_PUMP as nat) * (IDQ_CAP as nat + 1) + IDQ_CAP + 1,
{
    let (a, b) = ((n - d) as nat, (n - d - B_PUMP) as nat);
    assert(a / B_PUMP as nat == b / B_PUMP as nat + 1) by (nonlinear_arith)
        requires
            a == b + B_PUMP,
            B_PUMP == 8192,
    ;
    let v = b / B_PUMP as nat;
    assert((v + 1) * (IDQ_CAP as nat + 1) == v * (IDQ_CAP as nat + 1) + (IDQ_CAP as nat + 1)) by (nonlinear_arith);
}

proof fn lemma_visits_most(n: nat, d0: nat, d1: nat)
    requires
        d0 <= d1 <= n,
    ensures
        ((n - d1) as nat / B_PUMP as nat) * (IDQ_CAP as nat + 1) <= ((n - d0) as nat / B_PUMP as nat) * (IDQ_CAP as nat + 1),
{
    let (a, b) = ((n - d1) as nat, (n - d0) as nat);
    let (u, v) = (a / B_PUMP as nat, b / B_PUMP as nat);
    assert(u <= v) by (nonlinear_arith)
        requires
            a <= b,
            B_PUMP == 8192,
            u == a / B_PUMP as nat,
            v == b / B_PUMP as nat,
    ;
    assert(u * (IDQ_CAP as nat + 1) <= v * (IDQ_CAP as nat + 1)) by (nonlinear_arith)
        requires
            u <= v,
    ;
}

/// **A delivery.** The head `x` is out of the queue, or behind all; it had `B_PUMP` bytes or all it had handed over, unless the application
/// had not taken the last ones. All others are one place nearer.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_turn_head(s0: Streams, s1: Streams, x: u64, max: nat)
    requires
        s0.wf(),
        s1.wf(),
        removed_stay(s0, s1),
        max >= B_PUMP,
        s0.q@.len() > 0 && s0.q@[0] == x,
        s1.q@ == s0.q@.drop_first() || s1.q@ == s0.q@.drop_first().push(x),
        forall|j: u64| j != x ==> #[trigger] s1.rx_spec(j) == s0.rx_spec(j),
        s1.rx_spec(x) == s0.rx_spec(x) || s1.rx_spec(x) == recv_deliver(x, s0.rx_spec(x), max),
        s1.rx_spec(x) == s0.rx_spec(x) ==> !recv_ready(s0.rx_spec(x)),
    ensures
        turn_served(s0, s1),
{
    reveal(turn_served);
    lemma_wf_line(s0);
    lemma_wf_line(s1);
    let (q0, q1) = (s0.q@, s1.q@);
    assert forall|y: u64, n: nat| #[trigger] turn_down(s0, s1, y, n) by {
        let (r0, r1) = (s0.rx_spec(y), s1.rx_spec(y));
        if to_read(r0, n) && r0.taken == r0.events.len() && !was_read(r1, n) {
            let m = rfc_received(r0.ins);
            if y == x {
                reveal(recv_deliver);
                if r0.taken == r0.events.len() {
                    lemma_recv_inv(x, s0.rx_window(x), s0.rx_trace(x));
                    assert(recv_ready(r0));
                    assert(r1 == recv_deliver(x, r0, max));
                    // it still waits, so the visit was a full one
                    let c = rfc_contiguous(m);
                    assert(recv_avail(r0) == c - r0.delivered);
                    if max >= recv_avail(r0) {
                        assert(r1.delivered == c);
                    }
                    assert(r1.events.len() == r0.events.len() + 1);
                    assert(r1.delivered >= r0.delivered + B_PUMP);
                    assert(r1.taken != r1.events.len());
                    lemma_visits_down(n, r0.delivered, r1.delivered);
                }
            } else {
                if q0.contains(y) {
                    let i = q0.index_of(y);
                    assert(0 <= i < q0.len() && q0[i] == y);
                    assert(i > 0);
                    assert(q1[i - 1] == y);
                    let j = q1.index_of(y);
                    assert(0 <= j < q1.len() && q1[j] == y);
                    assert(j == i - 1);
                } else if q1.contains(y) {
                    let j = q1.index_of(y);
                    assert(0 <= j < q1.len() && q1[j] == y);
                    if j < q0.len() - 1 {
                        assert(q0[j + 1] == y);
                    }
                }
                if r0.taken == r0.events.len() {
                    assert(recv_ready(r0)) by {
                        lemma_recv_inv(y, s0.rx_window(y), s0.rx_trace(y));
                    }
                    lemma_ready_queued(s0, y);
                }
            }
        }
    }
    assert forall|y: u64| part_up(s0.rx_spec(y), #[trigger] s1.rx_spec(y)) by {
        reveal(recv_deliver);
    }
}

proof fn lemma_visits_down(n: nat, d0: nat, d1: nat)
    requires
        d0 + B_PUMP <= d1 <= n,
    ensures
        ((n - d1) as nat / B_PUMP as nat) * (IDQ_CAP as nat + 1) + IDQ_CAP + 1 <= ((n - d0) as nat / B_PUMP as nat) * (IDQ_CAP as nat + 1),
{
    lemma_one_visit(n, d0);
    lemma_visits_most(n, (d0 + B_PUMP) as nat, d1);
}

/// A stream with something to hand over has an entry.
proof fn lemma_waits_at(s: Streams, x: u64) -> (i: int)
    requires
        s.wf(),
        !terminal(s.rx_spec(x).state),
        recv_avail(s.rx_spec(x)) > 0 || s.rx_spec(x).state is DataRecvd,
    ensures
        0 <= i < s.entries@.len(),
        s.entries@[i].id == x,
        s.entries@[i].recv matches Some(r) && r.wf() && r.rfc() == s.rx_spec(x),
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    s.ids.lemma_wf();
    let a = s.entries@;
    if !s.rtr@.contains_key(x) {
        assert(s.rx_trace(x) == Seq::<SpecRecvIn>::empty());
        reveal_with_fuel(rfc_recv, 1);
        lemma_nothing_in_order();
    }
    assert(s.rtr@.contains_key(x));
    assert(s.ids.peer_created_spec(x));
    assert(s.ids.peer_side_ok(x % 4 == 0));
    assert(!s.removed@.contains(x));
    assert(has_id(a, x));
    let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).id == x;
    assert(entry_ok(a[i], s.rx_bidi, s.rx_uni));
    i
}

/// A stream with something to hand over, and nothing of it left for the application to take, is queued.
proof fn lemma_ready_queued(s: Streams, x: u64)
    requires
        s.wf(),
        recv_ready(s.rx_spec(x)),
    ensures
        s.q@.contains(x),
{
    let i = lemma_waits_at(s, x);
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    let a = s.entries@;
    lemma_queue_ok(a, s.q);
    lemma_qinv_facts(a, s.q@);
    assert(eready(a[i]));
    assert(qd(a, x));
    lemma_queued_ids(a);
    let (u, v) = (s.q@.to_set(), queued_ids(a));
    s.q@.unique_seq_to_set();
    assert forall|y: u64| u.contains(y) implies v.contains(y) by {
        let k = choose|k: int| 0 <= k < s.q@.len() && s.q@[k] == y;
        assert(qd(a, s.q@[k]));
    }
    vstd::set_lib::lemma_subset_equality(u, v);
    assert(u.contains(x));
}

/// The ids of the queued entries.
spec fn queued_ids(s: Seq<Entry>) -> Set<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Set::empty()
    } else if s.last().queued {
        queued_ids(s.drop_last()).insert(s.last().id)
    } else {
        queued_ids(s.drop_last())
    }
}

/// They are as many as the entries queued.
proof fn lemma_queued_ids(s: Seq<Entry>)
    requires
        ids_distinct(s),
    ensures
        forall|y: u64| #[trigger] queued_ids(s).contains(y) <==> qd(s, y),
        queued_ids(s).len() == qcount(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert(ids_distinct(p)) by {
            assert forall|j: int, k: int| 0 <= j < p.len() && 0 <= k < p.len() && j != k implies (#[trigger] p[j]).id != (#[trigger] p[k]).id by {
                assert(s[j].id != s[k].id);
            }
        }
        lemma_queued_ids(p);
        let n = s.len() - 1;
        assert(!qd(p, s.last().id)) by {
            if qd(p, s.last().id) {
                let j = choose|j: int| 0 <= j < p.len() && (#[trigger] p[j]).id == s.last().id && p[j].queued;
                assert(s[j].id != s[n].id);
            }
        }
        assert forall|y: u64| #[trigger] queued_ids(s).contains(y) <==> qd(s, y) by {
            if qd(p, y) {
                let j = choose|j: int| 0 <= j < p.len() && (#[trigger] p[j]).id == y && p[j].queued;
                assert(s[j].id == y && s[j].queued);
            }
            if qd(s, y) {
                let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).id == y && s[j].queued;
                if j < n {
                    assert(p[j].id == y && p[j].queued);
                }
            }
            if s.last().queued && y == s.last().id {
                assert(s[n].id == y && s[n].queued);
            }
        }
    } else {
        assert forall|y: u64| #[trigger] queued_ids(s).contains(y) <==> qd(s, y) by {}
    }
}

/// `deliver_at_head`'s step on entry `i`, the head.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_turn_served(s0: Streams, s1: Streams, i: int, budget: nat)
    requires
        s0.wf(),
        s1.wf(),
        removed_stay(s0, s1),
        budget >= B_PUMP,
        0 <= i < s0.entries@.len(),
        s0.q@.len() > 0 && s0.q@[0] == s0.entries@[i].id,
        ({
            let x = s0.entries@[i].id;
            &&& s1.q@ == s0.q@.drop_first() || s1.q@ == s0.q@.drop_first().push(x)
            &&& forall|j: u64| j != x ==> #[trigger] s1.rx_spec(j) == s0.rx_spec(j)
            &&& s1.rx_window(x) == s0.rx_window(x)
            &&& s0.entries@[i].recv matches Some(r) ==> s0.rx_trace(x) == r.trace() && s1.rx_trace(x) == r.trace().push(SpecRecvIn::Deliver { max: budget })
            &&& s0.entries@[i].recv is None ==> s1.rx_trace(x) == s0.rx_trace(x)
        }),
    ensures
        turn_served(s0, s1),
{
    let x = s0.entries@[i].id;
    if s0.entries@[i].recv is Some {
        lemma_recv_push(x, s0.rx_window(x), s0.rx_trace(x), SpecRecvIn::Deliver { max: budget });
        lemma_no_err(s0, i);
        reveal(recv_deliver);
        assert(recv_ready(s0.rx_spec(x)) ==> s1.rx_spec(x).events.len() == s0.rx_spec(x).events.len() + 1);
    } else if recv_ready(s0.rx_spec(x)) {
        let j = lemma_waits_at(s0, x);
        lemma_ids_apart(s0, i, j);
    }
    lemma_turn_head(s0, s1, x, budget);
}

/// With an empty queue nothing waits.
pub proof fn lemma_turn_idle(s: Streams)
    requires
        s.wf(),
        !s.stream_backlog_spec(),
    ensures
        turn_served(s, s),
{
    reveal(turn_served);
    assert forall|x: u64, n: nat| #[trigger] turn_down(s, s, x, n) by {
        if to_read(s.rx_spec(x), n) && s.rx_spec(x).taken == s.rx_spec(x).events.len() {
            lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
            lemma_ready_queued(s, x);
        }
    }
}

proof fn lemma_no_err(s: Streams, i: int)
    requires
        s.wf(),
        0 <= i < s.entries@.len(),
        s.entries@[i].recv is Some,
    ensures
        s.rx_spec(s.entries@[i].id).err is None,
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
    assert(entry_ok(s.entries@[i], s.rx_bidi, s.rx_uni));
    s.entries@[i].recv->0.lemma_wf();
}

proof fn lemma_ids_apart(s: Streams, i: int, j: int)
    requires
        s.wf(),
        0 <= i < s.entries@.len(),
        0 <= j < s.entries@.len(),
        s.entries@[i].id == s.entries@[j].id,
    ensures
        i == j,
{
    reveal(wf_limits);
    reveal(wf_flow);
    reveal(wf_send_buf);
    reveal(wf_entries);
}

proof fn lemma_nothing_in_order()
    ensures
        rfc_contiguous(rfc_received(Seq::<(nat, Seq<u8>)>::empty())) == 0,
{
    let m = rfc_received(Seq::<(nat, Seq<u8>)>::empty());
    assert(!m.contains_key(0));
    lemma_contiguous_le(m, 0);
}

/// **The bound.** A stream's window is 64 KiB, so at most eight full visits come before the one that hands over what is there.
pub proof fn lemma_turns_most(s: Streams, x: u64, n: nat)
    requires
        s.wf(),
        to_read(s.rx_spec(x), n),
    ensures
        s.turns_left(x, n) <= TURNS_MOST,
{
    lemma_wf_line(s);
    let r = s.rx_spec(x);
    lemma_recv_inv(x, s.rx_window(x), s.rx_trace(x));
    let i = lemma_waits_at(s, x);
    s.entries@[i].recv->0.lemma_wf();
    let m = rfc_received(r.ins);
    let c = rfc_contiguous(m);
    lemma_contiguous_exists(m);
    if c > 0 {
        assert(m.contains_key((c - 1) as nat));
    }
    assert(n <= r.high);
    if s.q@.contains(x) {
        assert(0 <= s.q@.index_of(x) < s.q@.len());
    }
    let a = (n - r.delivered) as nat;
    let v = a / B_PUMP as nat;
    assert(v <= 8) by (nonlinear_arith)
        requires
            a <= 0x1_0000,
            v == a / B_PUMP as nat,
            B_PUMP == 8192,
    ;
    assert(v * (IDQ_CAP as nat + 1) <= 8 * (IDQ_CAP as nat + 1)) by (nonlinear_arith)
        requires
            v <= 8,
    ;
}

} // verus!
