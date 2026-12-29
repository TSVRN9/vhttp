//! One packet number space's sent records on `byteq::avl`, keyed by packet number (wt-6 D10, Task 3; QC-6): packet
//! number allocation (RFC 9000 §12.3), the records in flight as `SentRecord`s (frame descriptors, D19), an ACK range
//! split out in O(log n) (D6), the loss prefix split out in O(log n) (RFC 9002 §6.1), the store taken whole in O(1) at
//! discard (D11). Each split-out tree is a batch for `RecoveryApi::push_batch`. Every op is on the `Budget`.
use vstd::prelude::*;

// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::api::recovery::MAX_RECORDS;
#[allow(unused_imports)]
use crate::api_spec::conn_api::SpecRecord;
use crate::codes::*;
use crate::sent::SentRecord;
use byteq::avl::*;
use byteq::budget::Budget;

verus! {

// =====================================================================================================================
// The entries' invariant
// =====================================================================================================================

/// Entry `e` of a store whose next packet number is `next` and whose last send was at `tl`.
pub open spec fn ent_ok(e: (u64, SentRecord), next: u64, tl: u64) -> bool {
    &&& e.0 == e.1.pn
    &&& e.0 < next
    &&& e.1.rec_ok()
    &&& e.1.time <= tl
}

/// Send times never go down along the packet numbers (records are sent in packet number order, on a monotone clock).
pub open spec fn times_up(s: Seq<(u64, SentRecord)>) -> bool {
    forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> s[i].1.time <= s[j].1.time
}

pub open spec fn ents_ok(s: Seq<(u64, SentRecord)>, next: u64, tl: u64) -> bool {
    &&& s.len() <= MAX_RECORDS
    &&& forall|i: int| 0 <= i < s.len() ==> ent_ok(#[trigger] s[i], next, tl)
    &&& times_up(s)
}

/// Every entry's record is exact (D19), what `push_batch` and `on_discard` require of a batch.
pub open spec fn recs_ok(s: Seq<(u64, SentRecord)>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).1.rec_ok()
}

/// The record with `acked_before` set (D10: an acknowledged range lies just below it).
pub open spec fn marked(e: (u64, SentRecord)) -> (u64, SentRecord) {
    (e.0, SentRecord { acked_before: true, ..e.1 })
}

/// `s` with its first record marked.
pub open spec fn mark_first(s: Seq<(u64, SentRecord)>) -> Seq<(u64, SentRecord)> {
    if s.len() == 0 {
        s
    } else {
        s.update(0, marked(s[0]))
    }
}

/// One of the `n` entries after the first had `acked_before`.
pub open spec fn ents_marked(s: Seq<(u64, SentRecord)>, n: int) -> bool {
    exists|x: int| 1 <= x < 1 + n && (#[trigger] s[x]).1.acked_before
}

/// A store's entries once the `n` after its oldest are evicted: an `acked_before` of theirs passes to the one after them
/// (D10).
pub open spec fn evict_ents(s: Seq<(u64, SentRecord)>, n: int) -> Seq<(u64, SentRecord)> {
    if ents_marked(s, n) {
        s.take(1) + mark_first(s.skip(1 + n))
    } else {
        s.take(1) + s.skip(1 + n)
    }
}

/// Entries without the second are a store's entries again.
pub proof fn lemma_remove_ok(s: Seq<(u64, SentRecord)>, next: u64, tl: u64)
    requires
        ents_ok(s, next, tl),
        s.len() >= 2,
    ensures
        ents_ok(s.remove(1), next, tl),
{
    let n = s.remove(1);
    assert forall|x: int| 0 <= x < n.len() implies ent_ok(#[trigger] n[x], next, tl) by {
        assert(n[x] == s[if x < 1 { x } else { x + 1 }]);
    }
    assert forall|x: int, y: int| #![trigger n[x], n[y]] 0 <= x < y < n.len() implies n[x].1.time <= n[y].1.time by {
        assert(n[x] == s[if x < 1 { x } else { x + 1 }]);
        assert(n[y] == s[if y < 1 { y } else { y + 1 }]);
    }
}

/// Entries with a lot after the oldest evicted are a store's entries again.
pub proof fn lemma_evict_ok(s: Seq<(u64, SentRecord)>, next: u64, tl: u64, n: int)
    requires
        ents_ok(s, next, tl),
        0 <= n,
        s.len() >= n + 2,
    ensures
        ents_ok(evict_ents(s, n), next, tl),
{
    let m = evict_ents(s, n);
    assert forall|x: int| 0 <= x < m.len() implies #[trigger] m[x].1.time == s[if x < 1 { x } else { x + n }].1.time && ent_ok(m[x], next, tl) by {
        if x >= 1 {
            assert(s.skip(1 + n)[x - 1] == s[x + n]);
            if ents_marked(s, n) {
                assert(m[x] == mark_first(s.skip(1 + n))[x - 1]);
            }
        }
    }
    assert forall|x: int, y: int| #![trigger m[x], m[y]] 0 <= x < y < m.len() implies m[x].1.time <= m[y].1.time by {
        let xs = if x < 1 { x } else { x + n };
        let ys = if y < 1 { y } else { y + n };
        assert(m[x].1.time == s[xs].1.time);
        assert(m[y].1.time == s[ys].1.time);
    }
}

/// The view `push_batch` matches a record against (`rec_matches`, R1, R6).
pub open spec fn rec_view(p: SentRecord) -> SpecRecord {
    SpecRecord {
        pn: p.pn,
        time: p.time,
        path: p.path,
        size: p.size,
        ack_eliciting: p.ack_eliciting,
        epoch: p.epoch,
        path_datagram: p.path_datagram,
        acked_before: p.acked_before,
        frames: p.frames@,
    }
}

/// The records of a batch, as `push_batch`'s ghost `recs`.
pub open spec fn recs_view(s: Seq<(u64, SentRecord)>) -> Seq<SpecRecord> {
    s.map_values(|e: (u64, SentRecord)| rec_view(e.1))
}

/// `0 <= i <= j <= s.len()` cut `s` at range `[lo, hi]`: the keys below, in, and above it.
pub open spec fn range_cut(s: Seq<(u64, SentRecord)>, lo: u64, hi: u64, i: int, j: int) -> bool {
    &&& 0 <= i <= j <= s.len()
    &&& forall|x: int| 0 <= x < i ==> (#[trigger] s[x]).0 < lo
    &&& forall|x: int| i <= x < j ==> lo <= (#[trigger] s[x]).0 <= hi
    &&& forall|x: int| j <= x < s.len() ==> (#[trigger] s[x]).0 > hi
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# A packet is declared lost if it meets all of the following
//# conditions:
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.1
//# The RECOMMENDED initial value for the packet reordering threshold
//# (kPacketThreshold) is 3, based on best practices for TCP loss
//# detection [RFC5681] [RFC6675].
/// RFC 9002 §6.1: record `p` is lost once `la` is acknowledged at `now`: it is unacknowledged and sent before `la`, and
/// `kPacketThreshold` (3) packets before it or `delay` (the time threshold, §6.1.2) ago.
pub open spec fn lost_rec(p: SentRecord, la: u64, now: u64, delay: u64) -> bool {
    p.pn < la && (p.pn + 3 <= la || p.time + delay <= now)
}

/// The first `n` records of `s` are exactly those lost at `now` (RFC 9002 §6.1).
pub open spec fn lost_cut(s: Seq<(u64, SentRecord)>, la: u64, now: u64, delay: u64, n: int) -> bool {
    &&& 0 <= n <= s.len()
    &&& forall|x: int| 0 <= x < n ==> lost_rec(#[trigger] s[x].1, la, now, delay)
    &&& forall|x: int| n <= x < s.len() ==> !lost_rec(#[trigger] s[x].1, la, now, delay)
}

// =====================================================================================================================
// Costs
// =====================================================================================================================

/// The height of a store: `MAX_RECORDS` entries at most, so 21 levels (`lemma_h21`).
pub open spec fn h_st() -> nat {
    21
}

pub open spec fn c_st_sent() -> nat {
    c_join() * (h_st() + 1)
}

pub open spec fn c_st_range() -> nat {
    2 * c_split6() * (h_st() + 1) + c_pop() * (h_st() + 1) + c_join() * (h_st() + 1) + c_join2() * (h_st() + 1)
}

pub open spec fn c_st_lost() -> nat {
    c_split6() * (h_st() + 1) + 2 * (c_first() * (h_st() + 1) + c_pop() * (h_st() + 1) + c_join() * (h_st() + 1))
        + c_first() * (h_st() + 1)
}

pub open spec fn c_st_first() -> nat {
    c_first() * (h_st() + 1)
}

/// `pop_second_b`'s charge: three `pop_min`, two joins and the one-node tree.
pub open spec fn c_st_second() -> nat {
    (3 * c_pop() + 2 * c_join()) * (h_st() + 1) + c_join()
}

/// A tree of one record is at most three high.
proof fn lemma_one_low(t: Tree<SentRecord>)
    requires
        wf(t),
        seq(t).len() == 1,
    ensures
        ht(t) <= 3,
{
    lemma_height(t);
    vstd::arithmetic::power2::lemma2_to64();
    if ht(t) / 2 > 1 {
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(1, ht(t) / 2);
    }
}

/// `pop_front_b`'s charge: one `pop_min` and the one-node tree.
pub open spec fn c_st_pop() -> nat {
    c_pop() * (h_st() + 1) + c_join()
}


/// `pop_three_b`'s cost: the head and the three popped and looked at, two joins of the three, the head joined back.
pub open spec fn c_st_three() -> nat {
    c_st_second() + 4 * c_st_pop() + 3 * c_st_first() + (c_pop() + c_join()) * (h_st() + 1) + 10 * byteq::avl::c_join2()
        + byteq::avl::c_join2() * (h_st() + 1)
}

/// A tree of at most `MAX_RECORDS` entries is at most 21 high (wt-6 D14: `2^(h/2) <= N + 1 < 2^11`).
pub proof fn lemma_h21<V>(t: Tree<V>)
    requires
        wf(t),
        seq(t).len() <= MAX_RECORDS,
    ensures
        ht(t) <= h_st(),
        seq(t).len() + 2 < vstd::arithmetic::power2::pow2(63),
{
    lemma_height(t);
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    if ht(t) / 2 >= 11 {
        if ht(t) / 2 > 11 {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(11, ht(t) / 2);
        }
    }
}

/// The store's cost constants, as numbers.
pub proof fn lemma_st_costs()
    ensures
        c_split6() * (h_st() + 1) == 814,
        c_pop() * (h_st() + 1) == 132,
        (3 * c_pop() + 2 * c_join()) * (h_st() + 1) == 660,
        c_join() * (h_st() + 1) == 132,
        c_join2() * (h_st() + 1) == 286,
        c_first() * (h_st() + 1) == 22,
        c_st_sent() == 132,
        c_st_range() == 2178,
        c_st_first() == 22,
        c_st_second() == 666,
        c_st_lost() == 814 + 2 * (22 + 132 + 132) + 22,
        (c_pop() + c_join() + c_join2()) * (h_st() + 1) == 550,
{
}

/// A charge `c · (ht + 1)` with `ht <= 21` is within `c · 22`.
pub proof fn lemma_cost_h(c: nat, h: nat)
    requires
        h <= h_st(),
    ensures
        c * (h + 1) <= c * (h_st() + 1),
{
    assert(c * (h + 1) <= c * (h_st() + 1)) by (nonlinear_arith)
        requires
            h <= 21,
            h_st() == 21,
    ;
}

// =====================================================================================================================
// Sequence lemmas
// =====================================================================================================================

/// A run of a store's entries keeps the invariant, and its records are exact.
pub proof fn lemma_sub_ok(s: Seq<(u64, SentRecord)>, next: u64, tl: u64, i: int, j: int)
    requires
        ents_ok(s, next, tl),
        0 <= i <= j <= s.len(),
    ensures
        ents_ok(s.subrange(i, j), next, tl),
        recs_ok(s.subrange(i, j)),
{
    let m = s.subrange(i, j);
    assert forall|x: int| 0 <= x < m.len() implies ent_ok(#[trigger] m[x], next, tl) && m[x].1.rec_ok() by {
        assert(m[x] == s[x + i]);
    }
    assert forall|x: int, y: int| #![trigger m[x], m[y]] 0 <= x < y < m.len() implies m[x].1.time <= m[y].1.time by {
        assert(m[x] == s[x + i] && m[y] == s[y + i]);
    }
}

/// A store's entries, cut at an ACK range: the range's are a batch of exact records, and the rest, with the first
/// record above the range marked, are a store's entries again.
pub proof fn lemma_cut_ok(s: Seq<(u64, SentRecord)>, next: u64, tl: u64, i: int, j: int)
    requires
        ents_ok(s, next, tl),
        0 <= i <= j <= s.len(),
    ensures
        ents_ok(s.subrange(0, i) + mark_first(s.subrange(j, s.len() as int)), next, tl),
        ents_ok(s.subrange(i, j), next, tl),
        recs_ok(s.subrange(i, j)),
{
    lemma_sub_ok(s, next, tl, i, j);
    let a = s.subrange(0, i);
    let c = s.subrange(j, s.len() as int);
    let n = a + mark_first(c);
    assert forall|x: int| 0 <= x < n.len() implies #[trigger] n[x].1.time == s[if x < i { x } else { x - i + j }].1.time
        && ent_ok(n[x], next, tl) by {
        if x >= i {
            assert(n[x] == mark_first(c)[x - i]);
            assert(c[x - i] == s[x - i + j]);
        }
    }
    assert forall|x: int, y: int| #![trigger n[x], n[y]] 0 <= x < y < n.len() implies n[x].1.time <= n[y].1.time by {
        let xs = if x < i { x } else { x - i + j };
        let ys = if y < i { y } else { y - i + j };
        assert(n[x].1.time == s[xs].1.time);
        assert(n[y].1.time == s[ys].1.time);
    }
}

/// A new last entry sent at `p.time >= tl` keeps the invariant, with `tl` raised to it.
pub proof fn lemma_push_ok(s: Seq<(u64, SentRecord)>, next: u64, tl: u64, p: SentRecord, next2: u64)
    requires
        ents_ok(s, next, tl),
        s.len() < MAX_RECORDS,
        p.rec_ok(),
        tl <= p.time,
        p.pn < next2,
        next <= next2,
    ensures
        ents_ok(s.push((p.pn, p)), next2, p.time),
{
    let n = s.push((p.pn, p));
    assert forall|x: int| 0 <= x < n.len() implies ent_ok(#[trigger] n[x], next2, p.time) by {
        if x < s.len() {
            assert(n[x] == s[x]);
            assert(ent_ok(s[x], next, tl));
        }
    }
    assert forall|x: int, y: int| #![trigger n[x], n[y]] 0 <= x < y < n.len() implies n[x].1.time <= n[y].1.time by {
        assert(n[x] == s[x]);
        assert(ent_ok(s[x], next, tl));
        if y < s.len() {
            assert(n[y] == s[y]);
        }
    }
}

// =====================================================================================================================
// The store
// =====================================================================================================================

/// The records sent in one packet number space and still in flight (not yet detected acknowledged or lost).
pub struct SentStore {
    next_pn: u64,
    largest_acked: Option<u64>,
    t: Tree<SentRecord>,
    /// D10: the next record sent gets `acked_before` (an acknowledged range covered the newest record).
    mark_next: bool,
    /// The send time of the newest record (RFC 9002's `time_of_last_ack_eliciting_packet`: every record is in flight).
    t_last: u64,
    /// Every packet number handed out by `take_pn` (or skipped by `new_at`).
    issued: Ghost<Set<u64>>,
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
//# An endpoint SHOULD treat receipt of an acknowledgment for a packet it
//# did not send as a connection error of type PROTOCOL_VIOLATION, if it
//# is able to detect the condition.
/// `on_ack_largest`'s refusal: the ACK frame's Largest Acknowledged was never sent.
pub open spec fn allowed_ack_largest_err(largest: u64, next_pn: u64) -> bool {
    largest  // rfc-quantity: largest: the ACK frame's Largest Acknowledged field (RFC 9000 §19.3)
        >= next_pn  // rfc-quantity: next_pn: the space's next packet number (RFC 9000 §12.3): every number below it was sent or skipped, none at or above it
}

/// Rule 5's non-vacuity witness: an acknowledgment of a sent packet is not refused.
pub proof fn lemma_allowed_ack_largest_err_rejects()
    ensures
        !allowed_ack_largest_err(0, 1),
{
}

impl SentStore {
    pub closed spec fn wf(&self) -> bool {
        &&& self.next_pn <= PN_MAX
        &&& forall|p: u64| #[trigger] self.issued@.contains(p) <==> p < self.next_pn
        &&& wf(self.t)
        &&& ents_ok(seq(self.t), self.next_pn, self.t_last)
        &&& self.largest_acked matches Some(a) ==> a < self.next_pn
    }

    /// The records in flight, ascending packet number, each keyed by its own.
    pub closed spec fn ents(&self) -> Seq<(u64, SentRecord)> {
        seq(self.t)
    }

    pub closed spec fn issued(&self) -> Set<u64> {
        self.issued@
    }

    pub closed spec fn next_pn_spec(&self) -> u64 {
        self.next_pn
    }

    pub closed spec fn largest_acked_spec(&self) -> Option<u64> {
        self.largest_acked
    }

    pub closed spec fn mark_next_spec(&self) -> bool {
        self.mark_next
    }

    pub closed spec fn t_last_spec(&self) -> u64 {
        self.t_last
    }

    /// The invariant, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.next_pn_spec() <= PN_MAX,
            forall|p: u64| #[trigger] self.issued().contains(p) <==> p < self.next_pn_spec(),
            ents_ok(self.ents(), self.next_pn_spec(), self.t_last_spec()),
            recs_ok(self.ents()),
            sorted(self.ents()),
            self.largest_acked_spec() matches Some(a) ==> a < self.next_pn_spec(),
    {
        lemma_wf_sorted(self.t);
    }

    pub fn new() -> (r: SentStore)
        ensures
            r.wf(),
            r.next_pn_spec() == 0,
            r.issued() == Set::<u64>::empty(),
            r.largest_acked_spec() is None,
            r.ents().len() == 0,
            !r.mark_next_spec(),
            r.t_last_spec() == 0,
    {
        let r = SentStore { next_pn: 0, largest_acked: None, t: None, mark_next: false, t_last: 0, issued: Ghost(Set::empty()) };
        assert(r.issued@ =~= Set::<u64>::empty());
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        r
    }

    /// Test support: starts at packet number `next`, as if every smaller one were used.
    #[doc(hidden)]
    pub fn new_at(next: u64) -> (r: SentStore)
        requires
            next <= PN_MAX,
        ensures
            r.wf(),
            r.next_pn_spec() == next,
            r.largest_acked_spec() is None,
            r.ents().len() == 0,
            !r.mark_next_spec(),
    {
        proof {
            vstd::set_lib::range_set_properties::<u64>(0, next);
            assert(seq::<SentRecord>(None) =~= Seq::empty());
        }
        SentStore {
            next_pn: next,
            largest_acked: None,
            t: None,
            mark_next: false,
            t_last: 0,
            issued: Ghost(Set::<u64>::range(0, next)),
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
    //# Subsequent packets sent in the same packet
    //# number space MUST increase the packet number by at least one.
    //
    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
    //# A QUIC endpoint MUST NOT reuse a packet number within the same packet
    //# number space in one connection.
    /// The packet number for the next packet, larger than every one used before.
    pub fn take_pn(&mut self) -> (r: Option<u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            (r is Some) == (old(self).next_pn_spec() < PN_MAX),
            r matches Some(n) ==> {
                &&& n == old(self).next_pn_spec()
                &&& final(self).next_pn_spec() == n + 1
                &&& final(self).issued() == old(self).issued().insert(n)
                &&& forall|p: u64| #[trigger] old(self).issued().contains(p) ==> p < n
            },
            r is None ==> final(self).next_pn_spec() == old(self).next_pn_spec(),
            r is None ==> final(self).issued() == old(self).issued(),
            final(self).ents() == old(self).ents(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            final(self).mark_next_spec() == old(self).mark_next_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
    {
        if self.next_pn < PN_MAX {
            let n = self.next_pn;
            self.next_pn = n + 1;
            self.issued = Ghost(self.issued@.insert(n));
            proof {
                let s = seq(self.t);
                assert forall|i: int| 0 <= i < s.len() implies ent_ok(#[trigger] s[i], self.next_pn, self.t_last) by {
                    assert(ent_ok(s[i], n, self.t_last));
                }
            }
            Some(n)
        } else {
            //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
            //# If the packet number for sending
            //# reaches 2^62-1, the sender MUST close the connection without sending
            //# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
            //# a Stateless Reset (Section 10.3) in response to further packets that
            //# it receives.
            None
        }
    }

    /// QC-6a1 (ruling QC6A1-R1): packet number `n`, which the connection's one allocator (`Connection::commit_pn`,
    /// RFC 9000 §12.3) just handed out, as this store's last taken; the numbers it skips are never sent. O(1).
    pub fn take_pn_at(&mut self, n: u64)
        requires
            old(self).wf(),
            old(self).next_pn_spec() <= n < PN_MAX,
        ensures
            final(self).wf(),
            final(self).next_pn_spec() == n + 1,
            forall|p: u64| #[trigger] final(self).issued().contains(p) <==> p <= n,
            forall|p: u64| #[trigger] old(self).issued().contains(p) ==> p < n,
            final(self).ents() == old(self).ents(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            final(self).mark_next_spec() == old(self).mark_next_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
    {
        let ghost n0 = self.next_pn;
        self.next_pn = n + 1;
        self.issued = Ghost(Set::<u64>::range(0, (n + 1) as u64));
        proof {
            vstd::set_lib::range_set_properties::<u64>(0, (n + 1) as u64);
            let s = seq(self.t);
            assert forall|i: int| 0 <= i < s.len() implies ent_ok(#[trigger] s[i], self.next_pn, self.t_last) by {
                assert(ent_ok(s[i], n0, self.t_last));
            }
        }
    }

    /// Records in-flight packet `p`, just sent with the last packet number taken (D4, D10): it joins at the top in
    /// O(log n), marked `acked_before` if an acknowledged range covered the newest record (`mark_next`).
    pub fn on_sent_b(&mut self, p: SentRecord, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            p.pn + 1 == old(self).next_pn_spec(),
            forall|i: int| 0 <= i < old(self).ents().len() ==> (#[trigger] old(self).ents()[i]).0 < p.pn,
            old(self).ents().len() < MAX_RECORDS,
            old(self).t_last_spec() <= p.time,
            p.rec_ok(),
            old(bud).n() >= c_st_sent(),
        ensures
            final(self).wf(),
            final(self).ents() == old(self).ents().push(
                (p.pn, SentRecord { acked_before: old(self).mark_next_spec(), ..p }),
            ),
            !final(self).mark_next_spec(),
            final(self).t_last_spec() == p.time,
            final(self).next_pn_spec() == old(self).next_pn_spec(),
            final(self).issued() == old(self).issued(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            old(bud).n() - final(bud).n() <= c_st_sent(),
            final(bud).asked() <= old(bud).asked() + node_bytes::<SentRecord>(),
    {
        let ghost s = seq(self.t);
        let pn = p.pn;
        let time = p.time;
        let q = SentRecord { acked_before: self.mark_next, ..p };
        proof {
            lemma_h21(self.t);
            assert(seq::<SentRecord>(None) =~= Seq::empty());
            assert(keys_lt(self.t, pn));
            lemma_cost_h(c_join(), ht(self.t));
            lemma_st_costs();
            lemma_push_ok(s, self.next_pn, self.t_last, q, self.next_pn);
        }
        let mut t: Tree<SentRecord> = None;
        core::mem::swap(&mut self.t, &mut t);
        self.t = join_b(t, pn, q, None, Tracked(bud));
        self.mark_next = false;
        self.t_last = time;
        proof {
            assert(seq(self.t) =~= s.push((pn, q)));
        }
    }

    /// The store taken whole (D11: discard), in O(1); it is left empty.
    pub fn take_all(&mut self) -> (r: Tree<SentRecord>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            wf(r),
            seq(r) == old(self).ents(),
            recs_ok(seq(r)),
            final(self).ents().len() == 0,
            final(self).next_pn_spec() == old(self).next_pn_spec(),
            final(self).issued() == old(self).issued(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            final(self).mark_next_spec() == old(self).mark_next_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
    {
        proof {
            self.lemma_wf();
            assert(seq::<SentRecord>(None) =~= Seq::empty());
        }
        let mut t: Tree<SentRecord> = None;
        core::mem::swap(&mut self.t, &mut t);
        t
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
    //# An endpoint SHOULD treat receipt of an acknowledgment for a packet it
    //# did not send as a connection error of type PROTOCOL_VIOLATION, if it
    //# is able to detect the condition.
    /// An ACK frame's Largest Acknowledged: refused with PROTOCOL_VIOLATION when never sent, else it raises
    /// `largest_acked`.
    pub fn on_ack_largest(&mut self, largest: u64) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            (r is Err) == (largest >= old(self).next_pn_spec()),
            r is Err ==> r == Err::<(), u64>(PROTOCOL_VIOLATION) && *final(self) == *old(self),
            r is Err ==> allowed_ack_largest_err(largest, old(self).next_pn_spec()),
            r is Ok ==> final(self).largest_acked_spec() == Some(
                match old(self).largest_acked_spec() {
                    Some(l) => if l > largest {
                        l
                    } else {
                        largest
                    },
                    None => largest,
                },
            ),
            final(self).ents() == old(self).ents(),
            final(self).next_pn_spec() == old(self).next_pn_spec(),
            final(self).issued() == old(self).issued(),
            final(self).mark_next_spec() == old(self).mark_next_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
    {
        if largest >= self.next_pn {
            return Err(PROTOCOL_VIOLATION);
        }
        self.largest_acked = Some(
            match self.largest_acked {
                Some(l) => if l > largest {
                    l
                } else {
                    largest
                },
                None => largest,
            },
        );
        Ok(())
    }

    /// D6: the records an ACK range `[lo, hi]` acknowledges, split out in O(log n) as a batch; the first record above
    /// the range is marked `acked_before` (D10), or the next one sent if none is.
    #[verifier::spinoff_prover]
    pub fn take_range_b(&mut self, lo: u64, hi: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<SentRecord>)
        requires
            old(self).wf(),
            lo <= hi,
            hi < old(self).next_pn_spec(),
            old(bud).n() >= c_st_range(),
        ensures
            final(self).wf(),
            wf(r),
            recs_ok(seq(r)),
            exists|i: int, j: int|
                {
                    &&& range_cut(old(self).ents(), lo, hi, i, j)
                    &&& seq(r) == old(self).ents().subrange(i, j)
                    &&& final(self).ents() == old(self).ents().subrange(0, i) + mark_first(
                        old(self).ents().subrange(j, old(self).ents().len() as int),
                    )
                    &&& final(self).mark_next_spec() == (old(self).mark_next_spec() || j == old(self).ents().len())
                },
            final(self).next_pn_spec() == old(self).next_pn_spec(),
            final(self).issued() == old(self).issued(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
            old(bud).n() - final(bud).n() <= c_st_range(),
            final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
    {
        let ghost s = seq(self.t);
        proof {
            self.lemma_wf();
            lemma_st_costs();
        }
        let mut t: Tree<SentRecord> = None;
        core::mem::swap(&mut self.t, &mut t);
        let (a, m, c) = cut3_b(t, lo, hi, Tracked(bud));
        let ghost i = seq(a).len() as int;
        let ghost j = i + seq(m).len();
        proof {
            assert(s.subrange(0, i) =~= seq(a));
            assert(s.subrange(i, j) =~= seq(m));
            assert(s.subrange(j, s.len() as int) =~= seq(c));
            lemma_cut_ok(s, self.next_pn, self.t_last, i, j);
        }
        if c.is_none() {
            self.mark_next = true;
        }
        self.t = mark_join_b(a, c, Tracked(bud));
        m
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
    //# Once a later packet within the same packet number space has been
    //# acknowledged, an endpoint SHOULD declare an earlier packet lost if it
    //# was sent a threshold amount of time in the past.
    /// RFC 9002 §6.1: the records lost once `largest_acked` is acknowledged, at `now` with time threshold `delay`, split
    /// out as a batch in O(log n). They are a prefix: below `largest_acked - 2` every record is lost by the packet
    /// threshold, and of the two above it, send times ascend, so the time threshold takes a prefix too.
    pub fn split_lost_b(&mut self, now: u64, delay: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<SentRecord>)
        requires
            old(self).wf(),
            old(self).largest_acked_spec() is Some,
            old(bud).n() >= c_st_lost(),
        ensures
            final(self).wf(),
            wf(r),
            recs_ok(seq(r)),
            exists|n: int|
                {
                    &&& #[trigger] lost_cut(old(self).ents(), old(self).largest_acked_spec()->0, now, delay, n)
                    &&& seq(r) == old(self).ents().take(n)
                    &&& final(self).ents() == old(self).ents().skip(n)
                },
            final(self).next_pn_spec() == old(self).next_pn_spec(),
            final(self).issued() == old(self).issued(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            final(self).mark_next_spec() == old(self).mark_next_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
            old(bud).n() - final(bud).n() <= c_st_lost(),
            final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
    {
        let ghost s = seq(self.t);
        let la = match self.largest_acked {
            Some(l) => l,
            None => 0,
        };
        proof {
            self.lemma_wf();
            lemma_st_costs();
            assert forall|x: int| 0 <= x < s.len() implies (#[trigger] s[x]).0 == s[x].1.pn by {
                assert(ent_ok(s[x], self.next_pn, self.t_last));
            }
        }
        let mut t: Tree<SentRecord> = None;
        core::mem::swap(&mut self.t, &mut t);
        let (lost, rest) = lost_split_b(t, la, now, delay, Tracked(bud));
        proof {
            let n = seq(lost).len() as int;
            lemma_sub_ok(s, self.next_pn, self.t_last, 0, n);
            lemma_sub_ok(s, self.next_pn, self.t_last, n, s.len() as int);
            assert(s.take(n) =~= seq(lost));
            assert(s.skip(n) =~= seq(rest));
            assert(s.subrange(0, n) =~= seq(lost));
            assert(s.subrange(n, s.len() as int) =~= seq(rest));
        }
        self.t = rest;
        lost
    }

    /// QC6CUT6-R2: the front record (the oldest in flight) split out as a batch of one in O(log n), for
    /// `pop_three_b`; nothing else moves (no record is marked).
    pub fn pop_front_b(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<SentRecord>)
        requires
            old(self).wf(),
            old(self).ents().len() > 0,
            old(bud).n() >= c_st_pop(),
        ensures
            final(self).wf(),
            wf(r),
            recs_ok(seq(r)),
            seq(r) == old(self).ents().take(1),
            final(self).ents() == old(self).ents().skip(1),
            final(self).next_pn_spec() == old(self).next_pn_spec(),
            final(self).issued() == old(self).issued(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            final(self).mark_next_spec() == old(self).mark_next_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
            old(bud).n() - final(bud).n() <= c_st_pop(),
            final(bud).asked() <= old(bud).asked() + node_bytes::<SentRecord>(),
    {
        let ghost s = seq(self.t);
        proof {
            self.lemma_wf();
            lemma_st_costs();
            lemma_h21(self.t);
            lemma_cost_h(c_pop(), ht(self.t));
        }
        let mut t: Tree<SentRecord> = None;
        core::mem::swap(&mut self.t, &mut t);
        let (rest, x, v) = pop_min_b(t, Tracked(bud));
        let one = join_b(None, x, v, None, Tracked(bud));
        proof {
            assert(seq::<SentRecord>(None) =~= Seq::<(u64, SentRecord)>::empty());
            assert(seq(one) =~= seq![(x, v)]);
            assert(s.take(1) =~= seq(one));
            assert(s.skip(1) =~= seq(rest));
            lemma_sub_ok(s, self.next_pn, self.t_last, 0, 1);
            lemma_sub_ok(s, self.next_pn, self.t_last, 1, s.len() as int);
            assert(s.subrange(0, 1) =~= seq(one));
            assert(s.subrange(1, s.len() as int) =~= seq(rest));
        }
        self.t = rest;
        one
    }

    /// The three records after the oldest split out as one batch in O(log n): a full table's eviction in a space an ACK
    /// frame came for, whose packets given up are one lot (RFC 9002 B.8). The front record stays, as in `pop_second_b`; an
    /// `acked_before` of the three passes to the one after them (D10), and none among them is changed.
    #[verifier::spinoff_prover]
    pub fn pop_three_b(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<SentRecord>)
        requires
            old(self).wf(),
            old(self).ents().len() >= 5,
            old(bud).n() >= c_st_three(),
        ensures
            final(self).wf(),
            wf(r),
            recs_ok(seq(r)),
            seq(r) == old(self).ents().subrange(1, 4),
            final(self).ents() == evict_ents(old(self).ents(), 3),
            final(self).next_pn_spec() == old(self).next_pn_spec(),
            final(self).issued() == old(self).issued(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            final(self).mark_next_spec() == old(self).mark_next_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
            old(bud).n() - final(bud).n() <= c_st_three(),
            final(bud).asked() <= old(bud).asked() + 4 * node_bytes::<SentRecord>(),
    {
        let ghost s = self.ents();
        proof {
            self.lemma_wf();
            lemma_st_costs();
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma2_to64_rest();
        }
        let head = self.pop_front_b(Tracked(bud));
        let a = self.pop_front_b(Tracked(bud));
        let b = self.pop_front_b(Tracked(bud));
        let c = self.pop_front_b(Tracked(bud));
        proof {
            self.lemma_wf();
            assert(seq(head) =~= s.subrange(0, 1));
            assert(seq(a) =~= s.subrange(1, 2));
            assert(seq(b) =~= s.subrange(2, 3));
            assert(seq(c) =~= s.subrange(3, 4));
            assert(self.ents() =~= s.skip(4));
            assert(seq(a)[0] == s[1] && seq(b)[0] == s[2] && seq(c)[0] == s[3]);
        }
        let m1 = head_marked_b(&a, Tracked(bud));
        let m2 = head_marked_b(&b, Tracked(bud));
        let m3 = head_marked_b(&c, Tracked(bud));
        proof {
            lemma_one_low(a);
            lemma_one_low(b);
            lemma_one_low(c);
            lemma_one_low(head);
        }
        let ab = join2_b(a, b, Tracked(bud));
        let r = join2_b(ab, c, Tracked(bud));
        let mut t: Tree<SentRecord> = None;
        core::mem::swap(&mut self.t, &mut t);
        proof {
            lemma_h21(t);
        }
        if m1 || m2 || m3 {
            t = mark_head_b(t, Tracked(bud));
        }
        proof {
            lemma_h21(t);
            assert(seq(t).len() == s.len() - 4);
            assert forall|i: int, j: int| 0 <= i < seq(head).len() && 0 <= j < seq(t).len() implies #[trigger] seq(head)[i].0 < #[trigger] seq(t)[j].0 by {
                assert(seq(t)[j].0 == s[j + 4].0);
                assert(s[0].0 < s[j + 4].0);
            }
            lemma_cost_h(byteq::avl::c_join2(), if ht(head) >= ht(t) { ht(head) } else { ht(t) });
        }
        let rest = join2_b(head, t, Tracked(bud));
        proof {
            assert(ents_marked(s, 3) == (s[1].1.acked_before || s[2].1.acked_before || s[3].1.acked_before));
            assert(seq(rest) =~= evict_ents(s, 3));
            assert(seq(r) =~= s.subrange(1, 4));
            lemma_sub_ok(s, self.next_pn, self.t_last, 1, 4);
            lemma_evict_ok(s, self.next_pn, self.t_last, 3);
        }
        self.t = rest;
        r
    }

    /// QC6CUT6-R2: the second record (the oldest in flight but one) split out as a batch of one in O(log n), for a full
    /// table's eviction. The front record stays, and with it the loss time set from it (RFC 9002 A.10). The record
    /// that left may have carried `acked_before` (D10): the one after it takes it over. Three or more in the store, so
    /// the newest stays too.
    #[verifier::spinoff_prover]
    pub fn pop_second_b(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<SentRecord>)
        requires
            old(self).wf(),
            old(self).ents().len() >= 3,
            old(bud).n() >= c_st_second(),
        ensures
            final(self).wf(),
            wf(r),
            recs_ok(seq(r)),
            seq(r) == old(self).ents().subrange(1, 2),
            final(self).ents() == evict_ents(old(self).ents(), 1),
            final(self).next_pn_spec() == old(self).next_pn_spec(),
            final(self).issued() == old(self).issued(),
            final(self).largest_acked_spec() == old(self).largest_acked_spec(),
            final(self).mark_next_spec() == old(self).mark_next_spec(),
            final(self).t_last_spec() == old(self).t_last_spec(),
            old(bud).n() - final(bud).n() <= c_st_second(),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost s = seq(self.t);
        let ghost h = ht(self.t);
        proof {
            self.lemma_wf();
            lemma_st_costs();
            lemma_h21(self.t);
            lemma_wf_sorted(self.t);
            assert(seq::<SentRecord>(None) =~= Seq::empty());
        }
        let mut t: Tree<SentRecord> = None;
        core::mem::swap(&mut self.t, &mut t);
        proof {
            lemma_cost_h(c_pop(), h);
        }
        let (r1, n0) = pop_min_n(t, Tracked(bud));
        let ghost e0 = (n0.key, n0.val);
        proof {
            assert(seq(r1) =~= s.skip(1));
            assert(e0 == s[0]);
            lemma_h21(r1);
            lemma_cost_h(c_pop(), ht(r1));
        }
        let (mut r2, n1) = pop_min_n(r1, Tracked(bud));
        let ghost e1 = (n1.key, n1.val);
        proof {
            assert(e1 == s[1]) by {
                assert((seq![e1] + seq(r2))[0] == e1);
            }
            assert(seq(r2) =~= s.skip(2)) by {
                assert((seq![e1] + seq(r2)).skip(1) =~= seq(r2));
                assert(s.skip(1).skip(1) =~= s.skip(2));
            }
            lemma_h21(r2);
        }
        if n1.val.acked_before {
            proof {
                assert(seq(r2).len() > 0);
            }
            r2 = mark_head_b(r2, Tracked(bud));
        }
        proof {
            lemma_h21(r2);
        }
        proof {
            assert(seq(r2).len() == s.len() - 2);
            assert forall|i: int| 0 <= i < seq(r2).len() implies #[trigger] seq(r2)[i].0 > n0.key by {
                assert(seq(r2)[i].0 == s[i + 2].0);
                assert(s[0].0 < s[i + 2].0);
            }
            assert(vstd::math::abs(ht::<SentRecord>(None) - ht(r2)) == ht(r2));
            lemma_cost_h(c_join(), ht(r2));
            assert(ht::<SentRecord>(None) == 0);
        }
        let rest = join_n(None, n0, r2, Tracked(bud));
        let one = join_n(None, n1, None, Tracked(bud));
        proof {
            assert(seq(one) =~= seq![s[1]]);
            assert(s.subrange(1, 2) =~= seq(one));
            assert(s.remove(1) =~= s.take(1) + s.skip(2));
            assert(ents_marked(s, 1) == s[1].1.acked_before);
            assert(s.take(1) + s.skip(2) =~= s.remove(1));
            assert(seq(rest) =~= evict_ents(s, 1));
            lemma_sub_ok(s, self.next_pn, self.t_last, 1, 2);
            lemma_remove_ok(s, self.next_pn, self.t_last);
            lemma_cut_ok(s, self.next_pn, self.t_last, 1, 2);
            assert(s.subrange(0, 1) =~= s.take(1));
            assert(s.subrange(2, s.len() as int) =~= s.skip(2));
        }
        self.t = rest;
        one
    }

    /// The front record, if any: packet number and send time (D6's loss time reads it).
    pub fn first_b(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(u64, u64)>)
        requires
            self.wf(),
            old(bud).n() >= c_st_first(),
        ensures
            (r is Some) == (self.ents().len() > 0),
            r matches Some((k, time)) ==> k == self.ents()[0].0 && time == self.ents()[0].1.time,
            old(bud).n() - final(bud).n() <= c_st_first(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            lemma_h21(self.t);
            lemma_cost_h(c_first(), ht(self.t));
            lemma_st_costs();
        }
        match first_b(&self.t, Tracked(bud)) {
            Some((k, v)) => Some((k, v.time)),
            None => None,
        }
    }

    /// The send time of record `pn`, if it is held (RFC 9002 §5.1: an RTT sample is taken when the largest acknowledged
    /// packet is newly acknowledged and ack-eliciting, as every held record is). One lookup, O(log n).
    pub fn sent_time_b(&self, pn: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(u64, u64, u32)>)
        requires
            self.wf(),
            old(bud).n() >= c_get() * (h_st() + 1),
        ensures
            r matches Some((time, q, e)) ==> exists|i: int|
                0 <= i < self.ents().len() && #[trigger] self.ents()[i].0 == pn && self.ents()[i].1.time == time && self.ents()[i].1.path == q
                    && self.ents()[i].1.epoch == e,
            r is None ==> forall|i: int| 0 <= i < self.ents().len() ==> #[trigger] self.ents()[i].0 != pn,
            old(bud).n() - final(bud).n() <= c_get() * (h_st() + 1),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            lemma_h21(self.t);
            lemma_cost_h(c_get(), ht(self.t));
            lemma_wf_sorted(self.t);
        }
        match get_le_b(&self.t, pn, Tracked(bud)) {
            Some((k, v)) => {
                let ghost s = seq(self.t);
                let ghost i = choose|i: int| #[trigger] last_le(s, pn, i, k, *v);
                if k == pn {
                    proof {
                        assert(self.ents()[i].0 == pn && self.ents()[i].1.time == v.time && self.ents()[i].1.path == v.path
                            && self.ents()[i].1.epoch == v.epoch);
                    }
                    Some((v.time, v.path, v.epoch))
                } else {
                    proof {
                        assert forall|j: int| 0 <= j < s.len() implies #[trigger] s[j].0 != pn by {
                            if j < i {
                                assert(s[j].0 < s[i].0);
                            } else if j > i {
                                assert(s[j].0 > pn);
                            }
                        }
                    }
                    None
                }
            },
            None => None,
        }
    }

    pub fn largest_acked(&self) -> (r: Option<u64>)
        ensures
            r == self.largest_acked_spec(),
    {
        self.largest_acked
    }

    pub fn next_pn(&self) -> (r: u64)
        ensures
            r == self.next_pn_spec(),
    {
        self.next_pn
    }

    pub fn t_last(&self) -> (r: u64)
        ensures
            r == self.t_last_spec(),
    {
        self.t_last
    }

    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == (self.ents().len() == 0),
    {
        proof {
            if self.t is Some {
                lemma_seq_node(self.t);
            }
        }
        self.t.is_none()
    }
}

/// One step of the loss split: the front of `rest` joins `lost` if it is lost by the time threshold (it is below
/// `la` and at or above `k0`), O(log n). `lost` and `rest` are a prefix of `s` and the rest of it.
/// The store cut at range `[lo, hi]`: the keys below, in, and above it, in O(log n).
#[verifier::spinoff_prover]
fn cut3_b(t: Tree<SentRecord>, lo: u64, hi: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (
    Tree<SentRecord>,
    Tree<SentRecord>,
    Tree<SentRecord>,
))
    requires
        wf(t),
        seq(t).len() <= MAX_RECORDS,
        lo <= hi < u64::MAX,
        old(bud).n() >= 2 * c_split6() * (h_st() + 1),
    ensures
        wf(r.0),
        wf(r.1),
        wf(r.2),
        seq(t) == seq(r.0) + seq(r.1) + seq(r.2),
        range_cut(seq(t), lo, hi, seq(r.0).len() as int, (seq(r.0).len() + seq(r.1).len()) as int),
        old(bud).n() - final(bud).n() <= 2 * c_split6() * (h_st() + 1),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost s = seq(t);
    let ghost n0 = bud.n();
    proof {
        lemma_h21(t);
        lemma_cost_h(c_split6(), ht(t));
        lemma_st_costs();
    }
    let (a, b) = split_b(t, lo, Tracked(bud));
    proof {
        lemma_h21(a);
        lemma_h21(b);
        assert(n0 - bud.n() <= c_join() * (ht(a) + ht(b) + 4 * (ht(t) + 1)) + c_split() * (ht(t) + 1));
        assert(n0 - bud.n() <= c_split6() * (h_st() + 1));
        lemma_cost_h(c_split6(), ht(b));
    }
    let ghost n1 = bud.n();
    let (m, c) = split_b(b, hi + 1, Tracked(bud));
    proof {
        assert(n1 - bud.n() <= c_join() * (ht(m) + ht(c) + 4 * (ht(b) + 1)) + c_split() * (ht(b) + 1));
        assert(n1 - bud.n() <= c_split6() * (h_st() + 1));
        lemma_keys_app(b, m, c, lo);
        let i = seq(a).len() as int;
        let j = i + seq(m).len();
        assert(s == seq(a) + seq(m) + seq(c));
        assert forall|x: int| 0 <= x < s.len() implies #[trigger] s[x] == if x < i {
            seq(a)[x]
        } else if x < j {
            seq(m)[x - i]
        } else {
            seq(c)[x - j]
        } by {}
    }
    (a, m, c)
}

/// The `acked_before` of the first record of `t`.
fn head_marked_b(t: &Tree<SentRecord>, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        wf(*t),
        seq(*t).len() == 1,
        old(bud).n() >= c_st_first(),
    ensures
        r == seq(*t)[0].1.acked_before,
        old(bud).n() - final(bud).n() <= c_st_first(),
        final(bud).asked() <= old(bud).asked(),
{
    proof {
        lemma_h21(*t);
        lemma_cost_h(c_first(), ht(*t));
        lemma_st_costs();
    }
    match first_b(t, Tracked(bud)) {
        Some((_, v)) => v.acked_before,
        None => false,
    }
}

/// `t`, not empty, with its first record marked `acked_before` (D10), in O(log n) and in the node it had.
#[verifier::spinoff_prover]
fn mark_head_b(t: Tree<SentRecord>, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<SentRecord>)
    requires
        wf(t),
        0 < seq(t).len() <= MAX_RECORDS,
        old(bud).n() >= (c_pop() + c_join()) * (h_st() + 1),
    ensures
        wf(r),
        seq(r) == mark_first(seq(t)),
        old(bud).n() - final(bud).n() <= (c_pop() + c_join()) * (h_st() + 1),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost c0 = seq(t);
    proof {
        lemma_h21(t);
        lemma_st_costs();
        lemma_cost_h(c_pop(), ht(t));
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        assert(t is Some);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(h_st() as int + 1, c_pop() as int, c_join() as int);
    }
    let (r1, mut n) = pop_min_n(t, Tracked(bud));
    let ghost e = (n.key, n.val);
    n.val.acked_before = true;
    proof {
        assert(e == c0[0]) by {
            assert((seq![e] + seq(r1))[0] == e);
        }
        assert(seq(r1) =~= c0.skip(1)) by {
            assert((seq![e] + seq(r1)).skip(1) =~= seq(r1));
        }
        lemma_h21(r1);
        assert(ht::<SentRecord>(None) == 0);
        assert(vstd::math::abs(ht::<SentRecord>(None) - ht(r1)) == ht(r1));
        lemma_cost_h(c_join(), ht(r1));
    }
    let r = join_n(None, n, r1, Tracked(bud));
    proof {
        assert(seq(r) =~= mark_first(c0));
    }
    r
}

/// `a` joined with `c`, whose first record is marked `acked_before` (D10), in O(log n).
#[verifier::spinoff_prover]
fn mark_join_b(a: Tree<SentRecord>, c: Tree<SentRecord>, Tracked(bud): Tracked<&mut Budget>) -> (r: Tree<SentRecord>)
    requires
        wf(a),
        wf(c),
        seq(a).len() + seq(c).len() <= MAX_RECORDS,
        forall|i: int, j: int|
            0 <= i < seq(a).len() && 0 <= j < seq(c).len() ==> #[trigger] seq(a)[i].0 < #[trigger] seq(c)[j].0,
        old(bud).n() >= (c_pop() + c_join() + c_join2()) * (h_st() + 1),
    ensures
        wf(r),
        seq(r) == seq(a) + mark_first(seq(c)),
        old(bud).n() - final(bud).n() <= (c_pop() + c_join() + c_join2()) * (h_st() + 1),
        final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
{
    let ghost c0 = seq(c);
    let ghost n0 = bud.n();
    proof {
        lemma_h21(a);
        lemma_h21(c);
        lemma_st_costs();
    }
    let c2 = if c.is_some() {
        proof {
            lemma_cost_h(c_pop(), ht(c));
            assert(c_pop() * (ht(c) + 1) <= 132);
        }
        let (c1, k, v) = pop_min_b(c, Tracked(bud));
        let v2 = SentRecord { acked_before: true, ..v };
        proof {
            lemma_h21(c1);
            assert(seq::<SentRecord>(None) =~= Seq::empty());
            assert(n0 - bud.n() <= c_pop() * (h_st() + 1));
            lemma_cost_h(c_join(), ht(c1));
            assert(vstd::math::abs(ht::<SentRecord>(None) - ht(c1)) + 1 == ht(c1) + 1);
        }
        let ghost n3 = bud.n();
        let c2 = join_b(None, k, v2, c1, Tracked(bud));
        proof {
            assert(n3 - bud.n() <= c_join() * (h_st() + 1));
            assert(seq(c2) =~= mark_first(c0));
        }
        c2
    } else {
        proof {
            assert(seq::<SentRecord>(None) =~= Seq::empty());
            assert(mark_first(c0) =~= seq::<SentRecord>(None));
        }
        None
    };
    proof {
        lemma_h21(c2);
        assert forall|x: int, y: int|
            0 <= x < seq(a).len() && 0 <= y < seq(c2).len() implies #[trigger] seq(a)[x].0 < #[trigger] seq(
            c2,
        )[y].0 by {
            assert(seq(c2)[y].0 == c0[y].0);
        }
        lemma_cost_h(c_join2(), if ht(a) >= ht(c2) { ht(a) } else { ht(c2) });
        assert(seq(c2).len() == c0.len());
        vstd::arithmetic::power2::lemma2_to64_rest();
    }
    let ghost n4 = bud.n();
    let r = join2_b(a, c2, Tracked(bud));
    proof {
        assert(n4 - bud.n() <= c_join2() * (h_st() + 1));
    }
    r
}

/// RFC 9002 §6.1: the store cut into its lost prefix and the rest (`split_lost_b`'s work).
fn lost_split_b(t: Tree<SentRecord>, la: u64, now: u64, delay: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (
    Tree<SentRecord>,
    Tree<SentRecord>,
))
    requires
        wf(t),
        seq(t).len() <= MAX_RECORDS,
        forall|x: int| 0 <= x < seq(t).len() ==> (#[trigger] seq(t)[x]).0 == seq(t)[x].1.pn,
        times_up(seq(t)),
        old(bud).n() >= c_st_lost(),
    ensures
        wf(r.0),
        wf(r.1),
        seq(t) == seq(r.0) + seq(r.1),
        lost_cut(seq(t), la, now, delay, seq(r.0).len() as int),
        old(bud).n() - final(bud).n() <= c_st_lost(),
        final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
{
    let ghost s = seq(t);
    let ghost n0 = bud.n();
    let k0 = if la >= 2 {
        la - 2
    } else {
        0
    };
    proof {
        lemma_h21(t);
        lemma_wf_sorted(t);
        lemma_cost_h(c_split6(), ht(t));
        lemma_st_costs();
    }
    let (lost, rest) = split_b(t, k0, Tracked(bud));
    proof {
        lemma_h21(lost);
        lemma_h21(rest);
        assert(n0 - bud.n() <= c_join() * (ht(lost) + ht(rest) + 4 * (ht(t) + 1)) + c_split() * (ht(t) + 1));
        assert(n0 - bud.n() <= c_split6() * (h_st() + 1));
        assert(s == seq(lost) + seq(rest));
        assert forall|x: int| 0 <= x < seq(lost).len() implies (#[trigger] s[x]).0 < k0 by {
            assert(s[x] == seq(lost)[x]);
        }
        lemma_below_lost(s, seq(lost).len() as int, la, k0, now, delay);
    }
    let ghost n1 = bud.n();
    let r = pop2_lost(lost, rest, la, k0, now, delay, Ghost(s), Tracked(bud));
    proof {
        assert(n1 - bud.n() <= 2 * (c_first() * (h_st() + 1) + c_pop() * (h_st() + 1) + c_join() * (h_st() + 1)));
    }
    r
}

/// The records `la - 2` and `la - 1` (the two the packet threshold spares), popped onto the lost prefix while the
/// time threshold declares them lost.
#[verifier::spinoff_prover]
fn pop2_lost(
    lost: Tree<SentRecord>,
    rest: Tree<SentRecord>,
    la: u64,
    k0: u64,
    now: u64,
    delay: u64,
    Ghost(s): Ghost<Seq<(u64, SentRecord)>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: (Tree<SentRecord>, Tree<SentRecord>))
    requires
        wf(lost),
        wf(rest),
        s == seq(lost) + seq(rest),
        s.len() <= MAX_RECORDS,
        forall|x: int| 0 <= x < s.len() ==> (#[trigger] s[x]).0 == s[x].1.pn,
        times_up(s),
        sorted(s),
        keys_ge(rest, k0),
        la < 2 ==> k0 == 0,
        la >= 2 ==> k0 == la - 2,
        forall|x: int| 0 <= x < seq(lost).len() ==> lost_rec(#[trigger] s[x].1, la, now, delay),
        old(bud).n() >= 2 * (c_first() * (h_st() + 1) + c_pop() * (h_st() + 1) + c_join() * (h_st() + 1)),
    ensures
        wf(r.0),
        wf(r.1),
        s == seq(r.0) + seq(r.1),
        lost_cut(s, la, now, delay, seq(r.0).len() as int),
        old(bud).n() - final(bud).n() <= 2 * (c_first() * (h_st() + 1) + c_pop() * (h_st() + 1) + c_join() * (h_st()
            + 1)),
        final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
{
    let (lost, rest, more) = pop_if_lost(lost, rest, la, k0, now, delay, Ghost(s), Tracked(bud));
    let (lost, rest, more2) = if more {
        pop_if_lost(lost, rest, la, k0, now, delay, Ghost(s), Tracked(bud))
    } else {
        (lost, rest, false)
    };
    proof {
        let n = seq(lost).len() as int;
        assert forall|x: int| n <= x < s.len() implies (#[trigger] s[x]).0 >= k0 && (more && more2 ==> s[x].0
            >= la) by {
            assert(s[x] == seq(rest)[x - n]);
        }
        if !(more && more2) && n < s.len() {
            assert(s[n] == seq(rest)[0]);
        }
        lemma_rest_kept(s, n, la, k0, now, delay, more && more2);
    }
    (lost, rest)
}

#[verifier::spinoff_prover]
fn pop_if_lost(
    lost: Tree<SentRecord>,
    rest: Tree<SentRecord>,
    la: u64,
    k0: u64,
    now: u64,
    delay: u64,
    Ghost(s): Ghost<Seq<(u64, SentRecord)>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: (Tree<SentRecord>, Tree<SentRecord>, bool))
    requires
        wf(lost),
        wf(rest),
        s == seq(lost) + seq(rest),
        s.len() <= MAX_RECORDS,
        forall|x: int| 0 <= x < s.len() ==> (#[trigger] s[x]).0 == s[x].1.pn,
        times_up(s),
        sorted(s),
        keys_ge(rest, k0),
        la < 2 ==> k0 == 0,
        la >= 2 ==> k0 == la - 2,
        forall|x: int| 0 <= x < seq(lost).len() ==> lost_rec(#[trigger] s[x].1, la, now, delay),
        old(bud).n() >= c_first() * (h_st() + 1) + c_pop() * (h_st() + 1) + c_join() * (h_st() + 1),
    ensures
        wf(r.0),
        wf(r.1),
        s == seq(r.0) + seq(r.1),
        keys_ge(r.1, k0),
        forall|x: int| 0 <= x < seq(r.0).len() ==> lost_rec(#[trigger] s[x].1, la, now, delay),
        r.2 ==> seq(r.0).len() == seq(lost).len() + 1,
        !r.2 ==> seq(r.0) == seq(lost) && (seq(r.1).len() == 0 || !lost_rec(seq(r.1)[0].1, la, now, delay)),
        // A second pop leaves only records at `la` or above.
        r.2 && seq(lost).len() > 0 && seq(lost)[seq(lost).len() - 1].0 >= k0 ==> keys_ge(r.1, la),
        r.2 ==> seq(r.0)[seq(r.0).len() - 1].0 >= k0,
        old(bud).n() - final(bud).n() <= c_first() * (h_st() + 1) + c_pop() * (h_st() + 1) + c_join() * (h_st() + 1),
        final(bud).asked() <= old(bud).asked() + node_bytes::<SentRecord>(),
{
    proof {
        lemma_h21(lost);
        lemma_h21(rest);
        lemma_wf_sorted(lost);
        lemma_cost_h(c_first(), ht(rest));
        lemma_cost_h(c_pop(), ht(rest));
        lemma_st_costs();
    }
    let fr = first_b(&rest, Tracked(bud));
    let f = match fr {
        Some((k, v)) => if k < la && v.time <= now && now - v.time >= delay {
            Some(k)
        } else {
            None
        },
        None => None,
    };
    let ghost nl = seq(lost).len();
    if f.is_some() {
        let ghost sr = seq(rest);
        proof {
            assert(sr.len() > 0);
            assert(s[nl as int] == sr[0]);
        }
        let (rest2, k, v) = pop_min_b(rest, Tracked(bud));
        proof {
            assert(keys_lt(lost, k)) by {
                assert forall|x: int| 0 <= x < seq(lost).len() implies #[trigger] seq(lost)[x].0 < k by {
                    assert(s[x] == seq(lost)[x]);
                    assert(s[nl as int].0 == k);
                }
            }
            assert(seq::<SentRecord>(None) =~= Seq::empty());
            assert(seq(rest) =~= seq![(k, v)] + seq(rest2));
            assert(keys_ge(rest2, k0)) by {
                assert forall|x: int| 0 <= x < seq(rest2).len() implies #[trigger] seq(rest2)[x].0 >= k0 by {
                    assert(seq(rest2)[x] == seq(rest)[x + 1]);
                }
            }
            lemma_cost_h(c_join(), ht(lost));
        }
        let lost2 = join_b(lost, k, v, None, Tracked(bud));
        proof {
            assert(seq(lost2) =~= seq(lost).push((k, v)));
            assert(s =~= seq(lost2) + seq(rest2));
            assert(lost_rec(v, la, now, delay));
            if nl > 0 && seq(lost)[nl - 1].0 >= k0 {
                // Two records at or above `k0` and below `la`: `la - 2` and `la - 1`, so what stays is at `la` or above.
                assert(seq(lost)[nl - 1].0 < k);
                assert(seq(lost)[nl - 1] == s[nl - 1]);
                assert(lost_rec(s[nl - 1].1, la, now, delay));
                assert forall|x: int| 0 <= x < seq(rest2).len() implies #[trigger] seq(rest2)[x].0 >= la by {
                    assert(seq(rest2)[x] == s[nl + 1 + x]);
                    assert(s[nl as int] == (k, v));
                }
            }
        }
        (lost2, rest2, true)
    } else {
        proof {
            if seq(rest).len() > 0 {
                let e = seq(rest)[0];
                assert(s[nl as int] == e);
                assert(e.0 >= k0);
                assert(e.0 == e.1.pn);
                assert(fr matches Some(p) && p.0 == e.0 && *p.1 == e.1);
            }
        }
        (lost, rest, false)
    }
}

/// Past the loss split, nothing stays lost: every key at `la` or above, or a front not lost that is at or above
/// `la - 2` and has the earliest send time of what stays.
proof fn lemma_rest_kept(s: Seq<(u64, SentRecord)>, n: int, la: u64, k0: u64, now: u64, delay: u64, above: bool)
    requires
        0 <= n <= s.len(),
        sorted(s),
        times_up(s),
        forall|x: int| 0 <= x < s.len() ==> (#[trigger] s[x]).0 == s[x].1.pn,
        forall|x: int| n <= x < s.len() ==> (#[trigger] s[x]).0 >= k0 && (above ==> s[x].0 >= la),
        la < 2 ==> k0 == 0,
        la >= 2 ==> k0 == la - 2,
        !above ==> n == s.len() || !lost_rec(s[n].1, la, now, delay),
    ensures
        forall|x: int| n <= x < s.len() ==> !lost_rec(#[trigger] s[x].1, la, now, delay),
{
    assert forall|x: int| n <= x < s.len() implies !lost_rec(#[trigger] s[x].1, la, now, delay) by {
        assert(s[x].0 == s[x].1.pn);
        assert(s[x].0 >= k0);
        if !above && x > n {
            assert(s[n].0 == s[n].1.pn);
            assert(s[n].0 < s[x].0);
            assert(s[n].1.time <= s[x].1.time);
        }
    }
}

/// Below `k0 = la - 2` every record is lost by the packet threshold.
proof fn lemma_below_lost(s: Seq<(u64, SentRecord)>, n: int, la: u64, k0: u64, now: u64, delay: u64)
    requires
        0 <= n <= s.len(),
        forall|x: int| 0 <= x < s.len() ==> (#[trigger] s[x]).0 == s[x].1.pn,
        forall|x: int| 0 <= x < n ==> (#[trigger] s[x]).0 < k0,
        la < 2 ==> k0 == 0,
        la >= 2 ==> k0 == la - 2,
    ensures
        forall|x: int| 0 <= x < n ==> lost_rec(#[trigger] s[x].1, la, now, delay),
{
    assert forall|x: int| 0 <= x < n implies lost_rec(#[trigger] s[x].1, la, now, delay) by {
        assert(s[x].0 < k0);
    }
}

} // verus!
