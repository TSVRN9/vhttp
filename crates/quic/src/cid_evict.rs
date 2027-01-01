//! The peer's connection IDs we retire with an evicted path (aud-s6, sc-cf-path-evict; RFC 9000 §5.1.2, §9.5), apart
//! from those its Retire Prior To retires (`PeerCids`' own two lists): so evictions, which an on-path attacker can
//! force, take none of the room whose end closes the connection. Two parts, both bounded:
//! - the RETIRE_CONNECTION_IDs owed and unacknowledged, at most `EVICT_RETIRE_CAP` together;
//! - every sequence number so retired and not yet below Retire Prior To, as at most `EVICT_GONE_CAP` ranges, so that a
//!   late NEW_CONNECTION_ID cannot bring one back. Retired neighbours share a range, so the ranges are at most one more
//!   than the sequence numbers between them that are active or not yet received.
use vstd::prelude::*;
#[allow(unused_imports)]  // ghost: erased in a plain build
use wire::varint::*;

use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;

use crate::cid::index_of_u64;
use crate::smallq::SmallQ;

verus! {

/// The most RETIRE_CONNECTION_IDs owed or unacknowledged for evicted paths: `PEER_CID_CAP`, every CID we can hold.
pub const EVICT_RETIRE_CAP: usize = 8;

/// The most ranges of retired sequence numbers.
pub const EVICT_GONE_CAP: usize = 16;

/// The most the evicted paths' CIDs hold: the ranges of retired sequence numbers, and the retirements owed and sent.
pub open spec fn evict_mem() -> nat {
    16 * (EVICT_GONE_CAP as nat) + (crate::mem::U64_SLOT_BYTES as nat) * (EVICT_RETIRE_CAP as nat + 1) + 8 * (EVICT_RETIRE_CAP as nat)
}

/// `s` is in one of the ranges `v` (each `[a, b)`).
pub open spec fn in_ranges(v: Seq<(u64, u64)>, s: u64) -> bool {
    exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).0 <= s < v[i].1
}

/// `x` is in the ranges `out` or in `[a, b)`, `retire`'s range being built.
spec fn joined(out: Seq<(u64, u64)>, a: u64, b: u64, x: u64) -> bool {
    in_ranges(out, x) || a <= x < b
}

/// Each list is allocated once at its cap (`retire` and `prune` rebuild `gone` at its cap), so none grows.
pub struct EvictedCids {
    gone: CapVec<(u64, u64)>,
    pending: SmallQ<u64>,
    unacked: CapVec<u64>,
}

impl EvictedCids {
    pub closed spec fn wf(&self) -> bool {
        &&& self.gone.wf() && self.gone.cap() == EVICT_GONE_CAP
        &&& self.unacked.wf() && self.unacked.cap() == EVICT_RETIRE_CAP
        &&& self.pending.wf()
        &&& self.pending.cap_spec() == EVICT_RETIRE_CAP + 1
        &&& self.pending@.len() + self.unacked@.len() <= EVICT_RETIRE_CAP
        &&& self.gone@.len() <= EVICT_GONE_CAP
        &&& forall|i: int| 0 <= i < self.gone@.len() ==> (#[trigger] self.gone@[i]).0 < self.gone@[i].1 <= VARINT_MAX + 1
        &&& forall|i: int| 0 <= i < self.pending@.len() ==> #[trigger] self.pending@[i] <= VARINT_MAX
        &&& forall|i: int| 0 <= i < self.unacked@.len() ==> #[trigger] self.unacked@[i] <= VARINT_MAX
    }

    /// The sequence number `s` was retired with a path, and no Retire Prior To has passed it since (`prune`).
    pub closed spec fn gone_spec(&self, s: u64) -> bool {
        in_ranges(self.gone@, s)
    }

    pub closed spec fn pending_spec(&self) -> Seq<u64> {
        self.pending@
    }

    pub closed spec fn unacked_spec(&self) -> Seq<u64> {
        self.unacked@
    }

    /// The RETIRE_CONNECTION_IDs owed or unacknowledged.
    pub open spec fn owed(&self) -> nat {
        self.pending_spec().len() + self.unacked_spec().len()
    }

    /// There is room to retire one more, in both parts.
    pub closed spec fn room_spec(&self) -> bool {
        self.owed() < EVICT_RETIRE_CAP && self.gone@.len() < EVICT_GONE_CAP
    }

    /// The heap bytes held, a term per buffer (no `..`): each at its capacity.
    pub closed spec fn heap_bytes(&self) -> nat {
        let EvictedCids { gone, pending, unacked } = *self;
        16 * gone.cap() + (crate::mem::U64_SLOT_BYTES as nat) * pending.cap_spec() + 8 * unacked.cap()
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.owed() <= EVICT_RETIRE_CAP,
            self.heap_bytes() <= evict_mem(),
            forall|s: u64| #[trigger] self.gone_spec(s) ==> s <= VARINT_MAX,
    {
    }

    /// What dropping it visits and frees, a term per buffer (no `..`: a new field fails to compile until it has one).
    pub closed spec fn drop_work(&self) -> nat {
        let EvictedCids { gone: _gone, pending, unacked: _unacked } = *self;
        // `gone` and `unacked`: `Copy` elements.
        pending.drop_work() + 2
    }

    pub proof fn lemma_drop_work(&self)
        requires
            self.wf(),
        ensures
            self.drop_work() == EVICT_RETIRE_CAP + 4,
    {
        self.pending.lemma_drop_work();
    }

    pub fn new() -> (r: EvictedCids)
        ensures
            r.wf(),
            r.owed() == 0,
            r.room_spec(),
            forall|s: u64| !#[trigger] r.gone_spec(s),
    {
        EvictedCids {
            gone: CapVec::new(EVICT_GONE_CAP),
            pending: SmallQ::new(EVICT_RETIRE_CAP + 1),
            unacked: CapVec::new(EVICT_RETIRE_CAP),
        }
    }

    pub fn room(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.room_spec(),
    {
        self.pending.len() + self.unacked.len() < EVICT_RETIRE_CAP && self.gone.len() < EVICT_GONE_CAP
    }

    pub fn is_gone(&self, s: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bud).n() >= EVICT_GONE_CAP as nat,
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= EVICT_GONE_CAP as nat,
            r == self.gone_spec(s),
    {
        let mut i: usize = 0;
        while i < self.gone.len()
            invariant
                bud.asked() <= old(bud).asked(),
                self.gone.wf(),
                self.gone@.len() <= EVICT_GONE_CAP,
                old(bud).n() >= EVICT_GONE_CAP as nat,
                old(bud).n() - bud.n() == i,
                i <= self.gone@.len(),
                forall|j: int| 0 <= j < i ==> !((#[trigger] self.gone@[j]).0 <= s < self.gone@[j].1),
            decreases self.gone@.len() - i,
        {
            tick(Tracked(bud), 1);
            if self.gone.index(i).0 <= s && s < self.gone.index(i).1 {
                assert(self.gone@[i as int].0 <= s);
                return true;
            }
            i += 1;
        }
        false
    }

    /// Retires `s`: a RETIRE_CONNECTION_ID is owed for it, and it joins the ranges, merging those it touches.
    /// O(EVICT_GONE_CAP).
    pub fn retire(&mut self, s: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_retire(),
            old(self).wf(),
            old(self).room_spec(),
            s <= VARINT_MAX,
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_retire(),
            final(self).wf(),
            final(self).pending_spec() == old(self).pending_spec().push(s),
            final(self).unacked_spec() == old(self).unacked_spec(),
            forall|x: u64| #[trigger] final(self).gone_spec(x) == (old(self).gone_spec(x) || x == s),
    {
        let ghost g0 = self.gone@;
        tick(Tracked(bud), EVICT_GONE_CAP as u64 + 3);
        // The ranges kept so far are the first `w`.
        let n = self.gone.len();
        let mut w: usize = 0;
        let mut a = s;
        let mut b = s + 1;
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.pending == old(self).pending,
                self.unacked == old(self).unacked,
                self.gone.wf() && self.gone.cap() == EVICT_GONE_CAP,
                old(self).wf(),
                g0 == old(self).gone@,
                n == g0.len(),
                self.gone@.len() == n,
                w <= i <= n,
                forall|j: int| i <= j < n ==> #[trigger] self.gone@[j] == g0[j],
                a <= s < b <= VARINT_MAX + 1,
                forall|j: int| 0 <= j < w ==> (#[trigger] self.gone@[j]).0 < self.gone@[j].1 <= VARINT_MAX + 1,
                forall|x: u64| #[trigger] joined(self.gone@.take(w as int), a, b, x) == (in_ranges(g0.take(i as int), x) || x == s),
            decreases g0.len() - i,
        {
            let r = *self.gone.index(i);
            let ghost (o0, a0, b0) = (self.gone@.take(w as int), a, b);
            if r.1 == s {
                if r.0 < a {
                    a = r.0;
                }
            } else if r.0 == s + 1 {
                if r.1 > b {
                    b = r.1;
                }
            } else {
                self.gone.set(w, r);
                w += 1;
                assert(self.gone@.take(w as int) =~= o0.push(r));
            }
            proof {
                lemma_push(g0.take(i as int), r);
                assert(g0.take(i + 1) =~= g0.take(i as int).push(r));
                lemma_push(o0, r);
                assert forall|x: u64| #[trigger] joined(self.gone@.take(w as int), a, b, x) == (in_ranges(g0.take(i + 1), x) || x == s) by {
                    assert(joined(o0, a0, b0, x) == (in_ranges(g0.take(i as int), x) || x == s));
                    assert(in_ranges(o0.push(r), x) == (in_ranges(o0, x) || r.0 <= x < r.1));
                    assert(in_ranges(g0.take(i as int).push(r), x) == (in_ranges(g0.take(i as int), x) || r.0 <= x < r.1));
                }
            }
            i += 1;
        }
        self.gone.cut(w);
        let ghost o1 = self.gone@;
        assert(g0.take(i as int) =~= g0);
        assert(forall|x: u64| #[trigger] joined(o1, a, b, x) == (in_ranges(g0, x) || x == s));
        self.gone.push((a, b));
        self.pending.push(s);
        proof {
            lemma_push(o1, (a, b));
            assert(self.gone@ == o1.push((a, b)));
            assert forall|x: u64| #[trigger] self.gone_spec(x) == (old(self).gone_spec(x) || x == s) by {
                assert(joined(o1, a, b, x) == (in_ranges(g0, x) || x == s));
                assert(in_ranges(o1.push((a, b)), x) == (in_ranges(o1, x) || a <= x < b));
                assert(old(self).gone_spec(x) == in_ranges(g0, x));
            }
        }
    }

    /// The peer's Retire Prior To is now `rpt`, below which every sequence number is retired: the ranges below it go.
    /// O(EVICT_GONE_CAP).
    pub fn prune(&mut self, rpt: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_retire(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_retire(),
            final(self).wf(),
            final(self).pending_spec() == old(self).pending_spec(),
            final(self).unacked_spec() == old(self).unacked_spec(),
            old(self).room_spec() ==> final(self).room_spec(),
            forall|x: u64| x >= rpt ==> #[trigger] final(self).gone_spec(x) == old(self).gone_spec(x),
            // It only forgets.
            forall|x: u64| #[trigger] final(self).gone_spec(x) ==> old(self).gone_spec(x),
    {
        let ghost g0 = self.gone@;
        tick(Tracked(bud), EVICT_GONE_CAP as u64 + 3);
        // The ranges kept so far are the first `w`.
        let n = self.gone.len();
        let mut w: usize = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                bud.asked() <= old(bud).asked(),
                self.pending == old(self).pending,
                self.unacked == old(self).unacked,
                self.gone.wf() && self.gone.cap() == EVICT_GONE_CAP,
                old(self).wf(),
                g0 == old(self).gone@,
                n == g0.len(),
                self.gone@.len() == n,
                w <= i <= n,
                forall|j: int| i <= j < n ==> #[trigger] self.gone@[j] == g0[j],
                forall|j: int| 0 <= j < w ==> (#[trigger] self.gone@[j]).0 < self.gone@[j].1 <= VARINT_MAX + 1,
                forall|x: u64| x >= rpt ==> #[trigger] in_ranges(self.gone@.take(w as int), x) == in_ranges(g0.take(i as int), x),
                forall|x: u64| #[trigger] in_ranges(self.gone@.take(w as int), x) ==> in_ranges(g0.take(i as int), x),
            decreases g0.len() - i,
        {
            let r = *self.gone.index(i);
            let ghost o0 = self.gone@.take(w as int);
            proof {
                lemma_push(g0.take(i as int), r);
                assert(g0.take(i + 1) =~= g0.take(i as int).push(r));
                lemma_push(o0, r);
            }
            if r.1 > rpt {
                self.gone.set(w, r);
                w += 1;
                assert(self.gone@.take(w as int) =~= o0.push(r));
            }
            i += 1;
        }
        self.gone.cut(w);
        proof {
            assert(g0.take(g0.len() as int) =~= g0);
            assert(self.gone@ =~= self.gone@.take(w as int));
        }
    }

    /// The RETIRE_CONNECTION_ID owed first.
    pub fn first(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            (r is None) == (self.pending_spec().len() == 0),
            r matches Some(s) ==> s == self.pending_spec()[0] && s <= VARINT_MAX,
    {
        if self.pending.len() == 0 {
            None
        } else {
            Some(*self.pending.get(0))
        }
    }

    /// `first` was put in a packet: it now awaits acknowledgment.
    pub fn commit(&mut self)
        requires
            old(self).wf(),
            old(self).pending_spec().len() > 0,
        ensures
            final(self).wf(),
            final(self).pending_spec() == old(self).pending_spec().drop_first(),
            final(self).unacked_spec() == old(self).unacked_spec().push(old(self).pending_spec()[0]),
            forall|x: u64| #[trigger] final(self).gone_spec(x) == old(self).gone_spec(x),
    {
        let s = self.pending.pop_front();
        self.unacked.push(s);
    }

    /// A packet carrying RETIRE_CONNECTION_ID(`s`) was lost (`again`: owe it again) or acknowledged.
    pub fn settle(&mut self, s: u64, again: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_settle(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_settle(),
            final(self).wf(),
            !old(self).unacked_spec().contains(s) ==> *final(self) == *old(self),
            old(self).unacked_spec().contains(s) ==> {
                &&& final(self).pending_spec() == if again { old(self).pending_spec().push(s) } else { old(self).pending_spec() }
                &&& exists|i: int|
                    0 <= i < old(self).unacked_spec().len() && #[trigger] old(self).unacked_spec()[i] == s
                        && final(self).unacked_spec() == old(self).unacked_spec().remove(i)
            },
            forall|x: u64| #[trigger] final(self).gone_spec(x) == old(self).gone_spec(x),
    {
        if let Some(i) = index_of_u64(&self.unacked, s, Tracked(bud)) {
            let ghost u0 = self.unacked@;
            tick(Tracked(bud), 1);
            let _ = self.unacked.remove_b(i, Tracked(bud));
            if again {
                self.pending.push(s);
            }
            proof {
                assert(u0[i as int] == s);
                assert forall|j: int| 0 <= j < self.unacked@.len() implies #[trigger] self.unacked@[j] <= VARINT_MAX by {
                    assert(self.unacked@[j] == u0[if j < i { j } else { j + 1 }]);
                }
            }
        }
    }
}

/// `retire`'s bound: the ranges scanned and moved up in place, the merged one put in, and the ring's push.
pub open spec fn c_retire() -> nat {
    EVICT_GONE_CAP as nat + 3
}

/// `EvictedCids::settle`'s bound: the sent list's scan and shift, and a push on the owed list.
pub open spec fn c_settle() -> nat {
    2 * EVICT_RETIRE_CAP as nat + 1
}

proof fn lemma_push(v: Seq<(u64, u64)>, r: (u64, u64))
    ensures
        forall|x: u64| #[trigger] in_ranges(v.push(r), x) == (in_ranges(v, x) || r.0 <= x < r.1),
{
    assert forall|x: u64| #[trigger] in_ranges(v.push(r), x) == (in_ranges(v, x) || r.0 <= x < r.1) by {
        if in_ranges(v, x) {
            let i = choose|i: int| 0 <= i < v.len() && (#[trigger] v[i]).0 <= x < v[i].1;
            assert(v.push(r)[i] == v[i]);
        }
        if r.0 <= x < r.1 {
            assert(v.push(r)[v.len() as int] == r);
        }
        if in_ranges(v.push(r), x) {
            let i = choose|i: int| 0 <= i < v.push(r).len() && (#[trigger] v.push(r)[i]).0 <= x < v.push(r)[i].1;
            if i < v.len() {
                assert(v[i] == v.push(r)[i]);
            }
        }
    }
}

} // verus!
