//! RFC 9000 §3.1, §3.3, §13.3: what a sending part that was reset still learns of its data. All of it may be acknowledged before the
//! RESET_STREAM is: the stream is then through, and no RESET_STREAM may go any more. A reset part sends no data, so what was sent and not
//! yet acknowledged only shrinks: a count of the pieces in flight says when the last came through, and one that was lost never does.
use vstd::prelude::*;

verus! {

/// Not all can be acknowledged any more: some was lost, or the end was never sent.
pub const TORN: u32 = 0xffff_ffff;

/// The pieces of a reset part that were in flight at the reset and are still. Four bytes, no flag: it fits where a sending part had padding.
pub struct AfterReset {
    /// How many; or `TORN`.
    left: u32,
    /// They.
    out: Ghost<Set<(u64, u64)>>,
    /// The bytes acknowledged.
    got: Ghost<ISet<nat>>,
    /// The end was sent.
    ended: Ghost<bool>,
}

/// Byte `o` is in one of the pieces `f`.
pub open spec fn aloft(f: Set<(u64, u64)>, o: nat) -> bool {
    exists|q: (u64, u64)| #[trigger] f.contains(q) && q.0 <= o < q.1
}

pub open spec fn off_piece(p: (u64, u64), q: (u64, u64)) -> bool {
    p.1 <= q.0 || q.1 <= p.0
}

/// The pieces `f` lie below `se`, apart from each other and from the bytes `g`.
pub open spec fn pieces_apart(f: Set<(u64, u64)>, g: ISet<nat>, se: u64) -> bool {
    &&& forall|q: (u64, u64)| #[trigger] f.contains(q) ==> q.0 < q.1 <= se && forall|o: nat| q.0 <= o < q.1 ==> !#[trigger] g.contains(o)
    &&& forall|p: (u64, u64), q: (u64, u64)| #[trigger] f.contains(p) && #[trigger] f.contains(q) && p != q ==> off_piece(p, q)
}

impl AfterReset {
    pub closed spec fn out_spec(&self) -> Set<(u64, u64)> {
        self.out@
    }

    pub closed spec fn got_spec(&self) -> ISet<nat> {
        self.got@
    }

    pub closed spec fn ended_spec(&self) -> bool {
        self.ended@
    }

    /// Every byte sent and, if it is, the end can say so: what was sent is acknowledged.
    pub closed spec fn whole_spec(&self) -> bool {
        self.left == 0
    }

    /// Of a part that sent `se` bytes.
    #[verifier::opaque]
    pub closed spec fn ok(&self, se: u64) -> bool {
        &&& self.left != TORN ==> self.left == self.out@.len()
        &&& pieces_apart(self.out@, self.got@, se)
        &&& self.left != TORN ==> self.ended@ && forall|o: nat| o < se ==> #[trigger] self.got@.contains(o) || aloft(self.out@, o)
        &&& self.left == TORN ==> !self.ended@ || exists|o: nat| o < se && !#[trigger] self.got@.contains(o) && !aloft(self.out@, o)
    }

    /// Of a part not reset.
    pub fn none() -> (r: AfterReset)
    {
        AfterReset { left: 0, out: Ghost(Set::empty()), got: Ghost(ISet::empty()), ended: Ghost(false) }
    }

    /// The reset of a part with the `left` pieces `f` in flight, the bytes `g` acknowledged, and `se` sent.
    pub fn begin(left: u64, torn: bool, Ghost(f): Ghost<Set<(u64, u64)>>, Ghost(g): Ghost<ISet<nat>>, Ghost(ended): Ghost<bool>, Ghost(se): Ghost<u64>) -> (r: AfterReset)
        requires
            left == f.len(),
            left < TORN,
            pieces_apart(f, g, se),
            !torn ==> ended && forall|o: nat| o < se ==> #[trigger] g.contains(o) || aloft(f, o),
            torn ==> !ended || exists|o: nat| o < se && !#[trigger] g.contains(o) && !aloft(f, o),
        ensures
            r.ok(se),
            r.out_spec() == f,
            r.got_spec() == g,
            r.ended_spec() == ended,
            r.whole_spec() == (left == 0 && !torn),
    {
        let r = AfterReset { left: if torn { TORN } else { left as u32 }, out: Ghost(f), got: Ghost(g), ended: Ghost(ended) };
        proof {
            reveal(AfterReset::ok);
        }
        r
    }

    pub fn whole(&self) -> (r: bool)
        ensures
            r == self.whole_spec(),
    {
        self.left == 0
    }

    /// Whole: every byte sent is acknowledged. And if every byte sent is and the end was sent, it is whole.
    pub proof fn lemma_whole(&self, se: u64)
        requires
            self.ok(se),
        ensures
            self.whole_spec() ==> self.ended_spec() && forall|o: nat| o < se ==> #[trigger] self.got_spec().contains(o),
            self.ended_spec() && (forall|o: nat| o < se ==> #[trigger] self.got_spec().contains(o)) ==> self.whole_spec(),
    {
        reveal(AfterReset::ok);
        let f = self.out@;
        assert(self.got_spec() == self.got@);
        if f.len() == 0 {
            assert(f =~= Set::empty());
            assert(forall|o: nat| !aloft(f, o));
        }
        if self.ended_spec() && (forall|o: nat| o < se ==> #[trigger] self.got_spec().contains(o)) && f.len() > 0 {
            if forall|q: (u64, u64)| !f.contains(q) {
                assert(f =~= Set::empty());
            }
            let q = choose|q: (u64, u64)| f.contains(q);
            assert(f.contains(q));
            assert(self.got_spec().contains(q.0 as nat));
        }
    }

    pub proof fn lemma_out(&self, se: u64)
        requires
            self.ok(se),
        ensures
            forall|q: (u64, u64)| #[trigger] self.out_spec().contains(q) ==> q.0 < q.1 <= se,
    {
        reveal(AfterReset::ok);
    }

    /// Piece `[s, e)` was acknowledged.
    pub fn hit(&mut self, s: u64, e: u64, Ghost(se): Ghost<u64>)
        requires
            old(self).ok(se),
            old(self).out_spec().contains((s, e)),
        ensures
            final(self).ok(se),
            final(self).out_spec() == old(self).out_spec().remove((s, e)),
            forall|o: nat| #[trigger] final(self).got_spec().contains(o) == (old(self).got_spec().contains(o) || s <= o < e),
            final(self).ended_spec() == old(self).ended_spec(),
    {
        let ghost (f, g) = (self.out@, self.got@);
        let ghost p = (s, e);
        let ghost f2 = f.remove(p);
        let ghost g2 = ISet::new(|o: nat| g.contains(o) || s <= o < e);
        proof {
            reveal(AfterReset::ok);
            assert(f2.len() + 1 == f.len());
            assert(f.contains(p));
            assert(s < e <= se);
        }
        if self.left != TORN {
            self.left = self.left - 1;
        }
        self.out = Ghost(f2);
        self.got = Ghost(g2);
        proof {
            assert(pieces_apart(f2, g2, se)) by {
                assert forall|q: (u64, u64)| #[trigger] f2.contains(q) implies q.0 < q.1 <= se && forall|o: nat| q.0 <= o < q.1 ==> !#[trigger] g2.contains(o) by {
                    assert(f.contains(q) && f.contains(p) && q != p);
                    assert(off_piece(q, p));
                }
                assert forall|a: (u64, u64), b: (u64, u64)| #[trigger] f2.contains(a) && #[trigger] f2.contains(b) && a != b implies off_piece(a, b) by {
                    assert(f.contains(a) && f.contains(b));
                }
            }
            if self.left != TORN {
                assert forall|o: nat| o < se implies #[trigger] g2.contains(o) || aloft(f2, o) by {
                    if !g.contains(o) && !(s <= o < e) {
                        let q = choose|q: (u64, u64)| #[trigger] f.contains(q) && q.0 <= o < q.1;
                        assert(f2.contains(q));
                    }
                }
            } else if self.ended@ {
                let o = choose|o: nat| o < se && !#[trigger] g.contains(o) && !aloft(f, o);
                assert(f.contains(p));
                assert(!g2.contains(o));
                if aloft(f2, o) {
                    let q = choose|q: (u64, u64)| #[trigger] f2.contains(q) && q.0 <= o < q.1;
                    assert(f.contains(q));
                }
            }
        }
    }

    /// Piece `[s, e)` was lost, and is not sent again.
    pub fn miss(&mut self, s: u64, e: u64, Ghost(se): Ghost<u64>)
        requires
            old(self).ok(se),
            old(self).out_spec().contains((s, e)),
        ensures
            final(self).ok(se),
            final(self).out_spec() == old(self).out_spec().remove((s, e)),
            final(self).got_spec() == old(self).got_spec(),
            final(self).ended_spec() == old(self).ended_spec(),
            !final(self).whole_spec(),
    {
        let ghost (f, g) = (self.out@, self.got@);
        let ghost p = (s, e);
        let ghost f2 = f.remove(p);
        proof {
            reveal(AfterReset::ok);
            assert(f2.len() + 1 == f.len());
        }
        self.left = TORN;
        self.out = Ghost(f2);
        proof {
            assert forall|a: (u64, u64), b: (u64, u64)| #[trigger] f2.contains(a) && #[trigger] f2.contains(b) && a != b implies off_piece(a, b) by {
                assert(f.contains(a) && f.contains(b));
            }
            assert forall|q: (u64, u64)| #[trigger] f2.contains(q) implies q.0 < q.1 <= se && forall|o: nat| q.0 <= o < q.1 ==> !#[trigger] g.contains(o) by {
                assert(f.contains(q));
            }
            let o = s as nat;
            assert(f.contains(p));
            assert(!g.contains(o) && o < se);
            if aloft(f2, o) {
                let q = choose|q: (u64, u64)| #[trigger] f2.contains(q) && q.0 <= o < q.1;
                assert(f.contains(q) && f.contains(p) && q != p);
                assert(off_piece(q, p));
            }
            assert(o < se && !g.contains(o) && !aloft(f2, o));
            assert(pieces_apart(f2, g, se));
            assert(!self.got@.contains(o) && !aloft(self.out@, o));
        }
    }
}

} // verus!
