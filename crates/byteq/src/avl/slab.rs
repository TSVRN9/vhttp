//! `avl` on reserved memory: the nodes of every tree of one kind a connection holds sit in one `Slab`, an array of
//! `cap` cells made when the connection is, and a link is a cell's index. No op allocates or frees: an insert takes a
//! cell off the free stack and a removal puts it back, so memory is reserved up front, a removal is O(1) after its walk
//! and dropping a tree needs no recursion. No type here holds a `Box`, so ctmir reads the MIR of every fn that uses it.
//!
//! The proofs are `avl`'s: a handle `Root` views as a `Tree<V>` (`Root::tree`), and each op ensures of the trees what
//! `avl`'s op of the same name ensures. What ties a handle to its cells is ownership: it holds a token
//! (`GhostPointsTo`) per cell of its tree, so an op on one tree cannot change another tree of the slab, and callers need
//! no disjointness facts, only `Root::on(slab.id())`. A caller that wants room for an insert counts: `used()` grows by
//! one a new cell and falls by one a removal.
use super::*;
#[allow(unused_imports)]
use crate::budget::{tick, Budget};
use crate::capvec::Slot;
use vstd::prelude::*;
#[allow(unused_imports)]
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};
#[allow(unused_imports)]
use vstd::resource::Loc;

verus! {

/// The link of an empty tree.
pub const NIL: u32 = 0xFFFF_FFFF;

#[derive(Clone, Copy)]
struct Link {
    key: u64,
    h: u8,
    left: u32,
    right: u32,
}

/// A cell's bytes besides its value's slot: its link and its place in the free stack (checked by rustc below).
pub const LINK_BYTES: usize = 28;

/// What a cell in use holds.
pub ghost struct Cell<V> {
    pub key: u64,
    pub h: u8,
    pub left: u32,
    pub right: u32,
    pub val: V,
}

/// The tokens of a tree's cells, in the tree's shape.
pub tracked enum Own<V> {
    Nil,
    Node { pt: GhostPointsTo<nat, Cell<V>>, left: Box<Own<V>>, right: Box<Own<V>> },
}

/// The tree the tokens spell.
pub open spec fn own_tree<V>(o: Own<V>) -> Tree<V>
    decreases o,
{
    match o {
        Own::Nil => None,
        Own::Node { pt, left, right } => Some(
            Box::new(
                Node {
                    key: pt.value().key,
                    val: pt.value().val,
                    h: pt.value().h,
                    left: own_tree(*left),
                    right: own_tree(*right),
                },
            ),
        ),
    }
}

/// The tokens are of slab `id`, and the links between their cells are the tree's, from `root`.
pub open spec fn own_ok<V>(o: Own<V>, root: u32, id: Loc) -> bool
    decreases o,
{
    match o {
        Own::Nil => root == NIL,
        Own::Node { pt, left, right } => {
            &&& root != NIL
            &&& pt.key() == root as nat
            &&& pt.id() == id
            &&& own_ok(*left, pt.value().left, id)
            &&& own_ok(*right, pt.value().right, id)
        },
    }
}

/// One tree of a slab.
pub struct Root<V> {
    root: u32,
    own: Tracked<Own<V>>,
}

impl<V> Root<V> {
    pub closed spec fn tree(&self) -> Tree<V> {
        own_tree(self.own@)
    }

    /// Its cells are of the slab `id`.
    pub closed spec fn on(&self, id: Loc) -> bool {
        own_ok(self.own@, self.root, id)
    }

    pub fn empty() -> (r: Self)
        ensures
            r.tree() is None,
            forall|id: Loc| #[trigger] r.on(id),
    {
        Root { root: NIL, own: Tracked(Own::Nil) }
    }

    pub fn is_empty(&self, Ghost(id): Ghost<Loc>) -> (r: bool)
        requires
            self.on(id),
        ensures
            r == (self.tree() is None),
    {
        self.root == NIL
    }

    /// Moves the tree out, leaving the empty one.
    pub fn take(&mut self) -> (r: Self)
        ensures
            r == *old(self),
            final(self).tree() is None,
            forall|id: Loc| #[trigger] final(self).on(id),
    {
        let mut e = Self::empty();
        core::mem::swap(self, &mut e);
        e
    }
}

/// A cell in use that is in no tree: an entry on its way in or out of one.
struct Entry<V> {
    idx: u32,
    pt: Tracked<GhostPointsTo<nat, Cell<V>>>,
}

impl<V> Entry<V> {
    spec fn key(&self) -> u64 {
        self.pt@.value().key
    }

    spec fn val(&self) -> V {
        self.pt@.value().val
    }

    spec fn on(&self, id: Loc) -> bool {
        self.idx != NIL && self.pt@.key() == self.idx as nat && self.pt@.id() == id
    }
}

pub struct Slab<V> {
    links: Vec<Link>,
    vals: Vec<Slot<V>>,
    /// The free cells: the first `nfree`, a stack.
    free: Vec<u32>,
    nfree: usize,
    auth: Tracked<GhostMapAuth<nat, Cell<V>>>,
}

/// `Slab::new`: the three arrays' allocations and fills, and the free stack's writes.
pub open spec fn c_slab_new(c: nat) -> nat {
    4 * c + 3
}

proof fn no_node<V>() -> (tracked r: (GhostPointsTo<nat, Cell<V>>, Own<V>, Own<V>))
    requires
        false,
{
    proof_from_false()
}

proof fn own_open<V>(tracked o: Own<V>) -> (tracked r: (GhostPointsTo<nat, Cell<V>>, Own<V>, Own<V>))
    requires
        o is Node,
    ensures
        o == (Own::Node { pt: r.0, left: Box::new(r.1), right: Box::new(r.2) }),
{
    match o {
        Own::Node { pt, left, right } => (pt, *left, *right),
        Own::Nil => no_node(),
    }
}

proof fn own_peek<V>(tracked o: &Own<V>) -> (tracked r: (&GhostPointsTo<nat, Cell<V>>, &Own<V>, &Own<V>))
    requires
        *o is Node,
    ensures
        *o == (Own::Node { pt: *r.0, left: Box::new(*r.1), right: Box::new(*r.2) }),
{
    match o {
        Own::Node { pt, left, right } => (pt, &**left, &**right),
        Own::Nil => proof_from_false(),
    }
}

/// An op that neither takes a cell nor gives one back.
pub open spec fn same_cells<V>(o: Slab<V>, n: Slab<V>) -> bool {
    &&& n.wf()
    &&& n.id() == o.id()
    &&& n.cap() == o.cap()
    &&& n.used() == o.used()
}

impl<V> Slab<V> {
    pub closed spec fn id(&self) -> Loc {
        self.auth@.id()
    }

    /// The cells reserved.
    pub closed spec fn cap(&self) -> nat {
        self.links@.len()
    }

    /// The cells in use.
    pub closed spec fn used(&self) -> nat {
        self.auth@@.dom().len()
    }

    spec fn cell_ok(&self, i: nat) -> bool {
        let c = self.auth@@[i];
        &&& i < self.links@.len()
        &&& self.links@[i as int] == (Link { key: c.key, h: c.h, left: c.left, right: c.right })
        &&& self.vals@[i as int].val() == Some(c.val)
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.links@.len() < NIL
        &&& self.vals@.len() == self.links@.len()
        &&& self.free@.len() == self.links@.len()
        &&& forall|i: nat| #[trigger] self.auth@@.contains_key(i) ==> self.cell_ok(i)
        &&& forall|j: int|
            0 <= j < self.nfree ==> (#[trigger] self.free@[j]) < self.links@.len() && !self.auth@@.contains_key(self.free@[j] as nat)
        &&& forall|j: int, k: int| 0 <= j < k < self.nfree ==> #[trigger] self.free@[j] != #[trigger] self.free@[k]
        &&& self.auth@@.dom().len() + self.nfree == self.links@.len()
    }

    /// `c` cells, all free. The only allocations of the slab's life.
    pub fn new(c: u32, Tracked(bud): Tracked<&mut Budget>) -> (r: Self)
        requires
            1 <= c < NIL,
            old(bud).n() >= c_slab_new(c as nat),
        ensures
            r.wf(),
            r.cap() == c,
            r.used() == 0,
            old(bud).n() - final(bud).n() == c_slab_new(c as nat),
    {
        let n = c as usize;
        tick(Tracked(bud), c as u64);
        let links = vec![Link { key: 0, h: 0, left: NIL, right: NIL }; n];
        tick(Tracked(bud), c as u64);
        let vals: Vec<Slot<V>> = vec![Slot::of(None); n];
        tick(Tracked(bud), c as u64);
        let mut free: Vec<u32> = vec![0u32; n];
        // The three allocations.
        tick(Tracked(bud), 3);
        let ghost b1 = bud.n();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == c,
                free@.len() == n,
                forall|j: int| 0 <= j < i ==> #[trigger] free@[j] == j,
                b1 - bud.n() == i,
                b1 >= n,
            decreases n - i,
        {
            tick(Tracked(bud), 1);
            free.set(i, i as u32);
            i = i + 1;
        }
        let tracked (auth, _s) = GhostMapAuth::<nat, Cell<V>>::new(Map::empty());
        Slab { links, vals, free, nfree: n, auth: Tracked(auth) }
    }

    /// A free cell takes the entry.
    fn alloc(&mut self, k: u64, v: V) -> (r: Entry<V>)
        requires
            old(self).wf(),
            old(self).used() < old(self).cap(),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            final(self).used() == old(self).used() + 1,
            r.on(final(self).id()),
            r.key() == k,
            r.val() == v,
    {
        self.nfree = self.nfree - 1;
        let idx = self.free[self.nfree];
        let i = idx as usize;
        self.links.set(i, Link { key: k, h: 0, left: NIL, right: NIL });
        self.vals.set(i, Slot::of(Some(v)));
        let ghost c = Cell { key: k, h: 0, left: NIL, right: NIL, val: v };
        let tracked pt = self.auth.borrow_mut().insert(idx as nat, c);
        proof {
            assert forall|j: nat| #[trigger] self.auth@@.contains_key(j) implies self.cell_ok(j) by {
                if j != idx as nat {
                    assert(old(self).auth@@.contains_key(j));
                    assert(old(self).cell_ok(j));
                }
            }
        }
        Entry { idx, pt: Tracked(pt) }
    }

    /// The entry leaves its cell, which is free again.
    fn release(&mut self, n: Entry<V>) -> (r: (u64, V))
        requires
            old(self).wf(),
            n.on(old(self).id()),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            final(self).used() + 1 == old(self).used(),
            r == (n.key(), n.val()),
    {
        let i = n.idx as usize;
        let Tracked(pt) = n.pt;
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(n.idx as nat));
        }
        let key = self.links[i].key;
        let mut s: Slot<V> = Slot::of(None);
        self.vals.set_and_swap(i, &mut s);
        let v = match s.out() {
            Some(v) => v,
            None => vstd::pervasive::unreached(),
        };
        proof {
            self.auth.borrow_mut().delete_points_to(pt);
        }
        self.free.set(self.nfree, n.idx);
        self.nfree = self.nfree + 1;
        proof {
            assert forall|j: nat| #[trigger] self.auth@@.contains_key(j) implies self.cell_ok(j) by {
                assert(old(self).auth@@.contains_key(j));
                assert(old(self).cell_ok(j));
            }
        }
        (key, v)
    }

    /// `avl::height`.
    pub fn height(&self, t: &Root<V>) -> (r: u8)
        requires
            self.wf(),
            t.on(self.id()),
        ensures
            r as nat == ht(t.tree()),
    {
        if t.root == NIL {
            0
        } else {
            proof {
                let tracked (pt, _l, _r) = own_peek(t.own.borrow());
                pt.agree(self.auth.borrow());
                assert(self.cell_ok(t.root as nat));
            }
            self.links[t.root as usize].h
        }
    }

    /// A tree's root entry and its two subtrees.
    fn open(&self, t: Root<V>) -> (r: (Root<V>, Entry<V>, Root<V>))
        requires
            self.wf(),
            t.on(self.id()),
            t.tree() is Some,
        ensures
            r.0.on(self.id()),
            r.1.on(self.id()),
            r.2.on(self.id()),
            r.0.tree() == t.tree()->0.left,
            r.2.tree() == t.tree()->0.right,
            r.1.key() == t.tree()->0.key,
            r.1.val() == t.tree()->0.val,
    {
        let Tracked(o) = t.own;
        let tracked (pt, ol, or) = own_open(o);
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(t.root as nat));
        }
        let k = &self.links[t.root as usize];
        (Root { root: k.left, own: Tracked(ol) }, Entry { idx: t.root, pt: Tracked(pt) }, Root { root: k.right, own: Tracked(or) })
    }

    /// `avl::mk`: an entry over balanced, ordered parts. Two height reads and a link write.
    fn mk(&mut self, l: Root<V>, n: Entry<V>, r: Root<V>) -> (t: Root<V>)
        requires
            old(self).wf(),
            l.on(old(self).id()),
            n.on(old(self).id()),
            r.on(old(self).id()),
            wf(l.tree()),
            wf(r.tree()),
            keys_lt(l.tree(), n.key()),
            keys_gt(r.tree(), n.key()),
            ht(l.tree()) <= ht(r.tree()) + 1,
            ht(r.tree()) <= ht(l.tree()) + 1,
            fits(l.tree(), r.tree()),
        ensures
            same_cells(*old(self), *final(self)),
            t.on(final(self).id()),
            wf(t.tree()),
            seq(t.tree()) == seq(l.tree()) + seq![(n.key(), n.val())] + seq(r.tree()),
            ht(t.tree()) == 1 + if ht(l.tree()) >= ht(r.tree()) { ht(l.tree()) } else { ht(r.tree()) },
    {
        proof {
            if seq(l.tree()).len() + seq(r.tree()).len() + 1 < pow2(63) {
                lemma_node_cap(l.tree(), r.tree());
            }
        }
        let hl = self.height(&l);
        let hr = self.height(&r);
        let h = if hl >= hr { hl + 1 } else { hr + 1 };
        let i = n.idx as usize;
        let ghost (k, v) = (n.key(), n.val());
        let Tracked(pt) = n.pt;
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(n.idx as nat));
        }
        let key = self.links[i].key;
        self.links.set(i, Link { key, h, left: l.root, right: r.root });
        let Tracked(ol) = l.own;
        let Tracked(or) = r.own;
        let ghost c = Cell { key: k, h, left: l.root, right: r.root, val: v };
        let ghost a0 = self.auth@@;
        proof {
            pt.update(self.auth.borrow_mut(), c);
            assert(self.auth@@ =~= a0.insert(n.idx as nat, c));
            assert(self.auth@@.dom() =~= a0.dom());
            assert forall|j: nat| #[trigger] self.auth@@.contains_key(j) implies self.cell_ok(j) by {
                assert(old(self).auth@@.contains_key(j));
                assert(old(self).cell_ok(j));
            }
        }
        let tracked o = Own::Node { pt, left: Box::new(ol), right: Box::new(or) };
        Root { root: n.idx, own: Tracked(o) }
    }

    /// `avl::rot_left_b`.
    fn rot_left_b(&mut self, l: Root<V>, n: Entry<V>, r: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (t: Root<V>)
        requires
            old(self).wf(),
            l.on(old(self).id()),
            n.on(old(self).id()),
            r.on(old(self).id()),
            wf(l.tree()),
            wf(r.tree()),
            keys_lt(l.tree(), n.key()),
            keys_gt(r.tree(), n.key()),
            ht(r.tree()) == ht(l.tree()) + 2,
            fits(l.tree(), r.tree()),
            old(bud).n() >= 5,
        ensures
            same_cells(*old(self), *final(self)),
            t.on(final(self).id()),
            wf(t.tree()),
            seq(t.tree()) == seq(l.tree()) + seq![(n.key(), n.val())] + seq(r.tree()),
            ht(r.tree()) <= ht(t.tree()) <= ht(r.tree()) + 1,
            1 <= old(bud).n() - final(bud).n() <= 5,
    {
        let ghost (lt, k, v, r0) = (l.tree(), n.key(), n.val(), r.tree());
        let (rl, rn, rr) = self.open(r);
        let ghost (rk, rv) = (rn.key(), rn.val());
        if self.height(&rl) > self.height(&rr) {
            tick(Tracked(bud), 5);
            proof {
                lemma_rot_double(lt, k, v, r0);
            }
            let (rll, ln, rlr) = self.open(rl);
            let ghost (lk, lv) = (ln.key(), ln.val());
            let ghost (rllt, rlrt, rrt) = (rll.tree(), rlr.tree(), rr.tree());
            let x = self.mk(l, n, rll);
            let y = self.mk(rlr, rn, rr);
            proof {
                lemma_keys_cat(x.tree(), lt, (k, v), rllt, lk);
                lemma_keys_cat(y.tree(), rlrt, (rk, rv), rrt, lk);
            }
            let t = self.mk(x, ln, y);
            proof {
                lemma_seq_rot2(seq(lt), (k, v), seq(rllt), (lk, lv), seq(rlrt), (rk, rv), seq(rrt));
            }
            t
        } else {
            tick(Tracked(bud), 3);
            proof {
                lemma_rot_single(lt, k, v, r0);
            }
            let ghost (rlt, rrt) = (rl.tree(), rr.tree());
            let x = self.mk(l, n, rl);
            proof {
                lemma_keys_cat(x.tree(), lt, (k, v), rlt, rk);
            }
            let t = self.mk(x, rn, rr);
            proof {
                lemma_seq_rot(seq(lt), (k, v), seq(rlt), (rk, rv), seq(rrt));
            }
            t
        }
    }

    /// `avl::rot_right_b`.
    fn rot_right_b(&mut self, l: Root<V>, n: Entry<V>, r: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (t: Root<V>)
        requires
            old(self).wf(),
            l.on(old(self).id()),
            n.on(old(self).id()),
            r.on(old(self).id()),
            wf(l.tree()),
            wf(r.tree()),
            keys_lt(l.tree(), n.key()),
            keys_gt(r.tree(), n.key()),
            ht(l.tree()) == ht(r.tree()) + 2,
            fits(l.tree(), r.tree()),
            old(bud).n() >= 5,
        ensures
            same_cells(*old(self), *final(self)),
            t.on(final(self).id()),
            wf(t.tree()),
            seq(t.tree()) == seq(l.tree()) + seq![(n.key(), n.val())] + seq(r.tree()),
            ht(l.tree()) <= ht(t.tree()) <= ht(l.tree()) + 1,
            1 <= old(bud).n() - final(bud).n() <= 5,
    {
        let ghost (l0, k, v, rt) = (l.tree(), n.key(), n.val(), r.tree());
        let (ll, ln, lr) = self.open(l);
        let ghost (lk, lv) = (ln.key(), ln.val());
        if self.height(&lr) > self.height(&ll) {
            tick(Tracked(bud), 5);
            proof {
                lemma_rot_double_mirror(l0, k, v, rt);
            }
            let (lrl, rn, lrr) = self.open(lr);
            let ghost (rk, rv) = (rn.key(), rn.val());
            let ghost (llt, lrlt, lrrt) = (ll.tree(), lrl.tree(), lrr.tree());
            let x = self.mk(ll, ln, lrl);
            let y = self.mk(lrr, n, r);
            proof {
                lemma_keys_cat(x.tree(), llt, (lk, lv), lrlt, rk);
                lemma_keys_cat(y.tree(), lrrt, (k, v), rt, rk);
            }
            let t = self.mk(x, rn, y);
            proof {
                lemma_seq_rot2(seq(llt), (lk, lv), seq(lrlt), (rk, rv), seq(lrrt), (k, v), seq(rt));
            }
            t
        } else {
            tick(Tracked(bud), 3);
            proof {
                lemma_rot_single_mirror(l0, k, v, rt);
            }
            let ghost (llt, lrt) = (ll.tree(), lr.tree());
            let x = self.mk(lr, n, r);
            proof {
                lemma_keys_cat(x.tree(), lrt, (k, v), rt, lk);
            }
            let t = self.mk(ll, ln, x);
            proof {
                lemma_seq_rot(seq(llt), (lk, lv), seq(lrt), (k, v), seq(rt));
            }
            t
        }
    }

    /// `avl::bal_b`.
    fn bal_b(&mut self, l: Root<V>, n: Entry<V>, r: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (t: Root<V>)
        requires
            old(self).wf(),
            l.on(old(self).id()),
            n.on(old(self).id()),
            r.on(old(self).id()),
            wf(l.tree()),
            wf(r.tree()),
            keys_lt(l.tree(), n.key()),
            keys_gt(r.tree(), n.key()),
            ht(l.tree()) <= ht(r.tree()) + 2,
            ht(r.tree()) <= ht(l.tree()) + 2,
            fits(l.tree(), r.tree()),
            old(bud).n() >= 5,
        ensures
            same_cells(*old(self), *final(self)),
            t.on(final(self).id()),
            wf(t.tree()),
            seq(t.tree()) == seq(l.tree()) + seq![(n.key(), n.val())] + seq(r.tree()),
            vstd::math::max(ht(l.tree()) as int, ht(r.tree()) as int) <= ht(t.tree()) <= vstd::math::max(
                ht(l.tree()) as int,
                ht(r.tree()) as int,
            ) + 1,
            ht(l.tree()) <= ht(r.tree()) + 1 && ht(r.tree()) <= ht(l.tree()) + 1 ==> ht(t.tree()) == vstd::math::max(
                ht(l.tree()) as int,
                ht(r.tree()) as int,
            ) + 1,
            1 <= old(bud).n() - final(bud).n() <= 5,
    {
        let hl = self.height(&l);
        let hr = self.height(&r);
        if hr > hl && hr - hl > 1 {
            self.rot_left_b(l, n, r, Tracked(bud))
        } else if hl > hr && hl - hr > 1 {
            self.rot_right_b(l, n, r, Tracked(bud))
        } else {
            tick(Tracked(bud), 1);
            self.mk(l, n, r)
        }
    }

    /// `avl::join_b` with the entry in its cell.
    fn join_e(&mut self, a: Root<V>, n: Entry<V>, b: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: Root<V>)
        requires
            old(self).wf(),
            a.on(old(self).id()),
            n.on(old(self).id()),
            b.on(old(self).id()),
            wf(a.tree()),
            wf(b.tree()),
            keys_lt(a.tree(), n.key()),
            keys_gt(b.tree(), n.key()),
            seq(a.tree()).len() + seq(b.tree()).len() + 1 < pow2(63),
            old(bud).n() >= c_join() * (vstd::math::abs(ht(a.tree()) - ht(b.tree())) + 1),
        ensures
            same_cells(*old(self), *final(self)),
            r.on(final(self).id()),
            wf(r.tree()),
            seq(r.tree()) == seq(a.tree()) + seq![(n.key(), n.val())] + seq(b.tree()),
            vstd::math::max(ht(a.tree()) as int, ht(b.tree()) as int) <= ht(r.tree()) <= vstd::math::max(
                ht(a.tree()) as int,
                ht(b.tree()) as int,
            ) + 1,
            ht(a.tree()) <= ht(b.tree()) + 1 && ht(b.tree()) <= ht(a.tree()) + 1 ==> ht(r.tree()) == vstd::math::max(
                ht(a.tree()) as int,
                ht(b.tree()) as int,
            ) + 1,
            old(bud).n() - final(bud).n() <= c_join() * (vstd::math::abs(ht(a.tree()) - ht(b.tree())) + 1),
            old(bud).n() - final(bud).n() >= join_min(ht(a.tree()), ht(b.tree())),
        decreases old(bud).n(),
    {
        let ghost (a0, k, v, b0) = (a.tree(), n.key(), n.val(), b.tree());
        tick(Tracked(bud), 1);
        let ha = self.height(&a);
        let hb = self.height(&b);
        if ha > hb && ha - hb > 1 {
            let (al, an, ar) = self.open(a);
            proof {
                lemma_join_right(a0, k, v, b0);
            }
            let c = self.join_e(ar, n, b, Tracked(bud));
            proof {
                lemma_join_right_cat(a0, k, v, b0, c.tree());
            }
            self.bal_b(al, an, c, Tracked(bud))
        } else if hb > ha && hb - ha > 1 {
            let (bl, bn, br) = self.open(b);
            proof {
                lemma_join_left(a0, k, v, b0);
            }
            let c = self.join_e(a, n, bl, Tracked(bud));
            proof {
                lemma_join_left_cat(a0, k, v, b0, c.tree());
            }
            self.bal_b(c, bn, br, Tracked(bud))
        } else {
            self.mk(a, n, b)
        }
    }

    /// `avl::join_b`: `a`, the new entry `(k, v)` and `b`. Takes a cell.
    pub fn join_b(&mut self, a: Root<V>, k: u64, v: V, b: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: Root<V>)
        requires
            old(self).wf(),
            old(self).used() < old(self).cap(),
            a.on(old(self).id()),
            b.on(old(self).id()),
            wf(a.tree()),
            wf(b.tree()),
            keys_lt(a.tree(), k),
            keys_gt(b.tree(), k),
            seq(a.tree()).len() + seq(b.tree()).len() + 1 < pow2(63),
            old(bud).n() >= c_join() * (vstd::math::abs(ht(a.tree()) - ht(b.tree())) + 1),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            final(self).used() == old(self).used() + 1,
            r.on(final(self).id()),
            wf(r.tree()),
            seq(r.tree()) == seq(a.tree()) + seq![(k, v)] + seq(b.tree()),
            vstd::math::max(ht(a.tree()) as int, ht(b.tree()) as int) <= ht(r.tree()) <= vstd::math::max(
                ht(a.tree()) as int,
                ht(b.tree()) as int,
            ) + 1,
            old(bud).n() - final(bud).n() <= c_join() * (vstd::math::abs(ht(a.tree()) - ht(b.tree())) + 1),
            old(bud).n() - final(bud).n() >= join_min(ht(a.tree()), ht(b.tree())),
    {
        let n = self.alloc(k, v);
        self.join_e(a, n, b, Tracked(bud))
    }

    /// `avl::pop_min_b` with the entry in its cell.
    fn pop_min_e(&mut self, t: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: (Root<V>, Entry<V>))
        requires
            old(self).wf(),
            t.on(old(self).id()),
            wf(t.tree()),
            t.tree() is Some,
            old(bud).n() >= c_pop() * (ht(t.tree()) + 1),
        ensures
            same_cells(*old(self), *final(self)),
            r.0.on(final(self).id()),
            r.1.on(final(self).id()),
            wf(r.0.tree()),
            seq![(r.1.key(), r.1.val())] + seq(r.0.tree()) == seq(t.tree()),
            ht(t.tree()) - 1 <= ht(r.0.tree()) <= ht(t.tree()),
            keys_gt(r.0.tree(), r.1.key()),
            keys_ge(t.tree(), r.1.key()),
            old(bud).n() - final(bud).n() <= c_pop() * (ht(t.tree()) + 1),
            old(bud).n() - final(bud).n() >= ht(t.tree()),
        decreases old(bud).n(),
    {
        let ghost t0 = t.tree();
        tick(Tracked(bud), 1);
        proof {
            lemma_node(t0);
        }
        let (l, n, r) = self.open(t);
        let ghost (lt, x, v, rt) = (l.tree(), n.key(), n.val(), r.tree());
        if l.is_empty(Ghost(self.id())) {
            // The empty left child.
            tick(Tracked(bud), 1);
            proof {
                assert(seq(t0) =~= seq![(x, v)] + seq(rt));
                lemma_pop_order(t0, x, v, rt);
            }
            (r, n)
        } else {
            let (l2, m) = self.pop_min_e(l, Tracked(bud));
            let ghost (l2t, mk, mv) = (l2.tree(), m.key(), m.val());
            proof {
                lemma_pop_keys(lt, mk, mv, l2t, x);
            }
            let c = self.bal_b(l2, n, r, Tracked(bud));
            proof {
                lemma_seq_assoc(seq![(mk, mv)], seq(l2t), (x, v), seq(rt));
                lemma_pop_ht(ht(lt), ht(rt), ht(t0), ht(l2t), ht(c.tree()));
                lemma_pop_order(t0, mk, mv, c.tree());
            }
            (c, m)
        }
    }

    /// `avl::pop_min_b`: the least entry leaves. Gives a cell back.
    pub fn pop_min_b(&mut self, t: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: (Root<V>, u64, V))
        requires
            old(self).wf(),
            t.on(old(self).id()),
            wf(t.tree()),
            t.tree() is Some,
            old(bud).n() >= c_pop() * (ht(t.tree()) + 1),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            final(self).used() + 1 == old(self).used(),
            r.0.on(final(self).id()),
            wf(r.0.tree()),
            seq![(r.1, r.2)] + seq(r.0.tree()) == seq(t.tree()),
            ht(t.tree()) - 1 <= ht(r.0.tree()) <= ht(t.tree()),
            keys_gt(r.0.tree(), r.1),
            keys_ge(t.tree(), r.1),
            old(bud).n() - final(bud).n() <= c_pop() * (ht(t.tree()) + 1),
            old(bud).n() - final(bud).n() >= ht(t.tree()),
    {
        let (t2, n) = self.pop_min_e(t, Tracked(bud));
        let (k, v) = self.release(n);
        (t2, k, v)
    }

    /// `avl::join2_b`: two trees, every key of `a` below every key of `b`.
    pub fn join2_b(&mut self, a: Root<V>, b: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: Root<V>)
        requires
            old(self).wf(),
            a.on(old(self).id()),
            b.on(old(self).id()),
            wf(a.tree()),
            wf(b.tree()),
            forall|i: int, j: int|
                0 <= i < seq(a.tree()).len() && 0 <= j < seq(b.tree()).len() ==> #[trigger] seq(a.tree())[i].0 < #[trigger] seq(
                    b.tree(),
                )[j].0,
            seq(a.tree()).len() + seq(b.tree()).len() < pow2(63),
            old(bud).n() >= c_join2() * (vstd::math::max(ht(a.tree()) as int, ht(b.tree()) as int) + 1),
        ensures
            same_cells(*old(self), *final(self)),
            r.on(final(self).id()),
            wf(r.tree()),
            seq(r.tree()) == seq(a.tree()) + seq(b.tree()),
            ht(r.tree()) <= vstd::math::max(ht(a.tree()) as int, ht(b.tree()) as int) + 1,
            old(bud).n() - final(bud).n() <= c_join2() * (vstd::math::max(ht(a.tree()) as int, ht(b.tree()) as int) + 1),
            old(bud).n() - final(bud).n() > ht(b.tree()),
    {
        let ghost (a0, b0) = (a.tree(), b.tree());
        tick(Tracked(bud), 1);
        if b.is_empty(Ghost(self.id())) {
            proof {
                assert(seq(a0) + seq(b0) =~= seq(a0));
            }
            return a;
        }
        let (b2, m) = self.pop_min_e(b, Tracked(bud));
        let ghost (b2t, mk, mv) = (b2.tree(), m.key(), m.val());
        proof {
            lemma_join2_keys(a0, b0, mk, mv, b2t);
        }
        let c = self.join_e(a, m, b2, Tracked(bud));
        proof {
            lemma_seq_assoc(seq(a0), seq(b2t), (mk, mv), seq(b0));
        }
        c
    }
}

// ---- Reads, `split`, and the ops that walk a whole tree.

/// What the walk below `o` returns for `avl::get_le_b`.
spec fn get_le_ok<V>(t: Tree<V>, k: u64, r: Option<(u64, &V)>) -> bool {
    &&& r is Some ==> exists|i: int| #[trigger] last_le(seq(t), k, i, (r->0).0, *(r->0).1)
    &&& r is None ==> keys_gt(t, k)
}

impl<V> Slab<V> {
    /// The value of the cell at `i`, whose token is `pt`.
    fn val_at(&self, i: u32, Tracked(pt): Tracked<&GhostPointsTo<nat, Cell<V>>>) -> (r: &V)
        requires
            self.wf(),
            pt.key() == i as nat,
            pt.id() == self.id(),
        ensures
            *r == pt.value().val,
    {
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(i as nat));
        }
        match self.vals[i as usize].get() {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        }
    }

    /// `avl::get_le_b`: the last entry at or below `k`.
    pub fn get_le_b(&self, t: &Root<V>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(u64, &V)>)
        requires
            self.wf(),
            t.on(self.id()),
            wf(t.tree()),
            old(bud).n() >= c_get() * (ht(t.tree()) + 1),
        ensures
            r is Some ==> exists|i: int| #[trigger] last_le(seq(t.tree()), k, i, (r->0).0, *(r->0).1),
            r is None ==> keys_gt(t.tree(), k),
            old(bud).n() - final(bud).n() <= c_get() * (ht(t.tree()) + 1),
            2 * (old(bud).n() - final(bud).n()) > ht(t.tree()),
    {
        self.get_le_at(t.root, Tracked(t.own.borrow()), k, Tracked(bud))
    }

    fn get_le_at(&self, root: u32, Tracked(o): Tracked<&Own<V>>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<
        (u64, &V),
    >)
        requires
            self.wf(),
            own_ok(*o, root, self.id()),
            wf(own_tree(*o)),
            old(bud).n() >= c_get() * (ht(own_tree(*o)) + 1),
        ensures
            get_le_ok(own_tree(*o), k, r),
            old(bud).n() - final(bud).n() <= c_get() * (ht(own_tree(*o)) + 1),
            2 * (old(bud).n() - final(bud).n()) > ht(own_tree(*o)),
        decreases old(bud).n(),
    {
        let ghost t = own_tree(*o);
        tick(Tracked(bud), 1);
        if root == NIL {
            return None;
        }
        let tracked (pt, ol, or) = own_peek(o);
        let ghost (lt, rt) = (own_tree(*ol), own_tree(*or));
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(root as nat));
            assert(lt == t->0.left && rt == t->0.right);
            assert(wf(lt) && wf(rt));
            assert(ht(lt) + 1 <= ht(t) && ht(rt) + 1 <= ht(t));
        }
        let c = &self.links[root as usize];
        if c.key > k {
            let r = self.get_le_at(c.left, Tracked(ol), k, Tracked(bud));
            proof {
                match r {
                    Some((key, v)) => {
                        let i = choose|i: int| #[trigger] last_le(seq(lt), k, i, key, *v);
                        lemma_get_le_left(t, k, i, key, *v);
                        assert(last_le(seq(t), k, i, (r->0).0, *(r->0).1));
                    },
                    None => lemma_get_le_none(t, k),
                }
            }
            r
        } else {
            match self.get_le_at(c.right, Tracked(or), k, Tracked(bud)) {
                Some((key, v)) => {
                    let res = Some((key, v));
                    proof {
                        let i = choose|i: int| #[trigger] last_le(seq(rt), k, i, key, *v);
                        lemma_get_le_right(t, k, i, key, *v);
                        assert(last_le(seq(t), k, seq(lt).len() + 1 + i, (res->0).0, *(res->0).1));
                    }
                    res
                },
                None => {
                    let res = Some((c.key, self.val_at(root, Tracked(pt))));
                    proof {
                        lemma_get_le_here(t, k);
                        assert(last_le(seq(t), k, seq(lt).len() as int, (res->0).0, *(res->0).1));
                    }
                    res
                },
            }
        }
    }

    /// `avl::first_b`: the least entry.
    pub fn first_b(&self, t: &Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(u64, &V)>)
        requires
            self.wf(),
            t.on(self.id()),
            wf(t.tree()),
            old(bud).n() >= c_first() * (ht(t.tree()) + 1),
        ensures
            (r is Some) == (seq(t.tree()).len() > 0),
            r matches Some(p) ==> p.0 == seq(t.tree())[0].0 && *p.1 == seq(t.tree())[0].1,
            old(bud).n() - final(bud).n() <= c_first() * (ht(t.tree()) + 1),
            2 * (old(bud).n() - final(bud).n()) > ht(t.tree()),
    {
        self.first_at(t.root, Tracked(t.own.borrow()), Tracked(bud))
    }

    fn first_at(&self, root: u32, Tracked(o): Tracked<&Own<V>>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(u64, &V)>)
        requires
            self.wf(),
            own_ok(*o, root, self.id()),
            wf(own_tree(*o)),
            old(bud).n() >= c_first() * (ht(own_tree(*o)) + 1),
        ensures
            (r is Some) == (seq(own_tree(*o)).len() > 0),
            r matches Some(p) ==> p.0 == seq(own_tree(*o))[0].0 && *p.1 == seq(own_tree(*o))[0].1,
            old(bud).n() - final(bud).n() <= c_first() * (ht(own_tree(*o)) + 1),
            2 * (old(bud).n() - final(bud).n()) > ht(own_tree(*o)),
        decreases old(bud).n(),
    {
        let ghost t = own_tree(*o);
        tick(Tracked(bud), 1);
        if root == NIL {
            return None;
        }
        let tracked (pt, ol, _or) = own_peek(o);
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(root as nat));
            lemma_seq_node(t);
            assert(own_tree(*ol) == t->0.left);
            assert(wf(t->0.left));
            assert(ht(t->0.left) + 1 <= ht(t));
        }
        let c = &self.links[root as usize];
        assert(own_ok(*ol, c.left, self.id()));
        if c.left == NIL {
            // The empty left child.
            tick(Tracked(bud), 1);
            Some((c.key, self.val_at(root, Tracked(pt))))
        } else {
            proof {
                assert(*ol is Node);
                lemma_seq_node(t->0.left);
            }
            self.first_at(c.left, Tracked(ol), Tracked(bud))
        }
    }

    /// `avl::contains_b`.
    pub fn contains_b(&self, t: &Root<V>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            t.on(self.id()),
            wf(t.tree()),
            old(bud).n() >= ht(t.tree()) + 1,
        ensures
            r == has_key(t.tree(), k),
            old(bud).n() - final(bud).n() <= ht(t.tree()) + 1,
            old(bud).n() - final(bud).n() >= 1,
    {
        match self.get_le_b(t, k, Tracked(bud)) {
            Some((key, _v)) => {
                proof {
                    let s = seq(t.tree());
                    let i = choose|i: int| #[trigger] last_le(s, k, i, key, *_v);
                    lemma_wf_sorted(t.tree());
                    if has_key(t.tree(), k) {
                        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == k;
                        assert(j <= i) by {
                            if j > i {
                                assert(s[i + 1].0 > k);
                                if j > i + 1 {
                                    assert(s[i + 1].0 < s[j].0);
                                }
                            }
                        }
                        if j < i {
                            assert(s[j].0 < s[i].0);
                        }
                    }
                    if key == k {
                        assert(s[i].0 == k);
                    }
                }
                key == k
            },
            None => {
                proof {
                    let s = seq(t.tree());
                    if has_key(t.tree(), k) {
                        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == k;
                    }
                }
                false
            },
        }
    }

    /// `avl::split_b`: the entries below `k` and those from it on. No entry moves; no cell is taken or given back.
    pub fn split_b(&mut self, t: Root<V>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Root<V>, Root<V>))
        requires
            old(self).wf(),
            t.on(old(self).id()),
            wf(t.tree()),
            seq(t.tree()).len() < pow2(63),
            old(bud).n() >= c_split6() * (ht(t.tree()) + 1),
        ensures
            same_cells(*old(self), *final(self)),
            r.0.on(final(self).id()),
            r.1.on(final(self).id()),
            wf(r.0.tree()),
            wf(r.1.tree()),
            seq(r.0.tree()) + seq(r.1.tree()) == seq(t.tree()),
            keys_lt(r.0.tree(), k),
            keys_ge(r.1.tree(), k),
            ht(r.0.tree()) <= ht(t.tree()),
            ht(r.1.tree()) <= ht(t.tree()),
            old(bud).n() - final(bud).n() <= split_bound(ht(t.tree()), ht(r.0.tree()), ht(r.1.tree())),
            old(bud).n() - final(bud).n() >= split_min(t.tree(), k),
        decreases old(bud).n(),
    {
        let ghost t0 = t.tree();
        tick(Tracked(bud), 1);
        if t.is_empty(Ghost(self.id())) {
            proof {
                assert(seq(t0) + seq(t0) =~= seq(t0));
            }
            return (Root::empty(), Root::empty());
        }
        proof {
            lemma_node(t0);
        }
        let (l, n, r) = self.open(t);
        let ghost (lt, x, v, rt) = (l.tree(), n.key(), n.val(), r.tree());
        let key = self.entry_key(&n);
        if k < key {
            let (a, b) = self.split_b(l, k, Tracked(bud));
            let c = self.split_lt_b(Ghost(lt), Ghost(a.tree()), b, n, r, k, Tracked(bud));
            (a, c)
        } else if k == key {
            let c = self.join_e(Root::empty(), n, r, Tracked(bud));
            proof {
                lemma_split_eq(lt, x, v, rt, c.tree(), k);
                lemma_split_cost_eq(ht(lt), ht(rt), ht(t0), ht(c.tree()), c_join() * (vstd::math::abs(0 - ht(rt)) + 1));
            }
            (l, c)
        } else {
            let (a, b) = self.split_b(r, k, Tracked(bud));
            let c = self.split_gt_b(l, n, Ghost(rt), a, Ghost(b.tree()), k, Tracked(bud));
            (c, b)
        }
    }

    fn entry_key(&self, n: &Entry<V>) -> (r: u64)
        requires
            self.wf(),
            n.on(self.id()),
        ensures
            r == n.key(),
    {
        proof {
            n.pt.borrow().agree(self.auth.borrow());
            assert(self.cell_ok(n.idx as nat));
        }
        self.links[n.idx as usize].key
    }

    /// `avl::split_lt_b`: `split_b`'s join in case `k < x`.
    fn split_lt_b(
        &mut self,
        Ghost(l): Ghost<Tree<V>>,
        Ghost(a): Ghost<Tree<V>>,
        b: Root<V>,
        n: Entry<V>,
        r: Root<V>,
        k: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (c: Root<V>)
        requires
            old(self).wf(),
            b.on(old(self).id()),
            n.on(old(self).id()),
            r.on(old(self).id()),
            wf(b.tree()),
            wf(r.tree()),
            keys_lt(l, n.key()),
            keys_gt(r.tree(), n.key()),
            k < n.key(),
            seq(a) + seq(b.tree()) == seq(l),
            keys_ge(b.tree(), k),
            ht(a) <= ht(l),
            ht(b.tree()) <= ht(l),
            ht(l) <= ht(r.tree()) + 1,
            seq(l).len() + 1 + seq(r.tree()).len() < pow2(63),
            old(bud).n() + 1 + split_bound(ht(l), ht(a), ht(b.tree())) >= c_split6() * (split_ht(l, r.tree()) + 1),
        ensures
            same_cells(*old(self), *final(self)),
            c.on(final(self).id()),
            wf(c.tree()),
            seq(a) + seq(c.tree()) == seq(l) + seq![(n.key(), n.val())] + seq(r.tree()),
            keys_ge(c.tree(), k),
            ht(c.tree()) <= split_ht(l, r.tree()),
            1 + split_bound(ht(l), ht(a), ht(b.tree())) + (old(bud).n() - final(bud).n()) <= split_bound(
                split_ht(l, r.tree()),
                ht(a),
                ht(c.tree()),
            ),
            old(bud).n() - final(bud).n() >= 1,
    {
        let ghost (bt, x, v, rt) = (b.tree(), n.key(), n.val(), r.tree());
        let ghost cs = split_bound(ht(l), ht(a), ht(bt));
        let ghost cj = c_join() * (vstd::math::abs(ht(bt) - ht(rt)) + 1);
        proof {
            // `b` stands in for the join result: only the unconditional clauses are used here.
            lemma_split_lt(l, x, v, rt, a, bt, bt, k);
            lemma_split_cost_pre(ht(l), ht(rt), split_ht(l, rt), ht(a), ht(bt), cs, cj);
        }
        let c = self.join_e(b, n, r, Tracked(bud));
        proof {
            lemma_split_lt(l, x, v, rt, a, bt, c.tree(), k);
            lemma_split_cost_side(ht(l), ht(rt), split_ht(l, rt), ht(a), ht(bt), ht(c.tree()), cs, cj);
        }
        c
    }

    /// `avl::split_gt_b`: `split_lt_b`'s mirror, in case `x < k`.
    fn split_gt_b(
        &mut self,
        l: Root<V>,
        n: Entry<V>,
        Ghost(r): Ghost<Tree<V>>,
        a: Root<V>,
        Ghost(b): Ghost<Tree<V>>,
        k: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (c: Root<V>)
        requires
            old(self).wf(),
            l.on(old(self).id()),
            n.on(old(self).id()),
            a.on(old(self).id()),
            wf(l.tree()),
            wf(a.tree()),
            keys_lt(l.tree(), n.key()),
            keys_gt(r, n.key()),
            n.key() < k,
            seq(a.tree()) + seq(b) == seq(r),
            keys_lt(a.tree(), k),
            ht(a.tree()) <= ht(r),
            ht(b) <= ht(r),
            ht(r) <= ht(l.tree()) + 1,
            seq(l.tree()).len() + 1 + seq(r).len() < pow2(63),
            old(bud).n() + 1 + split_bound(ht(r), ht(a.tree()), ht(b)) >= c_split6() * (split_ht(l.tree(), r) + 1),
        ensures
            same_cells(*old(self), *final(self)),
            c.on(final(self).id()),
            wf(c.tree()),
            seq(c.tree()) + seq(b) == seq(l.tree()) + seq![(n.key(), n.val())] + seq(r),
            keys_lt(c.tree(), k),
            ht(c.tree()) <= split_ht(l.tree(), r),
            1 + split_bound(ht(r), ht(a.tree()), ht(b)) + (old(bud).n() - final(bud).n()) <= split_bound(
                split_ht(l.tree(), r),
                ht(c.tree()),
                ht(b),
            ),
            old(bud).n() - final(bud).n() >= 1,
    {
        let ghost (lt, x, v, at) = (l.tree(), n.key(), n.val(), a.tree());
        let ghost cs = split_bound(ht(r), ht(at), ht(b));
        let ghost cj = c_join() * (vstd::math::abs(ht(lt) - ht(at)) + 1);
        proof {
            // `a` stands in for the join result: only the unconditional clauses are used here.
            lemma_split_gt(lt, x, v, r, at, b, at, k);
            assert(vstd::math::abs(ht(lt) - ht(at)) == vstd::math::abs(ht(at) - ht(lt)));
            lemma_split_cost_pre(ht(r), ht(lt), split_ht(lt, r), ht(b), ht(at), cs, cj);
        }
        let c = self.join_e(l, n, a, Tracked(bud));
        proof {
            lemma_split_gt(lt, x, v, r, at, b, c.tree(), k);
            lemma_split_cost_side(ht(r), ht(lt), split_ht(lt, r), ht(b), ht(at), ht(c.tree()), cs, cj);
        }
        c
    }

    /// Takes the entry at `k` out, when there is one: `split_b` at `k`, `pop_min_b` of the upper part, `join2_b`.
    pub fn remove_b(&mut self, t: Root<V>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Root<V>, Option<V>))
        requires
            old(self).wf(),
            t.on(old(self).id()),
            wf(t.tree()),
            seq(t.tree()).len() < pow2(63),
            old(bud).n() >= c_remove() * (ht(t.tree()) + 1),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            r.0.on(final(self).id()),
            wf(r.0.tree()),
            r.1 is Some == has_key(t.tree(), k),
            r.1 is None ==> seq(r.0.tree()) == seq(t.tree()) && final(self).used() == old(self).used(),
            r.1 matches Some(v) ==> {
                &&& final(self).used() + 1 == old(self).used()
                &&& exists|i: int|
                    0 <= i < seq(t.tree()).len() && #[trigger] seq(t.tree())[i] == (k, v) && seq(r.0.tree()) == seq(t.tree()).remove(i)
            },
            old(bud).n() - final(bud).n() <= c_remove() * (ht(t.tree()) + 1),
            old(bud).n() - final(bud).n() >= 1,
    {
        let ghost t0 = t.tree();
        let ghost s = seq(t0);
        let ghost h = ht(t0);
        proof {
            assert(c_remove() * (h + 1) == c_split6() * (h + 1) + c_first() * (h + 1) + c_pop() * (h + 1) + c_join2() * (h + 1))
                by (nonlinear_arith);
        }
        let (a, b) = self.split_b(t, k, Tracked(bud));
        let ghost (at, bt) = (a.tree(), b.tree());
        proof {
            lemma_split_cost(t0, at, bt, (old(bud).n() - bud.n()) as nat);
        }
        let here = match self.first_b(&b, Tracked(bud)) {
            Some((key, _v)) => key == k,
            None => false,
        };
        if here {
            let (b2, m, v) = self.pop_min_b(b, Tracked(bud));
            proof {
                assert((seq![(m, v)] + seq(b2.tree()))[0] == (m, v));
                lemma_cut_some(t0, at, bt, b2.tree(), k, v);
            }
            let r = self.join2_b(a, b2, Tracked(bud));
            (r, Some(v))
        } else {
            proof {
                lemma_cut_none(t0, at, bt, k);
            }
            (self.join2_b(a, b, Tracked(bud)), None)
        }
    }

    /// `avl::pop_some_b`: the least entries leave, as many as `budget` units pay for, and are dropped here.
    pub fn pop_some_b(&mut self, t: &mut Root<V>, budget: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
        requires
            old(self).wf(),
            old(t).on(old(self).id()),
            wf(old(t).tree()),
            c_pop() * 127 + 2 <= budget,
            old(bud).n() >= budget,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            final(self).used() + r == old(self).used(),
            final(t).on(final(self).id()),
            wf(final(t).tree()),
            r == seq(old(t).tree()).len() - seq(final(t).tree()).len(),
            seq(old(t).tree()).len() > 0 ==> seq(final(t).tree()).len() < seq(old(t).tree()).len(),
            seq(final(t).tree()).len() <= seq(old(t).tree()).len(),
            seq(final(t).tree()) == seq(old(t).tree()).skip(seq(old(t).tree()).len() - seq(final(t).tree()).len()),
            old(bud).n() - final(bud).n() <= budget,
            old(bud).n() - final(bud).n() >= 2 * r + 1,
    {
        let ghost s0 = seq(t.tree());
        let ghost n0 = s0.len();
        let ghost b0 = bud.n();
        let ghost (id, cap, u0) = (self.id(), self.cap(), self.used());
        // The root's height read.
        tick(Tracked(bud), 1);
        let h = self.height(t) as u64;
        proof {
            if let Some(b) = t.tree() {
                assert(b.h <= 126);
            }
            assert(c_pop() == 6);
        }
        let u = 6 * (h + 1) + 1;
        let n = (budget - 1) / u;
        proof {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(u as int, (budget - 1) as int, u as int);
            vstd::arithmetic::div_mod::lemma_div_basics(u as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod((budget - 1) as int, u as int);
            vstd::arithmetic::mul::lemma_mul_is_commutative(n as int, u as int);
            assert(s0.skip(0) =~= s0);
        }
        let mut i: u64 = 0;
        while i < n && !t.is_empty(Ghost(self.id()))
            invariant
                self.wf(),
                self.id() == id,
                self.cap() == cap,
                self.used() + i == u0,
                t.on(id),
                wf(t.tree()),
                ht(t.tree()) <= h,
                u == c_pop() * (h + 1) + 1,
                n * u <= budget - 1,
                1 <= n,
                i <= n,
                seq(t.tree()).len() + i == n0,
                seq(t.tree()) == s0.skip(i as int),
                s0.len() == n0,
                b0 >= budget,
                1 + 2 * i <= b0 - bud.n() <= 1 + i * u,
            decreases bud.n(),
        {
            proof {
                vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(u as int, i as int, 1);
                vstd::arithmetic::mul::lemma_mul_inequality(i + 1, n as int, u as int);
            }
            // The entry's value.
            tick(Tracked(bud), 1);
            let t0 = t.take();
            let ghost tt = t0.tree();
            let (t2, _k, _v) = self.pop_min_b(t0, Tracked(bud));
            proof {
                assert(seq(t2.tree()) =~= s0.skip(i + 1)) by {
                    assert(seq(t2.tree()) =~= seq(tt).skip(1));
                }
            }
            *t = t2;
            i = i + 1;
        }
        proof {
            vstd::arithmetic::mul::lemma_mul_inequality(i as int, n as int, u as int);
        }
        i
    }
}

/// The cost constant of `remove_b`: `split_b`, `first_b`, `pop_min_b` and `join2_b` once each.
pub open spec fn c_remove() -> nat {
    c_split6() + c_first() + c_pop() + c_join2()
}

impl<V> Slab<V> {
    /// `avl::insert_b`: one new entry; `k` must not be a key already. `split_b` at `k` and one `join_b`. Takes a cell.
    pub fn insert_b(&mut self, t: Root<V>, k: u64, v: V, Tracked(bud): Tracked<&mut Budget>) -> (r: Root<V>)
        requires
            old(self).wf(),
            old(self).used() < old(self).cap(),
            t.on(old(self).id()),
            wf(t.tree()),
            !has_key(t.tree(), k),
            seq(t.tree()).len() + 1 < pow2(63),
            old(bud).n() >= c_insert() * (ht(t.tree()) + 1),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            final(self).used() == old(self).used() + 1,
            r.on(final(self).id()),
            wf(r.tree()),
            seq(r.tree()).len() == seq(t.tree()).len() + 1,
            exists|i: int| 0 <= i <= seq(t.tree()).len() && seq(r.tree()) == #[trigger] seq(t.tree()).insert(i, (k, v)),
            forall|x: u64| has_key(r.tree(), x) == (has_key(t.tree(), x) || x == k),
            ht(r.tree()) <= ht(t.tree()) + 1,
            old(bud).n() - final(bud).n() <= c_insert() * (ht(t.tree()) + 1),
            old(bud).n() - final(bud).n() >= 1,
    {
        let ghost t0 = t.tree();
        let ghost s = seq(t0);
        let ghost h = ht(t0);
        proof {
            assert(c_insert() * (h + 1) == c_split6() * (h + 1) + c_join() * (h + 1)) by (nonlinear_arith);
        }
        let (a, b) = self.split_b(t, k, Tracked(bud));
        let ghost (at, bt) = (a.tree(), b.tree());
        let ghost n = seq(at).len() as int;
        proof {
            lemma_split_cost(t0, at, bt, (old(bud).n() - bud.n()) as nat);
            assert(keys_gt(bt, k)) by {
                assert forall|i: int| 0 <= i < seq(bt).len() implies #[trigger] seq(bt)[i].0 > k by {
                    assert(s[n + i] == seq(bt)[i]);
                }
            }
            assert(vstd::math::abs(ht(at) - ht(bt)) <= h);
            assert(c_join() * (vstd::math::abs(ht(at) - ht(bt)) + 1) <= c_join() * (h + 1)) by (nonlinear_arith)
                requires
                    vstd::math::abs(ht(at) - ht(bt)) <= h,
            ;
        }
        let r = self.join_b(a, k, v, b, Tracked(bud));
        proof {
            assert(seq(r.tree()) =~= s.insert(n, (k, v)));
            assert forall|x: u64| has_key(r.tree(), x) == (has_key(t0, x) || x == k) by {
                lemma_has_node::<V>(at, k, v, bt, x);
                lemma_has_cat(seq(at), seq(bt), x);
            }
        }
        r
    }

    /// `avl::free_b`: every entry is dropped and its cell given back, one unit an entry and one an empty child.
    pub fn free_b(&mut self, t: Root<V>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            t.on(old(self).id()),
            old(bud).n() >= c_free() * (2 * seq(t.tree()).len() + 1),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            final(self).used() + seq(t.tree()).len() == old(self).used(),
            old(bud).n() - final(bud).n() == c_free() * (2 * seq(t.tree()).len() + 1),
        decreases old(bud).n(),
    {
        let ghost t0 = t.tree();
        tick(Tracked(bud), 1);
        if t.is_empty(Ghost(self.id())) {
            return;
        }
        let (l, n, r) = self.open(t);
        proof {
            lemma_seq_node(t0);
        }
        let _e = self.release(n);
        self.free_b(l, Tracked(bud));
        self.free_b(r, Tracked(bud));
    }
}

/// The cost constant of `insert_b`: `split_b` and `join_b` once each.
pub open spec fn c_insert() -> nat {
    c_split6() + c_join()
}

/// `split` at `k` found `k` at the head of its upper part: without it, the parts are the tree less that entry.
proof fn lemma_cut_some<V>(t: Tree<V>, a: Tree<V>, b: Tree<V>, b2: Tree<V>, k: u64, v: V)
    requires
        wf(t),
        seq(a) + seq(b) == seq(t),
        seq![(k, v)] + seq(b2) == seq(b),
    ensures
        has_key(t, k),
        seq(t)[seq(a).len() as int] == (k, v),
        seq(a).len() < seq(t).len(),
        seq(a) + seq(b2) == seq(t).remove(seq(a).len() as int),
        forall|i: int, j: int|
            0 <= i < seq(a).len() && 0 <= j < seq(b2).len() ==> #[trigger] seq(a)[i].0 < #[trigger] seq(b2)[j].0,
{
    let s = seq(t);
    let n = seq(a).len() as int;
    lemma_wf_sorted(t);
    assert(seq(b)[0] == (k, v));
    assert(s[n] == seq(b)[0]);
    assert(seq(a) + seq(b2) =~= s.remove(n)) by {
        assert forall|j: int| 0 <= j < seq(b2).len() implies #[trigger] seq(b2)[j] == s[n + 1 + j] by {
            assert(seq(b)[j + 1] == seq(b2)[j]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < seq(a).len() && 0 <= j < seq(b2).len() implies #[trigger] seq(a)[i].0
        < #[trigger] seq(b2)[j].0 by {
        assert(s[i] == seq(a)[i]);
        assert(seq(b)[j + 1] == seq(b2)[j]);
        assert(s[n + 1 + j] == seq(b)[j + 1]);
    }
}

/// `split` at `k` found another key, or none, at the head of its upper part: `k` is no key of the tree.
proof fn lemma_cut_none<V>(t: Tree<V>, a: Tree<V>, b: Tree<V>, k: u64)
    requires
        wf(t),
        wf(b),
        seq(a) + seq(b) == seq(t),
        keys_lt(a, k),
        keys_ge(b, k),
        seq(b).len() > 0 ==> seq(b)[0].0 != k,
    ensures
        !has_key(t, k),
        forall|i: int, j: int|
            0 <= i < seq(a).len() && 0 <= j < seq(b).len() ==> #[trigger] seq(a)[i].0 < #[trigger] seq(b)[j].0,
{
    lemma_wf_sorted(b);
    lemma_has_cat(seq(a), seq(b), k);
    if seq_has(seq(a), k) {
        let i = choose|i: int| 0 <= i < seq(a).len() && (#[trigger] seq(a)[i]).0 == k;
    }
    if seq_has(seq(b), k) {
        let j = choose|j: int| 0 <= j < seq(b).len() && (#[trigger] seq(b)[j]).0 == k;
        if j > 0 {
            assert(seq(b)[0].0 < seq(b)[j].0);
        }
    }
}

// ---- In place: a value swapped under its key, the least key from a bound, and the root's removal.

/// `i` is the first index of `s` whose key is at least `c`, and holds key `key`.
pub open spec fn first_ge<V>(s: Seq<(u64, V)>, c: u64, i: int, key: u64) -> bool {
    &&& 0 <= i < s.len()
    &&& s[i].0 == key
    &&& key >= c
    &&& forall|j: int| 0 <= j < i ==> #[trigger] s[j].0 < c
}

/// What `Slab::ge_b` returns of `t`.
pub open spec fn ge_ok<V>(t: Tree<V>, c: u64, r: Option<u64>) -> bool {
    &&& r is Some ==> exists|i: int| #[trigger] first_ge(seq(t), c, i, r->0)
    &&& r is None ==> forall|j: int| 0 <= j < seq(t).len() ==> #[trigger] seq(t)[j].0 < c
}

/// `t`'s answer from its right subtree's, the root's key being below `c`.
proof fn lemma_ge_right<V>(t: Tree<V>, c: u64, r: Option<u64>)
    requires
        wf(t),
        t is Some,
        t->0.key < c,
        ge_ok(t->0.right, c, r),
    ensures
        ge_ok(t, c, r),
{
    let (lt, rt) = (t->0.left, t->0.right);
    let n = seq(lt).len() as int;
    lemma_seq_node(t);
    assert forall|j: int| 0 <= j <= n implies #[trigger] seq(t)[j].0 < c by {
        if j < n {
            assert(seq(t)[j] == seq(lt)[j]);
        }
    }
    match r {
        Some(key) => {
            let i = choose|i: int| #[trigger] first_ge(seq(rt), c, i, key);
            assert(seq(t)[n + 1 + i] == seq(rt)[i]);
            assert forall|j: int| 0 <= j < n + 1 + i implies #[trigger] seq(t)[j].0 < c by {
                if j > n {
                    assert(seq(t)[j] == seq(rt)[j - n - 1]);
                }
            }
            assert(first_ge(seq(t), c, n + 1 + i, key));
        },
        None => {
            assert forall|j: int| 0 <= j < seq(t).len() implies #[trigger] seq(t)[j].0 < c by {
                if j > n {
                    assert(seq(t)[j] == seq(rt)[j - n - 1]);
                }
            }
        },
    }
}

/// `t`'s answer from its left subtree's, the root's key being at least `c`: the root if the left has none.
proof fn lemma_ge_left<V>(t: Tree<V>, c: u64, r: Option<u64>)
    requires
        wf(t),
        t is Some,
        t->0.key >= c,
        ge_ok(t->0.left, c, r),
    ensures
        ge_ok(t, c, if r is Some { r } else { Some(t->0.key) }),
{
    let lt = t->0.left;
    let n = seq(lt).len() as int;
    lemma_seq_node(t);
    let i = if r is Some { choose|i: int| #[trigger] first_ge(seq(lt), c, i, r->0) } else { n };
    assert forall|j: int| 0 <= j < i implies #[trigger] seq(t)[j].0 < c by {
        assert(seq(t)[j] == seq(lt)[j]);
    }
    let res = if r is Some { r } else { Some(t->0.key) };
    if r is Some {
        assert(seq(t)[i] == seq(lt)[i]);
    }
    assert(first_ge(seq(t), c, i, res->0));
}

/// `n` is `o` with the value of entry `i` (key `k`) now `v`: the same shape and keys.
pub open spec fn swapped<V>(o: Tree<V>, n: Tree<V>, i: int, k: u64, v: V) -> bool {
    &&& wf(n)
    &&& ht(n) == ht(o)
    &&& seq(n) == seq(o).update(i, (k, v))
    &&& n is Some && o is Some
    &&& seq(n->0.left).len() == seq(o->0.left).len()
}

impl<V> Slab<V> {
    /// The least key at least `c`, if any: one descent.
    pub fn ge_b(&self, t: &Root<V>, c: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            t.on(self.id()),
            wf(t.tree()),
            old(bud).n() >= ht(t.tree()) + 1,
        ensures
            ge_ok(t.tree(), c, r),
            old(bud).n() - final(bud).n() <= ht(t.tree()) + 1,
    {
        self.ge_at(t.root, Tracked(t.own.borrow()), c, Tracked(bud))
    }

    fn ge_at(&self, root: u32, Tracked(o): Tracked<&Own<V>>, c: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            own_ok(*o, root, self.id()),
            wf(own_tree(*o)),
            old(bud).n() >= ht(own_tree(*o)) + 1,
        ensures
            ge_ok(own_tree(*o), c, r),
            old(bud).n() - final(bud).n() <= ht(own_tree(*o)) + 1,
        decreases old(bud).n(),
    {
        let ghost t = own_tree(*o);
        tick(Tracked(bud), 1);
        if root == NIL {
            return None;
        }
        let tracked (pt, ol, or) = own_peek(o);
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(root as nat));
            assert(own_tree(*ol) == t->0.left && own_tree(*or) == t->0.right);
            assert(wf(t->0.left) && wf(t->0.right));
            assert(ht(t->0.left) + 1 <= ht(t) && ht(t->0.right) + 1 <= ht(t));
        }
        let n = &self.links[root as usize];
        if n.key < c {
            let r = self.ge_at(n.right, Tracked(or), c, Tracked(bud));
            proof {
                lemma_ge_right(t, c, r);
            }
            r
        } else {
            let r = self.ge_at(n.left, Tracked(ol), c, Tracked(bud));
            proof {
                lemma_ge_left(t, c, r);
            }
            match r {
                Some(k) => Some(k),
                None => Some(n.key),
            }
        }
    }

    /// Swaps the value under key `k` (the `i`-th entry) with `*v`: one descent, no cell taken or given back.
    pub fn swap_b(&mut self, t: &mut Root<V>, k: u64, v: &mut V, Ghost(i): Ghost<int>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(t).on(old(self).id()),
            wf(old(t).tree()),
            0 <= i < seq(old(t).tree()).len(),
            seq(old(t).tree())[i].0 == k,
            old(bud).n() >= ht(old(t).tree()),
        ensures
            same_cells(*old(self), *final(self)),
            final(t).on(final(self).id()),
            swapped(old(t).tree(), final(t).tree(), i, k, *old(v)),
            *final(v) == seq(old(t).tree())[i].1,
            old(bud).n() - final(bud).n() <= ht(old(t).tree()),
    {
        let Root { root, own: Tracked(o) } = t.take();
        let o2 = self.swap_at(root, Tracked(o), k, v, Ghost(i), Tracked(bud));
        *t = Root { root, own: o2 };
    }

    /// The value of the cell at `i`, whose token is `pt`, swapped with `*v`.
    fn swap_val(&mut self, i: u32, Tracked(pt): Tracked<&mut GhostPointsTo<nat, Cell<V>>>, v: &mut V)
        requires
            old(self).wf(),
            old(pt).key() == i as nat,
            old(pt).id() == old(self).id(),
        ensures
            same_cells(*old(self), *final(self)),
            final(pt).key() == i as nat,
            final(pt).id() == old(pt).id(),
            final(pt).value() == (Cell { val: *old(v), ..old(pt).value() }),
            *final(v) == old(pt).value().val,
    {
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(i as nat));
        }
        let mut s: Slot<V> = Slot::of(None);
        self.vals.set_and_swap(i as usize, &mut s);
        let mut x = match s.out() {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        };
        core::mem::swap(&mut x, v);
        self.vals.set(i as usize, Slot::of(Some(x)));
        let ghost a0 = self.auth@@;
        let ghost c = Cell { val: x, ..pt.value() };
        proof {
            pt.update(self.auth.borrow_mut(), c);
            assert(self.auth@@ =~= a0.insert(i as nat, c));
            assert(self.auth@@.dom() =~= a0.dom());
            assert forall|j: nat| #[trigger] self.auth@@.contains_key(j) implies self.cell_ok(j) by {
                assert(old(self).auth@@.contains_key(j));
                assert(old(self).cell_ok(j));
            }
        }
    }

    fn swap_at(&mut self, root: u32, Tracked(o): Tracked<Own<V>>, k: u64, v: &mut V, Ghost(i): Ghost<int>, Tracked(bud): Tracked<
        &mut Budget,
    >) -> (r: Tracked<Own<V>>)
        requires
            old(self).wf(),
            own_ok(o, root, old(self).id()),
            wf(own_tree(o)),
            0 <= i < seq(own_tree(o)).len(),
            seq(own_tree(o))[i].0 == k,
            old(bud).n() >= ht(own_tree(o)),
        ensures
            same_cells(*old(self), *final(self)),
            own_ok(r@, root, final(self).id()),
            swapped(own_tree(o), own_tree(r@), i, k, *old(v)),
            *final(v) == seq(own_tree(o))[i].1,
            old(bud).n() - final(bud).n() <= ht(own_tree(o)),
        decreases old(bud).n(),
    {
        let ghost t0 = own_tree(o);
        proof {
            lemma_wf_sorted(t0);
            lemma_seq_node(t0);
        }
        tick(Tracked(bud), 1);
        let tracked (pt, ol, or) = own_open(o);
        let ghost (l0, r0) = (own_tree(ol), own_tree(or));
        let ghost nl = seq(l0).len() as int;
        proof {
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(root as nat));
            assert(l0 == t0->0.left && r0 == t0->0.right);
            assert(wf(l0) && wf(r0));
            if i < nl {
                assert(seq(t0)[i].0 < seq(t0)[nl].0);
            } else if i > nl {
                assert(seq(t0)[nl].0 < seq(t0)[i].0);
            }
        }
        let n = &self.links[root as usize];
        let (key, left, right) = (n.key, n.left, n.right);
        if k < key {
            let Tracked(ol2) = self.swap_at(left, Tracked(ol), k, v, Ghost(i), Tracked(bud));
            let tracked o2 = Own::Node { pt, left: Box::new(ol2), right: Box::new(or) };
            proof {
                lemma_swap_left(t0, own_tree(o2), i, k, *old(v));
            }
            Tracked(o2)
        } else if k > key {
            let Tracked(or2) = self.swap_at(right, Tracked(or), k, v, Ghost(i - nl - 1), Tracked(bud));
            let tracked o2 = Own::Node { pt, left: Box::new(ol), right: Box::new(or2) };
            proof {
                lemma_swap_right(t0, own_tree(o2), i, k, *old(v));
            }
            Tracked(o2)
        } else {
            let tracked mut pt = pt;
            self.swap_val(root, Tracked(&mut pt), v);
            let tracked o2 = Own::Node { pt, left: Box::new(ol), right: Box::new(or) };
            proof {
                lemma_seq_node(own_tree(o2));
                assert(seq(own_tree(o2)) =~= seq(t0).update(i, (k, *old(v))));
            }
            Tracked(o2)
        }
    }

    /// The root's key. O(1).
    pub fn root_key(&self, t: &Root<V>) -> (r: u64)
        requires
            self.wf(),
            t.on(self.id()),
            t.tree() is Some,
        ensures
            r == t.tree()->0.key,
    {
        proof {
            let tracked (pt, _l, _r) = own_peek(t.own.borrow());
            pt.agree(self.auth.borrow());
            assert(self.cell_ok(t.root as nat));
        }
        self.links[t.root as usize].key
    }

    /// Removes the root's entry: `join2` of its subtrees.
    pub fn pop_root_b(&mut self, t: Root<V>, Tracked(bud): Tracked<&mut Budget>) -> (r: (Root<V>, u64, V))
        requires
            old(self).wf(),
            t.on(old(self).id()),
            wf(t.tree()),
            t.tree() is Some,
            seq(t.tree()).len() < pow2(63),
            old(bud).n() >= c_join2() * ht(t.tree()),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).cap() == old(self).cap(),
            final(self).used() + 1 == old(self).used(),
            r.0.on(final(self).id()),
            wf(r.0.tree()),
            seq(r.0.tree()) == seq(t.tree()->0.left) + seq(t.tree()->0.right),
            r.1 == t.tree()->0.key,
            r.2 == t.tree()->0.val,
            old(bud).n() - final(bud).n() <= c_join2() * ht(t.tree()),
    {
        let ghost t0 = t.tree();
        let (a, n, b) = self.open(t);
        let (k, v) = self.release(n);
        proof {
            lemma_seq_node(t0);
            assert forall|j: int| 0 <= j < seq(b.tree()).len() implies #[trigger] seq(b.tree())[j].0 >= k by {}
            lemma_join2_order(a.tree(), b.tree(), k);
            let m = vstd::math::max(ht(a.tree()) as int, ht(b.tree()) as int);
            assert(c_join2() * (m + 1) == c_join2() * ht(t0));
        }
        (self.join2_b(a, b, Tracked(bud)), k, v)
    }
}

/// `swapped` in the left subtree is `swapped` in the tree.
proof fn lemma_swap_left<V>(t: Tree<V>, n: Tree<V>, i: int, k: u64, v: V)
    requires
        wf(t),
        t is Some,
        n is Some,
        0 <= i < seq(t->0.left).len(),
        seq(t->0.left)[i].0 == k,
        swapped(t->0.left, n->0.left, i, k, v),
        *n->0 == (Node { left: n->0.left, ..*t->0 }),
    ensures
        swapped(t, n, i, k, v),
{
    lemma_seq_node(t);
    lemma_seq_node(n);
    let (l0, l1) = (t->0.left, n->0.left);
    assert forall|j: int| 0 <= j < seq(l1).len() implies #[trigger] seq(l1)[j].0 < n->0.key by {
        assert(seq(l1)[j].0 == seq(l0)[j].0);
    }
    assert(seq(n) =~= seq(t).update(i, (k, v)));
}

/// `swapped` in the right subtree is `swapped` in the tree.
proof fn lemma_swap_right<V>(t: Tree<V>, n: Tree<V>, i: int, k: u64, v: V)
    requires
        wf(t),
        t is Some,
        n is Some,
        0 <= i - seq(t->0.left).len() - 1 < seq(t->0.right).len(),
        seq(t->0.right)[i - seq(t->0.left).len() - 1].0 == k,
        swapped(t->0.right, n->0.right, i - seq(t->0.left).len() - 1, k, v),
        *n->0 == (Node { right: n->0.right, ..*t->0 }),
    ensures
        swapped(t, n, i, k, v),
{
    lemma_seq_node(t);
    lemma_seq_node(n);
    let (r0, r1) = (t->0.right, n->0.right);
    assert forall|j: int| 0 <= j < seq(r1).len() implies #[trigger] seq(r1)[j].0 > n->0.key by {
        assert(seq(r1)[j].0 == seq(r0)[j].0);
    }
    assert(seq(n) =~= seq(t).update(i, (k, v)));
}

} // verus!

const _: () = assert!(core::mem::size_of::<Link>() + core::mem::size_of::<u32>() <= LINK_BYTES);
