//! A set of octet strings with a lookup linear in the string looked up, whatever the set's size: a binary trie over the
//! strings' bits. `load::names` keeps the certificate's names in one. Each bit read ticks the budget.
use byteq::budget::{tick, Budget};
use byteq::capvec::{CapVec, SlotType};
use vstd::prelude::*;

verus! {

/// A trie node: its two children (0 is none: the root is nobody's child), and whether a string ends here.
#[derive(Clone, Copy)]
pub struct Node {
    pub k0: u32,
    pub k1: u32,
    pub end: bool,
}

impl Node {
    pub open spec fn kid(self, c: bool) -> int {
        if c {
            self.k1 as int
        } else {
            self.k0 as int
        }
    }
}

impl SlotType for Node {

}

/// The octets a node's slot takes (rustc checks it, at the end of this file).
pub const NODE_BYTES: usize = 12;

/// A node's slot is no larger than `NODE_BYTES`.
pub closed spec fn node_sized() -> bool {
    byteq::capvec::slot_bytes::<Node>() <= NODE_BYTES
}

pub fn node_size_ok() -> (r: bool)
    ensures
        r ==> node_sized(),
{
    byteq::capvec::x_slot_bytes::<Node>() <= NODE_BYTES
}

/// The strings inserted (`list`), and the bits that lead to each node (`paths`). The nodes are in a buffer made once,
/// with room for all that will come (`new`), so its size is proved and nothing is copied.
pub struct Trie {
    nodes: CapVec<Node>,
    /// `list` is empty.
    empty: bool,
    list: Ghost<Seq<Seq<u8>>>,
    paths: Ghost<Seq<Seq<bool>>>,
}

/// Bit `i % 8` of octet `i / 8` of `k`.
pub open spec fn bit(k: Seq<u8>, i: int) -> bool {
    (k[i / 8] >> ((i % 8) as u8)) & 1 == 1
}

pub open spec fn bits(k: Seq<u8>) -> Seq<bool> {
    Seq::new(8 * k.len(), |i: int| bit(k, i))
}

/// The node the bits `p` lead to from the root.
pub open spec fn walk(nodes: Seq<Node>, p: Seq<bool>) -> Option<int>
    decreases p.len(),
{
    if p.len() == 0 {
        Some(0)
    } else {
        match walk(nodes, p.drop_last()) {
            None => None,
            Some(i) => if nodes[i].kid(p.last()) == 0 {
                None
            } else {
                Some(nodes[i].kid(p.last()))
            },
        }
    }
}

pub open spec fn holds(nodes: Seq<Node>, p: Seq<bool>) -> bool {
    walk(nodes, p) matches Some(i) && nodes[i].end
}

/// Every child is a node whose path is its parent's and one bit more.
spec fn shape(nodes: Seq<Node>, paths: Seq<Seq<bool>>) -> bool {
    &&& 1 <= nodes.len() == paths.len()
    &&& paths[0] == Seq::<bool>::empty()
    &&& forall|i: int, c: bool|
        0 <= i < nodes.len() && #[trigger] nodes[i].kid(c) != 0 ==> 0 < nodes[i].kid(c) < nodes.len()
            && paths[nodes[i].kid(c)] == paths[i].push(c)
}

proof fn lemma_bit_at(a: Seq<u8>, b: Seq<u8>, j: int, t: int)
    requires
        bits(a) == bits(b),
        0 <= j < a.len() == b.len(),
        0 <= t < 8,
    ensures
        ((a[j] >> (t as u8)) & 1 == 1) == ((b[j] >> (t as u8)) & 1 == 1),
{
    let i = 8 * j + t;
    assert(i / 8 == j && i % 8 == t);
    assert(bits(a)[i] == bit(a, i));
    assert(bits(b)[i] == bit(b, i));
}

proof fn lemma_bits_inj(a: Seq<u8>, b: Seq<u8>)
    requires
        bits(a) == bits(b),
    ensures
        a == b,
{
    assert(bits(a).len() == 8 * a.len());
    assert(bits(b).len() == 8 * b.len());
    assert forall|j: int| 0 <= j < a.len() implies a[j] == b[j] by {
        let (x, y) = (a[j], b[j]);
        lemma_bit_at(a, b, j, 0);
        lemma_bit_at(a, b, j, 1);
        lemma_bit_at(a, b, j, 2);
        lemma_bit_at(a, b, j, 3);
        lemma_bit_at(a, b, j, 4);
        lemma_bit_at(a, b, j, 5);
        lemma_bit_at(a, b, j, 6);
        lemma_bit_at(a, b, j, 7);
        assert(x == y) by (bit_vector)
            requires
                ((x >> 0u8) & 1 == 1) == ((y >> 0u8) & 1 == 1),
                ((x >> 1u8) & 1 == 1) == ((y >> 1u8) & 1 == 1),
                ((x >> 2u8) & 1 == 1) == ((y >> 2u8) & 1 == 1),
                ((x >> 3u8) & 1 == 1) == ((y >> 3u8) & 1 == 1),
                ((x >> 4u8) & 1 == 1) == ((y >> 4u8) & 1 == 1),
                ((x >> 5u8) & 1 == 1) == ((y >> 5u8) & 1 == 1),
                ((x >> 6u8) & 1 == 1) == ((y >> 6u8) & 1 == 1),
                ((x >> 7u8) & 1 == 1) == ((y >> 7u8) & 1 == 1),
        ;
    }
    assert(a =~= b);
}

/// The path of the node `p` leads to is `p`: two strings never share an end.
proof fn lemma_walk_path(nodes: Seq<Node>, paths: Seq<Seq<bool>>, p: Seq<bool>)
    requires
        shape(nodes, paths),
    ensures
        walk(nodes, p) matches Some(i) ==> 0 <= i < nodes.len() && paths[i] == p,
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p =~= Seq::<bool>::empty());
    } else {
        lemma_walk_path(nodes, paths, p.drop_last());
        if let Some(i) = walk(nodes, p.drop_last()) {
            assert(p =~= p.drop_last().push(p.last()));
            assert(nodes[i].kid(p.last()) == 0 || paths[nodes[i].kid(p.last())] == paths[i].push(p.last()));
        }
    }
}

/// A childless node added as child `c` of node `i` changes no walk but those that end at it.
proof fn lemma_grow(a: Seq<Node>, b: Seq<Node>, paths: Seq<Seq<bool>>, i: int, c: bool, p: Seq<bool>)
    requires
        shape(a, paths),
        0 <= i < a.len(),
        a[i].kid(c) == 0,
        b.len() == a.len() + 1,
        b[a.len() as int] == (Node { k0: 0, k1: 0, end: false }),
        forall|j: int| 0 <= j < a.len() ==> (#[trigger] b[j]).end == a[j].end,
        forall|j: int, d: bool|
            0 <= j < a.len() ==> #[trigger] b[j].kid(d) == if j == i && d == c {
                a.len() as int
            } else {
                a[j].kid(d)
            },
    ensures
        walk(a, p) is Some ==> walk(b, p) == walk(a, p),
        walk(a, p) is None ==> walk(b, p) is None || walk(b, p) == Some(a.len() as int),
        holds(b, p) == holds(a, p),
    decreases p.len(),
{
    lemma_walk_path(a, paths, p);
    if p.len() > 0 {
        let q = p.drop_last();
        lemma_grow(a, b, paths, i, c, q);
        lemma_walk_path(a, paths, q);
        if let Some(j) = walk(a, q) {
            assert(b[j].kid(p.last()) == if j == i && p.last() == c {
                a.len() as int
            } else {
                a[j].kid(p.last())
            });
        } else if let Some(j) = walk(b, q) {
            assert(b[j].kid(p.last()) == 0);
        }
    }
}

/// `end` set at node `n` changes no walk.
proof fn lemma_mark(a: Seq<Node>, b: Seq<Node>, paths: Seq<Seq<bool>>, p: Seq<bool>)
    requires
        shape(a, paths),
        b.len() == a.len(),
        forall|j: int| 0 <= j < a.len() ==> (#[trigger] b[j]).k0 == a[j].k0 && b[j].k1 == a[j].k1,
    ensures
        walk(b, p) == walk(a, p),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_mark(a, b, paths, p.drop_last());
        lemma_walk_path(a, paths, p.drop_last());
    }
}

/// Bit `i` of `k`.
fn bit_x(k: &[u8], i: usize) -> (r: bool)
    requires
        i < 8 * k@.len(),
    ensures
        r == bits(k@)[i as int],
{
    (k[i / 8] >> ((i % 8) as u8)) & 1 == 1
}

impl Trie {
    /// The strings inserted.
    pub closed spec fn view(&self) -> Seq<Seq<u8>> {
        self.list@
    }

    pub closed spec fn size(&self) -> nat {
        self.nodes@.len()
    }

    /// The nodes there is room for.
    pub closed spec fn room(&self) -> nat {
        self.nodes.cap()
    }

    /// The octets held: the buffer's slots.
    pub open spec fn mem(&self) -> nat {
        NODE_BYTES as nat * self.room()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.nodes.wf()
        &&& shape(self.nodes@, self.paths@)
        &&& self.empty == (self.list@.len() == 0)
        &&& forall|k: Seq<u8>| #[trigger] holds(self.nodes@, bits(k)) <==> self.list@.contains(k)
    }

    /// An empty trie with room for `c` nodes; the work is the buffer's, `c + 1` (`CapVec::with_slots_b`).
    pub fn new(c: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Self)
        requires
            1 <= c,
            old(bu).n() >= c + 1,
        ensures
            r.wf(),
            r@ == Seq::<Seq<u8>>::empty(),
            r.size() == 1,
            r.room() == c,
            old(bu).n() - final(bu).n() == c + 1,
            node_sized() ==> final(bu).asked() <= old(bu).asked() + NODE_BYTES * c,
    {
        let ghost root = seq![Seq::<bool>::empty()];
        let ghost none = Seq::<Seq<u8>>::empty();
        let mut nodes: CapVec<Node> = CapVec::with_slots_b(c, Tracked(bu));
        proof {
            if node_sized() {
                assert(c * byteq::capvec::slot_bytes::<Node>() <= c * NODE_BYTES) by (nonlinear_arith)
                requires
                    byteq::capvec::slot_bytes::<Node>() <= NODE_BYTES,
            ;
            }
        }
        nodes.push(Node { k0: 0, k1: 0, end: false });
        let r = Trie {
            nodes,
            empty: true,
            list: Ghost(none),
            paths: Ghost(root),
        };
        proof {
            assert forall|k: Seq<u8>| #[trigger] holds(r.nodes@, bits(k)) <==> r.list@.contains(k) by {
                lemma_walk_path(r.nodes@, r.paths@, bits(k));
            }
        }
        r
    }

    pub fn is_empty(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self@.len() == 0),
    {
        self.empty
    }

    /// `k` is one of the strings; the work is `k`'s bits.
    pub fn has(&self, k: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            k@.len() <= 0x1000_0000,
            old(bu).n() >= 8 * k@.len(),
        ensures
            r == self@.contains(k@),
            0 <= old(bu).n() - final(bu).n() <= 8 * k@.len(),
            final(bu).asked() <= old(bu).asked(),
    {
        let ghost p = bits(k@);
        let n = 8 * k.len();
        let mut at: usize = 0;
        let mut i: usize = 0;
        proof {
            assert(p.take(0) =~= Seq::<bool>::empty());
        }
        while i < n
            invariant
                bu.asked() <= old(bu).asked(),
                self.wf(),
                k@.len() <= 0x1000_0000,
                n == 8 * k@.len(),
                old(bu).n() >= n,
                bu.n() == old(bu).n() - i,
                p == bits(k@),
                i <= n,
                at < self.nodes@.len(),
                walk(self.nodes@, p.take(i as int)) == Some(at as int),
            decreases n - i,
        {
            tick(Tracked(bu), 1);
            let c = bit_x(k, i);
            let nd = *self.nodes.index(at);
            let j = if c { nd.k1 } else { nd.k0 };
            proof {
                let q = p.take(i as int + 1);
                assert(q.drop_last() =~= p.take(i as int));
                assert(q.last() == c);
                assert(self.nodes@[at as int].kid(c) == j);
                if j == 0 {
                    lemma_off(self.nodes@, p, i as int + 1);
                    assert(!holds(self.nodes@, bits(k@)));
                }
            }
            if j == 0 {
                return false;
            }
            at = j as usize;
            i += 1;
        }
        proof {
            assert(p.take(n as int) =~= p);
            assert(holds(self.nodes@, bits(k@)) == self.nodes@[at as int].end);
        }
        self.nodes.index(at).end
    }

    /// Adds `k`; the work is `k`'s bits.
    pub fn insert(&mut self, k: &[u8], Tracked(bu): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).size() + 8 * k@.len() <= old(self).room() <= 0x1000_0000,
            old(bu).n() >= 8 * k@.len(),
        ensures
            final(self).wf(),
            final(self).room() == old(self).room(),
            final(self)@ == old(self)@.push(k@),
            final(self).size() <= old(self).size() + 8 * k@.len(),
            0 <= old(bu).n() - final(bu).n() <= 8 * k@.len(),
            final(bu).asked() == old(bu).asked(),
    {
        let ghost p = bits(k@);
        let n = 8 * k.len();
        let mut at: usize = 0;
        let mut i: usize = 0;
        proof {
            assert(p.take(0) =~= Seq::<bool>::empty());
        }
        while i < n
            invariant
                bu.asked() == old(bu).asked(),
                self.wf(),
                self.list == old(self).list,
                self.room() == old(self).room(),
                self.nodes@.len() <= old(self).size() + i,
                old(self).size() + 8 * k@.len() <= old(self).room() <= 0x1000_0000,
                n == 8 * k@.len(),
                old(bu).n() >= n,
                bu.n() == old(bu).n() - i,
                p == bits(k@),
                i <= n,
                at < self.nodes@.len(),
                walk(self.nodes@, p.take(i as int)) == Some(at as int),
            decreases n - i,
        {
            tick(Tracked(bu), 1);
            let c = bit_x(k, i);
            let nd = *self.nodes.index(at);
            let j = if c { nd.k1 } else { nd.k0 };
            let ghost q = p.take(i as int + 1);
            proof {
                assert(q.drop_last() =~= p.take(i as int));
                assert(q.last() == c);
                assert(self.nodes@[at as int].kid(c) == j);
            }
            if j == 0 {
                at = self.grow(at, c, Ghost(p.take(i as int)));
                proof {
                    assert(walk(self.nodes@, q) == Some(at as int));
                }
            } else {
                at = j as usize;
            }
            i += 1;
        }
        proof {
            assert(p.take(n as int) =~= p);
        }
        self.mark(at, Ghost(k@));
    }

    /// A new childless node as child `c` of node `at`, which `q` leads to.
    fn grow(&mut self, at: usize, c: bool, Ghost(q): Ghost<Seq<bool>>) -> (r: usize)
        requires
            old(self).wf(),
            old(self).nodes@.len() < old(self).room() <= 0x1000_0000,
            at < old(self).nodes@.len(),
            old(self).nodes@[at as int].kid(c) == 0,
            walk(old(self).nodes@, q) == Some(at as int),
        ensures
            final(self).wf(),
            final(self).list == old(self).list,
            final(self).room() == old(self).room(),
            final(self).nodes@.len() == old(self).nodes@.len() + 1,
            r < final(self).nodes@.len(),
            walk(final(self).nodes@, q) == Some(at as int),
            final(self).nodes@[at as int].kid(c) == r,
            r != 0,
    {
        let ghost a = self.nodes@;
        let ghost pa = self.paths@;
        let j = self.nodes.len();
        let mut nd = *self.nodes.index(at);
        if c {
            nd.k1 = j as u32;
        } else {
            nd.k0 = j as u32;
        }
        self.nodes.set(at, nd);
        self.nodes.push(Node { k0: 0, k1: 0, end: false });
        self.paths = Ghost(pa.push(pa[at as int].push(c)));
        proof {
            let b = self.nodes@;
            assert forall|i: int, d: bool| 0 <= i < a.len() implies #[trigger] b[i].kid(d) == if i == at && d == c {
                a.len() as int
            } else {
                a[i].kid(d)
            } by {}
            assert(shape(b, self.paths@)) by {
                assert forall|i: int, d: bool| 0 <= i < b.len() && #[trigger] b[i].kid(d) != 0 implies 0 < b[i].kid(d)
                    < b.len() && self.paths@[b[i].kid(d)] == self.paths@[i].push(d) by {
                    if i < a.len() && !(i == at && d == c) {
                        assert(a[i].kid(d) != 0);
                    }
                }
            }
            assert forall|k: Seq<u8>| #[trigger] holds(b, bits(k)) <==> self.list@.contains(k) by {
                lemma_grow(a, b, pa, at as int, c, bits(k));
                assert(holds(a, bits(k)) <==> self.list@.contains(k));
            }
            lemma_grow(a, b, pa, at as int, c, q);
        }
        j
    }

    /// Node `at`, which `k`'s bits lead to, is the end of a string: `k`.
    fn mark(&mut self, at: usize, Ghost(k): Ghost<Seq<u8>>)
        requires
            old(self).wf(),
            at < old(self).nodes@.len(),
            walk(old(self).nodes@, bits(k)) == Some(at as int),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(k),
            final(self).room() == old(self).room(),
            final(self).nodes@.len() == old(self).nodes@.len(),
    {
        let ghost a = self.nodes@;
        let ghost l = self.list@;
        let mut nd = *self.nodes.index(at);
        nd.end = true;
        self.nodes.set(at, nd);
        self.empty = false;
        self.list = Ghost(l.push(k));
        proof {
            let b = self.nodes@;
            let pa = self.paths@;
            assert forall|i: int, d: bool| 0 <= i < a.len() implies #[trigger] b[i].kid(d) == a[i].kid(d) by {}
            assert(shape(b, pa)) by {
                assert forall|i: int, d: bool| 0 <= i < b.len() && #[trigger] b[i].kid(d) != 0 implies 0 < b[i].kid(d)
                    < b.len() && pa[b[i].kid(d)] == pa[i].push(d) by {
                    assert(a[i].kid(d) != 0);
                }
            }
            assert forall|x: Seq<u8>| #[trigger] holds(b, bits(x)) <==> self.list@.contains(x) by {
                lemma_mark(a, b, pa, bits(x));
                lemma_walk_path(a, pa, bits(x));
                lemma_walk_path(a, pa, bits(k));
                assert(holds(a, bits(x)) <==> l.contains(x));
                if l.contains(x) {
                    let i = choose|i: int| 0 <= i < l.len() && l[i] == x;
                    assert(l.push(k)[i] == x);
                }
                if x == k {
                    assert(l.push(k)[l.len() as int] == x);
                }
                if walk(a, bits(x)) == Some(at as int) {
                    lemma_bits_inj(x, k);
                }
                if l.push(k).contains(x) && x != k {
                    let i = choose|i: int| 0 <= i < l.push(k).len() && l.push(k)[i] == x;
                    assert(l[i] == x);
                }
            }
        }
    }
}

/// Bits that leave the trie early never come back.
proof fn lemma_off(nodes: Seq<Node>, p: Seq<bool>, i: int)
    requires
        0 <= i <= p.len(),
        walk(nodes, p.take(i)) is None,
    ensures
        walk(nodes, p) is None,
    decreases p.len() - i,
{
    if i < p.len() {
        assert(p.take(i + 1).drop_last() =~= p.take(i));
        lemma_off(nodes, p, i + 1);
    } else {
        assert(p.take(i) =~= p);
    }
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<Node>>() <= NODE_BYTES); // `Trie::mem`
