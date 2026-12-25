//! The unknown transport parameter IDs of one extension (RFC 9000 §7.4's repeat check), added one at a time: a digital
//! search tree (each node holds a key; at depth `t` the walk turns on the key's bit `t`), so an insert walks at most 65
//! nodes whatever the peer sends, with no rebalancing. The nodes lie in chunks of `Plain` words made as they fill, so no
//! call pays for more than one chunk, and the drop is one free per chunk: a constant, however many IDs are held.
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
use vstd::prelude::*;

verus! {

/// Words in a chunk (two per node), and the most chunks: `IDS_MAX` nodes.
pub const W_CHUNK: usize = 512;

pub const W_CHUNKS: usize = 128;

pub const W_MAX: usize = 65536;

/// The most IDs: more than a 65535-octet extension holds (two octets each at least).
pub const IDS_MAX: usize = 32768;

// ---- the word store ----

/// The chunks' words, 8 bytes each, by their capacities.
spec fn chunks_bytes(s: Seq<CapVec<u64>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        chunks_bytes(s.drop_last()) + 8 * s.last().cap() as nat
    }
}

proof fn lemma_chunks_bytes(s: Seq<CapVec<u64>>)
    requires
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).cap() == W_CHUNK,
    ensures
        chunks_bytes(s) == 0x1000 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies (#[trigger] d[j]).cap() == W_CHUNK by {
            assert(d[j] == s[j]);
        }
        lemma_chunks_bytes(d);
        assert(s[s.len() - 1].cap() == W_CHUNK);
    }
}

struct Words {
    outer: CapVec<CapVec<u64>>,
    len: usize,
}

impl Words {
    closed spec fn view(&self) -> Seq<u64> {
        Seq::new(self.len as nat, |i: int| self.outer@[i / (W_CHUNK as int)]@[i % (W_CHUNK as int)])
    }

    closed spec fn chunk_ok(&self, j: int) -> bool {
        let c = self.outer@[j];
        &&& c.wf()
        &&& c.cap() == W_CHUNK
        &&& c@.len() == vstd::math::min(W_CHUNK as int, self.len - W_CHUNK * j)
    }

    closed spec fn wf(&self) -> bool {
        &&& self.outer.wf()
        &&& self.outer.cap() == W_CHUNKS
        &&& self.len <= W_MAX
        &&& self.len == 0 ==> self.outer@.len() == 0
        &&& self.len > 0 ==> W_CHUNK * (self.outer@.len() - 1) < self.len <= W_CHUNK * self.outer@.len()
        &&& forall|j: int| 0 <= j < self.outer@.len() ==> #[trigger] self.chunk_ok(j)
    }

    /// The bytes held: the outer list's slots, all made at once, and each chunk's words, made whole.
    closed spec fn heap_bytes(&self) -> nat {
        CHUNK_SLOT_BYTES as nat * self.outer.cap() + chunks_bytes(self.outer@)
    }

    proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() <= mem_ids(),
            self.heap_bytes() == CHUNK_SLOT_BYTES as nat * W_CHUNKS + 0x1000 * self.outer@.len(),
    {
        let s = self.outer@;
        assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).cap() == W_CHUNK by {
            assert(self.chunk_ok(j));
        }
        lemma_chunks_bytes(s);
        assert(s.len() <= W_CHUNKS);
        assert(mem_ids() == 0x8_2000) by (compute);
    }

    proof fn lemma_at(&self, i: int)
        requires
            self.wf(),
            0 <= i < self.len,
        ensures
            0 <= i / (W_CHUNK as int) < self.outer@.len(),
            0 <= i % (W_CHUNK as int) < self.outer@[i / (W_CHUNK as int)]@.len(),
            self.chunk_ok(i / (W_CHUNK as int)),
            self@[i] == self.outer@[i / (W_CHUNK as int)]@[i % (W_CHUNK as int)],
    {
        assert(self.chunk_ok(i / (W_CHUNK as int)));
    }

    fn new(Tracked(bud): Tracked<&mut Budget>) -> (r: Words)
        requires
            old(bud).n() >= 1 + W_CHUNKS,
        ensures
            final(bud).asked() <= old(bud).asked() + W_CHUNKS as nat * slot_bytes::<CapVec<u64>>(),
            r.wf(),
            r@ == Seq::<u64>::empty(),
            old(bud).n() - final(bud).n() <= 1 + W_CHUNKS,
    {
        tick(Tracked(bud), 1 + W_CHUNKS as u64);
        proof { Budget::ask(bud, W_CHUNKS as nat * slot_bytes::<CapVec<u64>>()); }
        let outer = CapVec::new(W_CHUNKS);
        let r = Words { outer, len: 0 };
        assert(r@ =~= Seq::<u64>::empty());
        r
    }

    fn get(&self, i: usize) -> (r: u64)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r == self@[i as int],
    {
        proof {
            self.lemma_at(i as int);
        }
        *self.outer.index(i / W_CHUNK).index(i % W_CHUNK)
    }

    fn set(&mut self, i: usize, x: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            i < old(self)@.len(),
            old(bud).n() >= 3,
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, x),
            final(self).heap_bytes() == old(self).heap_bytes(),
            old(bud).n() - final(bud).n() <= 3,
    {
        let ghost o = self.outer@;
        proof {
            self.lemma_at(i as int);
        }
        tick(Tracked(bud), 3);
        let j = i / W_CHUNK;
        let mut c = self.outer.replace(j, CapVec::new(0));
        c.set(i % W_CHUNK, x);
        let ghost c1 = c;
        let _ = self.outer.replace(j, c);
        proof {
            assert(self.outer@ =~= o.update(j as int, c1));
            assert forall|k: int| 0 <= k < self.outer@.len() implies #[trigger] self.chunk_ok(k) by {
                if k != j {
                    assert(old(self).chunk_ok(k));
                }
            }
            assert forall|m: int| 0 <= m < self.len implies #[trigger] self@[m] == old(self)@.update(i as int, x)[m] by {
                old(self).lemma_at(m);
            }
            assert(self@ =~= old(self)@.update(i as int, x));
            old(self).lemma_heap();
            self.lemma_heap();
        }
    }

    /// `push`'s step from `o` to `c`: the last chunk gained `x`, or is new and holds only `x`.
    #[verifier::spinoff_prover]
    proof fn lemma_pushed(o: Self, c: Self, x: u64)
        requires
            o.wf(),
            o.len < W_MAX,
            c.len == o.len + 1,
            c.outer.wf(),
            c.outer.cap() == W_CHUNKS,
            c.outer@.len() > 0,
            ({
                let k = c.outer@.len() - 1;
                let b = c.outer@[k];
                &&& W_CHUNK * k <= o.len < W_CHUNK * (k + 1)
                &&& forall|j: int| 0 <= j < k ==> #[trigger] c.outer@[j] == o.outer@[j]
                &&& b.wf()
                &&& b.cap() == W_CHUNK
                &&& b@ == if o.len == W_CHUNK * k {
                    Seq::<u64>::empty()
                } else {
                    o.outer@[k]@
                }.push(x)
            }),
        ensures
            c.wf(),
            c@ == o@.push(x),
    {
        let l = o.len as int;
        let k = c.outer@.len() - 1;
        assert forall|j: int| 0 <= j < c.outer@.len() implies #[trigger] c.chunk_ok(j) by {
            if j < o.outer@.len() {
                assert(o.chunk_ok(j));
            }
        }
        assert forall|i: int| 0 <= i < l + 1 implies #[trigger] c@[i] == o@.push(x)[i] by {
            let j = i / (W_CHUNK as int);
            if i < l {
                o.lemma_at(i);
                assert(j < k ==> c.outer@[j] == o.outer@[j]);
            } else {
                assert(j == k);
                assert(l != W_CHUNK * k ==> o.chunk_ok(k));
            }
        }
        assert(c@ =~= o@.push(x));
    }

    fn push(&mut self, x: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self)@.len() < W_MAX,
            old(bud).n() >= 4 + W_CHUNK,
        ensures
            final(bud).asked() + old(self).heap_bytes() <= old(bud).asked() + final(self).heap_bytes(),
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            old(bud).n() - final(bud).n() <= 4 + W_CHUNK,
    {
        let ghost o = self.outer@;
        if self.len % W_CHUNK == 0 {
            // the new chunk's allocation and zero-fill (ruling R8), then the push
            tick(Tracked(bud), 4 + W_CHUNK as u64);
            proof { Budget::ask(bud, 8 * W_CHUNK as nat); }
            let mut c = CapVec::new(W_CHUNK);
            c.push(x);
            self.outer.push(c);
            assert(self.outer@.drop_last() =~= o);
        } else {
            tick(Tracked(bud), 3);
            let mut c = self.outer.pop().unwrap();
            let ghost cap = c.cap();
            proof {
                assert(old(self).chunk_ok(o.len() - 1));
            }
            c.push(x);
            self.outer.push(c);
            assert(self.outer@.drop_last() =~= o.drop_last());
        }
        self.len = self.len + 1;
        proof {
            Self::lemma_pushed(*old(self), *self, x);
        }
    }
}

// ---- the tree, over its nodes in insertion order ----

/// A node: its key and its two children (0: none; node 0 is the root).
pub struct SNode {
    pub key: u64,
    pub l: int,
    pub r: int,
}

pub open spec fn bit(k: u64, t: nat) -> bool {
    (k >> (t as u64)) & 1 == 1
}

/// `a` and `b` have the same low `t` bits.
pub open spec fn agree(a: u64, b: u64, t: nat) -> bool {
    t == 0 || (t <= 64 && a << ((64 - t) as u64) == b << ((64 - t) as u64))
}

proof fn lemma_agree_step(a: u64, b: u64, t: nat)
    requires
        t < 64,
        agree(a, b, t),
        bit(a, t) == bit(b, t),
    ensures
        agree(a, b, t + 1),
{
    let u = t as u64;
    if t == 0 {
        assert(((a >> 0u64) & 1 == 1) == ((b >> 0u64) & 1 == 1) ==> a << 63u64 == b << 63u64) by (bit_vector);
    } else {
        assert(1 <= u && u < 64 && a << ((64 - u) as u64) == b << ((64 - u) as u64) && ((a >> u) & 1 == 1) == ((b >> u) & 1
            == 1) ==> a << ((63 - u) as u64) == b << ((63 - u) as u64)) by (bit_vector);
        assert((64 - (t + 1)) as u64 == (63 - u) as u64);
    }
}

proof fn lemma_agree_all(a: u64, b: u64)
    requires
        agree(a, b, 64),
    ensures
        a == b,
{
    assert(a << 0u64 == b << 0u64 ==> a == b) by (bit_vector);
}

pub open spec fn kid(n: SNode, b: bool) -> int {
    if b {
        n.r
    } else {
        n.l
    }
}

/// The node `t` turns down `k`'s bits from the root, or -1.
pub open spec fn walk(s: Seq<SNode>, k: u64, t: nat) -> int
    decreases t,
{
    if t == 0 {
        if s.len() > 0 {
            0
        } else {
            -1
        }
    } else {
        let p = walk(s, k, (t - 1) as nat);
        if p < 0 || p >= s.len() {
            -1
        } else {
            let c = kid(s[p], bit(k, (t - 1) as nat));
            if 0 < c < s.len() {
                c
            } else {
                -1
            }
        }
    }
}

/// Every node is where its own key's walk leads, at its depth, and shares the turns of every key that walks to it.
#[verifier::opaque]
pub open spec fn tree_ok(s: Seq<SNode>, dep: Seq<nat>) -> bool {
    &&& dep.len() == s.len()
    &&& forall|j: int| 0 <= j < s.len() ==> 0 <= (#[trigger] s[j]).l < s.len() && 0 <= s[j].r < s.len()
    &&& forall|j: int| 0 <= j < s.len() ==> walk(s, (#[trigger] s[j]).key, dep[j]) == j
    &&& forall|k: u64, t: nat| (#[trigger] walk(s, k, t)) >= 0 ==> dep[walk(s, k, t)] == t && agree(k, s[walk(s, k, t)].key, t)
}

proof fn lemma_walk_dead(s: Seq<SNode>, k: u64, t: nat, u: nat)
    requires
        walk(s, k, t) < 0,
        t <= u,
    ensures
        walk(s, k, u) < 0,
    decreases u,
{
    if t < u {
        lemma_walk_dead(s, k, t, (u - 1) as nat);
    }
}

/// A walk that met no node of key `k` before it ended: no node holds `k`.
proof fn lemma_absent(s: Seq<SNode>, dep: Seq<nat>, k: u64, t: nat)
    requires
        tree_ok(s, dep),
        walk(s, k, t) < 0,
        forall|u: nat| u < t ==> s[#[trigger] walk(s, k, u)].key != k,
    ensures
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).key != k,
{
    reveal(tree_ok);
    assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).key != k by {
        if s[j].key == k {
            assert(walk(s, k, dep[j]) == j);
            if dep[j] >= t {
                lemma_walk_dead(s, k, t, dep[j]);
            }
        }
    }
}

/// `s` with a new leaf of key `k` as node `cur`'s child on side `b`.
pub open spec fn with_leaf(s: Seq<SNode>, cur: int, b: bool, k: u64) -> Seq<SNode> {
    let x = s.len() as int;
    let n = if b {
        SNode { r: x, ..s[cur] }
    } else {
        SNode { l: x, ..s[cur] }
    };
    s.update(cur, n).push(SNode { key: k, l: 0, r: 0 })
}

/// Walks after the leaf is added: a live one is unchanged, a dead one stays dead or now ends at the leaf.
proof fn lemma_walk_leaf(s: Seq<SNode>, dep: Seq<nat>, cur: int, d: nat, k: u64, k2: u64, t: nat)
    requires
        tree_ok(s, dep),
        d < 64,
        walk(s, k, d) == cur,
        0 <= cur < s.len(),
        kid(s[cur], bit(k, d)) == 0,
    ensures
        ({
            let w = walk(s, k2, t);
            let w2 = walk(with_leaf(s, cur, bit(k, d), k), k2, t);
            &&& w >= 0 ==> w2 == w && w < s.len()
            &&& w < 0 ==> w2 == -1 || (w2 == s.len() && t == d + 1 && agree(k2, k, t))
        }),
    decreases t,
{
    if t > 0 {
        let u = (t - 1) as nat;
        lemma_walk_leaf(s, dep, cur, d, k, k2, u);
        reveal(tree_ok);
        let p = walk(s, k2, u);
        if p >= 0 {
            assert(0 <= s[p].l < s.len() && 0 <= s[p].r < s.len());
            if p == cur && bit(k2, u) == bit(k, d) {
                assert(dep[walk(s, k, d)] == d && agree(k, s[cur].key, d));
                assert(dep[walk(s, k2, u)] == u && agree(k2, s[cur].key, u));
                lemma_agree_step(k2, k, d);
            }
        }
    }
}

proof fn lemma_leaf(s: Seq<SNode>, dep: Seq<nat>, cur: int, d: nat, k: u64)
    requires
        tree_ok(s, dep),
        d < 64,
        walk(s, k, d) == cur,
        0 <= cur < s.len(),
        kid(s[cur], bit(k, d)) == 0,
    ensures
        tree_ok(with_leaf(s, cur, bit(k, d), k), dep.push(d + 1)),
{
    let s2 = with_leaf(s, cur, bit(k, d), k);
    let dep2 = dep.push(d + 1);
    let x = s.len() as int;
    assert(tree_ok(s2, dep2)) by {
        assert forall|k2: u64, t: nat| (#[trigger] walk(s2, k2, t)) >= 0 implies dep2[walk(s2, k2, t)] == t && agree(
            k2,
            s2[walk(s2, k2, t)].key,
            t,
        ) by {
            lemma_walk_leaf(s, dep, cur, d, k, k2, t);
            reveal(tree_ok);
            if walk(s, k2, t) >= 0 {
                assert(dep[walk(s, k2, t)] == t);
            }
        }
        assert forall|j: int| 0 <= j < s2.len() implies walk(s2, (#[trigger] s2[j]).key, dep2[j]) == j by {
            if j < x {
                lemma_walk_leaf(s, dep, cur, d, k, s[j].key, dep[j]);
                reveal(tree_ok);
                assert(walk(s, s[j].key, dep[j]) == j);
            } else {
                lemma_walk_leaf(s, dep, cur, d, k, k, d);
                reveal(tree_ok);
                assert(s2[j].key == k && dep2[j] == d + 1);
                assert(walk(s2, k, d) == cur);
                assert(kid(s2[cur], bit(k, d)) == x);
                assert(walk(s2, k, d + 1) == x);
            }
        }
        assert forall|j: int| 0 <= j < s2.len() implies 0 <= (#[trigger] s2[j]).l < s2.len() && 0 <= s2[j].r < s2.len() by {
            reveal(tree_ok);
            if j < x {
                assert(0 <= s[j].l < s.len() && 0 <= s[j].r < s.len());
            }
        }
        reveal(tree_ok);
    }
}

proof fn lemma_root(k: u64)
    ensures
        tree_ok(seq![SNode { key: k, l: 0, r: 0 }], seq![0nat]),
{
    let s = seq![SNode { key: k, l: 0, r: 0 }];
    reveal(tree_ok);
    assert forall|k2: u64, t: nat| (#[trigger] walk(s, k2, t)) >= 0 implies t == 0 by {
        if t > 0 {
            assert(walk(s, k2, 1) == -1) by {
                assert(walk(s, k2, 0) == 0);
            }
            lemma_walk_dead(s, k2, 1, t);
        }
    }
}

/// What a walk's node `cur` at depth `t` says: its children are nodes, and a key other than `k` ends the bits only
/// before the 64th.
proof fn lemma_visit(s: Seq<SNode>, dep: Seq<nat>, k: u64, t: nat, cur: int)
    requires
        tree_ok(s, dep),
        walk(s, k, t) == cur,
        0 <= cur < s.len(),
        t <= 64,
        s[cur].key != k,
    ensures
        t < 64,
        0 <= s[cur].l < s.len(),
        0 <= s[cur].r < s.len(),
{
    reveal(tree_ok);
    assert(agree(k, s[walk(s, k, t)].key, t));
    if t == 64 {
        lemma_agree_all(k, s[cur].key);
    }
}

proof fn lemma_nodes_range(s: Seq<SNode>, dep: Seq<nat>, j: int)
    requires
        tree_ok(s, dep),
        0 <= j < s.len(),
    ensures
        0 <= s[j].l < s.len(),
        0 <= s[j].r < s.len(),
{
    reveal(tree_ok);
}

// ---- the set ----

/// The nodes `w`'s words hold: a key, then the children, 16 bits each.
pub open spec fn nodes(w: Seq<u64>) -> Seq<SNode> {
    Seq::new(w.len() / 2, |j: int| SNode { key: w[2 * j], l: w[2 * j + 1] as int % 0x1_0000, r: w[2 * j + 1] as int / 0x1_0000 })
}

proof fn lemma_node_at(w: Seq<u64>, j: int)
    requires
        0 <= j < w.len() / 2,
    ensures
        nodes(w).len() == w.len() / 2,
        nodes(w)[j].l == w[2 * j + 1] as int % 0x1_0000,
        nodes(w)[j].r == w[2 * j + 1] as int / 0x1_0000,
{
}

/// The keys of `s`, in order.
pub open spec fn keys(s: Seq<SNode>) -> Seq<u64> {
    Seq::new(s.len(), |j: int| s[j].key)
}

/// `attach`'s three word writes are `with_leaf`.
#[verifier::spinoff_prover]
proof fn lemma_attached(w: Seq<u64>, cur: int, b: bool, k: u64, l2: u64)
    requires
        w.len() % 2 == 0,
        0 <= cur < w.len() / 2,
        w.len() / 2 < IDS_MAX,
        w[2 * cur + 1] <= 0xffff_ffff,
        kid(nodes(w)[cur], b) == 0,
        l2 == if b {
            w[2 * cur + 1] + (w.len() / 2) * 0x1_0000
        } else {
            w[2 * cur + 1] + w.len() / 2
        },
    ensures
        nodes(w.update(2 * cur + 1, l2).push(k).push(0)) == with_leaf(nodes(w), cur, b, k),
        keys(with_leaf(nodes(w), cur, b, k)) == keys(nodes(w)).push(k),
{
    let w2 = w.update(2 * cur + 1, l2).push(k).push(0);
    let s2 = with_leaf(nodes(w), cur, b, k);
    assert(w2.len() / 2 == w.len() / 2 + 1);
    assert forall|j: int| 0 <= j < s2.len() implies #[trigger] nodes(w2)[j] == s2[j] by {
        if j < w.len() / 2 && j != cur {
            assert(w2[2 * j] == w[2 * j] && w2[2 * j + 1] == w[2 * j + 1]);
        }
    }
    assert(nodes(w2) =~= s2);
    assert(keys(s2) =~= keys(nodes(w)).push(k));
}

/// One insert's work at most: 65 nodes at 4 units, the child written, two words pushed.
pub open spec fn c_ids_ins() -> nat {
    0x540
}

/// `new`'s work, and the drop's: the outer list and at most `W_CHUNKS` chunks of `Plain` words, one free each.
pub open spec fn c_ids_new() -> nat {
    0x81
}

pub open spec fn c_ids_drop() -> nat {
    0x102
}

/// The bytes of an outer slot, at most (tests/tp.rs measures it): a chunk's `CapVec` without its words.
pub const CHUNK_SLOT_BYTES: usize = 64;

/// The bytes a set holds at most: the outer list's slots, and the words of `W_CHUNKS` chunks (`IdSet::lemma_mem`).
pub open spec fn mem_ids() -> nat {
    W_CHUNKS as nat * (CHUNK_SLOT_BYTES as nat + 8 * W_CHUNK as nat)
}

pub struct IdSet {
    w: Words,
    dep: Ghost<Seq<nat>>,
}

impl View for IdSet {
    type V = Seq<u64>;

    /// The IDs, in the order they were added.
    closed spec fn view(&self) -> Seq<u64> {
        keys(nodes(self.w@))
    }
}

impl IdSet {
    pub closed spec fn wf(&self) -> bool {
        &&& self.w.wf()
        &&& self.w@.len() % 2 == 0
        &&& tree_ok(nodes(self.w@), self.dep@)
    }

    /// The bytes the set holds.
    pub closed spec fn mem_len(&self) -> nat {
        self.w.heap_bytes()
    }

    pub proof fn lemma_mem(&self)
        requires
            self.wf(),
        ensures
            self.mem_len() <= mem_ids(),
    {
        self.w.lemma_heap();
    }

    pub fn new(Tracked(bud): Tracked<&mut Budget>) -> (r: IdSet)
        requires
            old(bud).n() >= c_ids_new(),
        ensures
            final(bud).asked() <= old(bud).asked() + W_CHUNKS as nat * slot_bytes::<CapVec<u64>>(),
            r.wf(),
            r@ == Seq::<u64>::empty(),
            old(bud).n() - final(bud).n() <= c_ids_new(),
    {
        let r = IdSet { w: Words::new(Tracked(bud)), dep: Ghost(Seq::empty()) };
        proof {
            reveal(tree_ok);
            assert forall|k: u64, t: nat| (#[trigger] walk(nodes(r.w@), k, t)) < 0 by {
                lemma_walk_dead(nodes(r.w@), k, 0, t);
            }
            assert(r@ =~= Seq::<u64>::empty());
        }
        r
    }

    /// The new leaf `k` under node `cur`, on the side its bit `t` turns to.
    #[verifier::spinoff_prover]
    fn attach(&mut self, k: u64, cur: usize, t: u64, b: bool, link: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            t < 64,
            b == bit(k, t as nat),
            cur < old(self).w@.len() / 2 < IDS_MAX,
            walk(nodes(old(self).w@), k, t as nat) == cur,
            kid(nodes(old(self).w@)[cur as int], b) == 0,
            link == old(self).w@[2 * cur + 1],
            old(bud).n() >= 11 + 2 * W_CHUNK,
        ensures
            final(bud).asked() + old(self).mem_len() <= old(bud).asked() + final(self).mem_len(),
            final(self).wf(),
            final(self)@ == old(self)@.push(k),
            old(bud).n() - final(bud).n() <= 11 + 2 * W_CHUNK,
    {
        hide(nodes);
        hide(walk);
        hide(with_leaf);
        let ghost s = nodes(self.w@);
        let x = self.w.len / 2;
        let ghost w = self.w@;
        proof {
            lemma_node_at(w, cur as int);
            lemma_nodes_range(s, self.dep@, cur as int);
            assert(s[cur as int].l == link as int % 0x1_0000 && s[cur as int].r == link as int / 0x1_0000);
        }
        let l2 = if b { link + (x as u64) * 0x1_0000 } else { link + x as u64 };
        proof {
            lemma_leaf(s, self.dep@, cur as int, t as nat, k);
            lemma_attached(w, cur as int, b, k, l2);
        }
        self.w.set(2 * cur + 1, l2, Tracked(bud));
        self.w.push(k, Tracked(bud));
        self.w.push(0, Tracked(bud));
        self.dep = Ghost(self.dep@.push((t + 1) as nat));
        proof {
            assert(nodes(self.w@) == with_leaf(s, cur as int, b, k));
        }
    }

    /// Adds `k` unless it is held; whether it was new.
    #[verifier::spinoff_prover]
    pub fn insert(&mut self, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (fresh: bool)
        requires
            old(self).wf(),
            old(self)@.len() < IDS_MAX,
            old(bud).n() >= c_ids_ins(),
        ensures
            final(bud).asked() + old(self).mem_len() <= old(bud).asked() + final(self).mem_len(),
            final(self).wf(),
            fresh == !old(self)@.contains(k),
            final(self)@ == if fresh {
                old(self)@.push(k)
            } else {
                old(self)@
            },
            old(bud).n() - final(bud).n() <= c_ids_ins(),
    {
        let ghost s = nodes(self.w@);
        let ghost dep = self.dep@;
        let ghost n0 = bud.n();
        let x = self.w.len / 2;
        if x == 0 {
            self.w.push(k, Tracked(bud));
            self.w.push(0, Tracked(bud));
            self.dep = Ghost(Seq::empty().push(0nat));
            proof {
                lemma_root(k);
                assert(nodes(self.w@) =~= seq![SNode { key: k, l: 0, r: 0 }]);
                assert(self@ =~= old(self)@.push(k));
            }
            return true;
        }
        let mut cur: usize = 0;
        let mut t: u64 = 0;
        loop
            invariant
                bud.asked() <= old(bud).asked(),
                self == old(self),
                self.wf(),
                s == nodes(self.w@),
                dep == self.dep@,
                x == s.len(),
                1 <= x < IDS_MAX,
                2 * x == self.w@.len(),
                t <= 64,
                cur < x,
                walk(s, k, t as nat) == cur,
                forall|u: nat| u < t ==> s[#[trigger] walk(s, k, u)].key != k,
                n0 == old(bud).n(),
                n0 >= c_ids_ins(),
                n0 - bud.n() == 4 * t,
            decreases 64 - t,
        {
            tick(Tracked(bud), 4);
            let key = self.w.get(2 * cur);
            assert(key == s[cur as int].key);
            if key == k {
                assert(self@[cur as int] == k);
                return false;
            }
            proof {
                lemma_visit(s, dep, k, t as nat, cur as int);
            }
            let link = self.w.get(2 * cur + 1);
            let b = (k >> t) & 1 == 1;
            assert(b == bit(k, t as nat));
            let c = if b { link / 0x1_0000 } else { link % 0x1_0000 };
            assert(c == kid(s[cur as int], b));
            if c == 0 {
                proof {
                    assert(walk(s, k, (t + 1) as nat) == -1);
                    assert forall|u: nat| u < t + 1 implies s[#[trigger] walk(s, k, u)].key != k by {}
                    lemma_absent(s, dep, k, (t + 1) as nat);
                }
                self.attach(k, cur, t, b, link, Tracked(bud));
                return true;
            }
            cur = c as usize;
            t = t + 1;
        }
    }
}

} // verus!

const _: () = assert!(
    core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<u64>>>() <= CHUNK_SLOT_BYTES
);
