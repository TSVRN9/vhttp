//! A node read where it lies, in the bytes of its page: a search looks at keys and copies nothing. What it answers is said of the
//! node's cells in the words of the decoded search (`Cells::find`), and those words leave one answer (`lemma_one_place`).
use crate::node::*;
use crate::order::*;
use crate::store::PAGE;
#[cfg(verus_only)]
use crate::tree::splice;
#[cfg(verus_only)]
use crate::update::{entry, opt, place};
use dbspec::bytes::*;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub struct Node {
    pub b: Arc<Vec<u8>>,
    pub leaf: bool,
    /// How many cells it has.
    pub n: usize,
    pub c: Ghost<Seq<CellV>>,
}

/// Cell `i` begins at byte `at`; past the last one, the cells end there.
pub open spec fn lies(c: Seq<CellV>, i: int, at: int) -> bool {
    0 <= i <= c.len() && at == 4 + size(c.take(i))
}

/// `n` cells have a key at or before `key`.
pub open spec fn up_to(c: Seq<CellV>, key: Bytes, n: int) -> bool {
    &&& 0 <= n <= c.len()
    &&& forall|j: int| 0 <= j < n ==> lex_le((#[trigger] c[j]).k, key)
    &&& forall|j: int| n <= j < c.len() ==> lex_lt(key, (#[trigger] c[j]).k)
}

/// `n` cells have a key before `key`.
pub open spec fn below(c: Seq<CellV>, key: Bytes, n: int) -> bool {
    &&& 0 <= n <= c.len()
    &&& forall|j: int| 0 <= j < n ==> lex_lt((#[trigger] c[j]).k, key)
    &&& forall|j: int| n <= j < c.len() ==> lex_le(key, (#[trigger] c[j]).k)
}

/// Two searches that promise `up_to` answer the same, and so do two that promise `below`.
pub proof fn lemma_one_place(c: Seq<CellV>, key: Bytes, n: int, m: int)
    ensures
        up_to(c, key, n) && up_to(c, key, m) ==> n == m,
        below(c, key, n) && below(c, key, m) ==> n == m,
{
    broadcast use order;

    if n < m && m <= c.len() && 0 <= n {
        assert(c[n].k == c[n].k);
    } else if m < n && n <= c.len() && 0 <= m {
        assert(c[m].k == c[m].k);
    }
}

/// From cell `i` on all keys are after that of `i`.
proof fn lemma_after(c: Seq<CellV>, i: int, key: Bytes)
    requires
        sorted(c),
        0 <= i < c.len(),
    ensures
        lex_lt(key, c[i].k) ==> forall|j: int| i <= j < c.len() ==> lex_lt(key, (#[trigger] c[j]).k),
        lex_le(key, c[i].k) ==> forall|j: int| i <= j < c.len() ==> lex_le(key, (#[trigger] c[j]).k),
{
    broadcast use order;

    assert forall|j: int| i < j < c.len() implies lex_lt(c[i].k, (#[trigger] c[j]).k) by {}
}

/// The bytes of a node in which `g` took the place of cells `i` to `j`: those before, those of `g`, those after.
proof fn lemma_spliced(leaf: bool, c: Seq<CellV>, i: int, j: int, g: Seq<CellV>)
    requires
        0 <= i <= j <= c.len(),
        size(c) <= CAP,
    ensures
        ({
            let (at, at2, end) = (4 + size(c.take(i)) as int, 4 + size(c.take(j)) as int, 4 + size(c) as int);
            let b = enc(leaf, c);
            &&& 4 <= at <= end <= b.len()
            &&& 4 <= at2 <= end
            &&& b.subrange(4, at) == body(c.take(i))
            &&& b.subrange(at2, end) == body(c.skip(j))
            &&& splice(c, i, j, g).len() == c.len() - (j - i) + g.len()
            &&& body(splice(c, i, j, g)) == body(c.take(i)) + body(g) + body(c.skip(j))
        }),
{
    hide(enc);
    hide(body);
    hide(size);
    let (a, z) = (c.take(i), c.skip(j));
    let (at, at2, end) = (4 + size(a) as int, 4 + size(c.take(j)) as int, 4 + size(c) as int);
    let b = enc(leaf, c);
    lemma_enc(leaf, c);
    lemma_body_len(c);
    lemma_body_len(a);
    lemma_body_len(c.take(j));
    lemma_body_len(c.skip(i));
    lemma_body_len(z);
    assert(splice(c, i, j, g) =~= a + g + z);
    lemma_body_add(a + g, z);
    lemma_body_add(a, g);
    assert(c =~= a + c.skip(i));
    assert(c =~= c.take(j) + z);
    lemma_body_add(a, c.skip(i));
    lemma_body_add(c.take(j), z);
    assert(b.subrange(4, end) == body(c));
    assert(body(c).take(at - 4) =~= body(a));
    assert(b.subrange(4, end).take(at - 4) =~= b.subrange(4, at));
    assert(body(c).skip(at2 - 4) =~= body(z));
    assert(b.subrange(4, end).skip(at2 - 4) =~= b.subrange(at2, end));
}

/// The bytes of the entry, if there is one.
fn push_entry(r: &mut Vec<u8>, key: &[u8], val: &Option<Vec<u8>>)
    requires
        key@.len() < 65536,
        val matches Some(v) ==> v@.len() < 65536,
    ensures
        final(r)@ == old(r)@ + body(entry(key@, opt(*val))),
{
    let ghost g = entry(key@, opt(*val));
    let ghost r0 = r@;
    if let Some(v) = val {
        let ghost x = CellV { k: key@, v: v@ };
        put_le(r, key.len() as u64, 2);
        put_le(r, v.len() as u64, 2);
        r.extend_from_slice(key);
        r.extend_from_slice(v.as_slice());
        assert(r@ =~= r0 + enc_cell(x));
        proof {
            assert(g.drop_last() =~= Seq::empty());
            assert(body(g.drop_last()) =~= Seq::empty());
            assert(g.last() == x);
            assert(body(g) =~= enc_cell(x));
        }
    } else {
        assert(body(g) =~= Seq::empty());
        assert(r@ =~= r0 + body(g));
    }
}

/// Zeros after the cells `s`.
fn fill(r: &mut Vec<u8>, Ghost(leaf): Ghost<bool>, Ghost(s): Ghost<Seq<CellV>>)
    requires
        size(s) <= CAP,
        old(r)@ == head(leaf, s.len()) + body(s),
    ensures
        final(r)@ == enc(leaf, s),
        final(r)@.len() == PAGE,
{
    proof {
        lemma_le_len(s.len(), 2);
        lemma_body_len(s);
        lemma_enc(leaf, s);
    }
    pad(r, PAGE);
    assert(r@ =~= enc(leaf, s));
}

proof fn lemma_assoc(w: Bytes, x: Bytes, y: Bytes, z: Bytes)
    ensures
        w + x + y + z == w + (x + y + z),
{
    assert(w + x + y + z =~= w + (x + y + z));
}

proof fn lemma_entry_len(key: Bytes, val: Option<Bytes>)
    ensures
        entry(key, val).len() == if val is Some { 1int } else { 0 },
{
}

/// A page's beginning: the head of `n` cells, bytes 4 to `at` of `b`, the entry, bytes `at2` to `end`.
fn joined(b: &Vec<u8>, leaf: bool, n: usize, at: usize, at2: usize, end: usize, key: &[u8], val: &Option<Vec<u8>>) -> (r: Vec<u8>)
    requires
        4 <= at <= b@.len(),
        at2 <= end <= b@.len(),
        key@.len() < 65536,
        val matches Some(v) ==> v@.len() < 65536,
    ensures
        r@ == head(leaf, n as nat) + b@.subrange(4, at as int) + body(entry(key@, opt(*val))) + b@.subrange(at2 as int, end as int),
{
    hide(entry);
    hide(body);
    let mut r: Vec<u8> = Vec::with_capacity(PAGE);
    r.push(if leaf { 1u8 } else { 2u8 });
    r.push(0u8);
    put_le(&mut r, n as u64, 2);
    assert(r@ =~= head(leaf, n as nat));
    add_slice(&mut r, b, 4, at - 4);
    push_entry(&mut r, key, val);
    add_slice(&mut r, b, at2, end - at2);
    r
}

impl Node {
    pub open spec fn ok(&self) -> bool {
        &&& self.b@ == enc(self.leaf, self.c@)
        &&& size(self.c@) <= CAP
        &&& self.n == self.c@.len()
    }

    pub fn new(b: Arc<Vec<u8>>, Ghost(leaf): Ghost<bool>, Ghost(c): Ghost<Seq<CellV>>) -> (r: Node)
        requires
            b@ == enc(leaf, c),
            size(c) <= CAP,
        ensures
            r.ok(),
            r.leaf == leaf,
            r.c@ == c,
    {
        proof {
            lemma_enc(leaf, c);
            lemma_size_len(c);
            lemma_p256();
        }
        let l = b[0] == 1;
        let n = get_le(&b, 2, 2, Ghost(c.len() as u64)) as usize;
        Node { b, leaf: l, n, c: Ghost(c) }
    }

    /// The node, decoded.
    pub fn cells(&self) -> (r: Cells)
        requires
            self.ok(),
        ensures
            r@ == self.c@,
    {
        decode(&self.b, Ghost(self.leaf), Ghost(self.c@)).1
    }

    /// The lengths of the key and the value of the cell at `at`.
    pub fn lens(&self, at: usize, Ghost(i): Ghost<int>) -> (r: (usize, usize))
        requires
            self.ok(),
            lies(self.c@, i, at as int),
            i < self.c@.len(),
        ensures
            r.0 == self.c@[i].k.len(),
            r.1 == self.c@[i].v.len(),
            at + 4 + r.0 + r.1 <= PAGE,
            lies(self.c@, i + 1, at + 4 + r.0 + r.1),
    {
        proof {
            lemma_enc(self.leaf, self.c@);
            lemma_enc_cell_at(self.leaf, self.c@, i);
            lemma_p256();
        }
        let k = get16(&self.b, at);
        let v = get16(&self.b, at + 2);
        proof {
            let x = self.c@[i];
            lemma_le_inj(k as nat, x.k.len(), 2);
            lemma_le_inj(v as nat, x.v.len(), 2);
        }
        (k, v)
    }

    /// The key of the cell at `at`, `len` bytes long.
    pub fn key(&self, at: usize, len: usize, Ghost(i): Ghost<int>) -> (r: &[u8])
        requires
            self.ok(),
            lies(self.c@, i, at as int),
            i < self.c@.len(),
            len == self.c@[i].k.len(),
        ensures
            r@ == self.c@[i].k,
    {
        proof {
            lemma_enc(self.leaf, self.c@);
            lemma_enc_cell_at(self.leaf, self.c@, i);
        }
        slice_subrange(self.b.as_slice(), at + 4, at + 4 + len)
    }

    /// Its value, `len` bytes long, after a key of `k` bytes.
    pub fn val(&self, at: usize, k: usize, len: usize, Ghost(i): Ghost<int>) -> (r: &[u8])
        requires
            self.ok(),
            lies(self.c@, i, at as int),
            i < self.c@.len(),
            k == self.c@[i].k.len(),
            len == self.c@[i].v.len(),
        ensures
            r@ == self.c@[i].v,
    {
        proof {
            lemma_enc(self.leaf, self.c@);
            lemma_enc_cell_at(self.leaf, self.c@, i);
        }
        slice_subrange(self.b.as_slice(), at + 4 + k, at + 4 + k + len)
    }

    /// The page that the value of the cell at `at` points to.
    pub fn kid(&self, at: usize, Ghost(i): Ghost<int>, Ghost(id): Ghost<u64>) -> (r: u64)
        requires
            self.ok(),
            lies(self.c@, i, at as int),
            i < self.c@.len(),
            self.c@[i].v == ptr(id),
        ensures
            r == id,
    {
        let (k, _) = self.lens(at, Ghost(i));
        proof {
            lemma_enc(self.leaf, self.c@);
            lemma_enc_cell_at(self.leaf, self.c@, i);
            lemma_le_len(id as nat, 8);
            lemma_p256();
        }
        get_le(&self.b, at + 4 + k, 8, Ghost(id))
    }

    /// Goes over cells whose keys are before `key`, eight at a time: only the last key of the eight is compared, the others
    /// are before it. From cell `i0` at `at0` to the cell and the place that are returned, with the place of the one before.
    fn stride(&self, key: &[u8], i0: usize, at0: usize) -> (r: (usize, usize, usize))
        requires
            self.ok(),
            sorted(self.c@),
            lies(self.c@, i0 as int, at0 as int),
            forall|j: int| 0 <= j < i0 ==> lex_lt((#[trigger] self.c@[j]).k, key@),
        ensures
            i0 <= r.0,
            r.0 > i0 ==> lies(self.c@, r.0 - 1, r.1 as int),
            lies(self.c@, r.0 as int, r.2 as int),
            forall|j: int| 0 <= j < r.0 ==> lex_lt((#[trigger] self.c@[j]).k, key@),
    {
        let mut i = i0;
        let mut last = at0;
        let mut at = at0;
        while i < self.n && self.n - i > 8
            invariant
                self.ok(),
                sorted(self.c@),
                i0 <= i,
                i > i0 ==> lies(self.c@, i - 1, last as int),
                lies(self.c@, i as int, at as int),
                forall|j: int| 0 <= j < i ==> lex_lt((#[trigger] self.c@[j]).k, key@),
            decreases self.n - i,
        {
            let mut j: usize = i;
            let mut p = at;
            while j < i + 7
                invariant
                    self.ok(),
                    i <= j <= i + 7,
                    i + 8 < self.n,
                    lies(self.c@, j as int, p as int),
                decreases i + 7 - j,
            {
                let (k, v) = self.lens(p, Ghost(j as int));
                p = p + 4 + k + v;
                j += 1;
            }
            let (k, v) = self.lens(p, Ghost(j as int));
            if !less(self.key(p, k, Ghost(j as int)), key) {
                break;
            }
            proof {
                let m = self.c@[j as int].k;
                assert forall|x: int| 0 <= x < j implies lex_lt((#[trigger] self.c@[x]).k, key@) by {
                    assert(lex_lt(self.c@[x].k, self.c@[j as int].k));
                    lemma_lex_trans(self.c@[x].k, m, key@);
                }
            }
            last = p;
            at = p + 4 + k + v;
            i = j + 1;
        }
        (i, last, at)
    }

    /// `Cells::find` on the bytes: how many cells have a key at or before `key`, where the last of them lies, and where the
    /// next one does.
    pub fn find(&self, key: &[u8]) -> (r: (usize, usize, usize))
        requires
            self.ok(),
            sorted(self.c@),
        ensures
            up_to(self.c@, key@, r.0 as int),
            lies(self.c@, r.0 as int, r.2 as int),
            r.0 > 0 ==> lies(self.c@, r.0 - 1, r.1 as int),
    {
        assert(self.c@.take(0) =~= Seq::empty());
        let (mut i, mut last, mut at) = self.stride(key, 0, 4);
        while i < self.n
            invariant
                self.ok(),
                sorted(self.c@),
                lies(self.c@, i as int, at as int),
                i > 0 ==> lies(self.c@, i - 1, last as int),
                forall|j: int| 0 <= j < i ==> lex_le((#[trigger] self.c@[j]).k, key@),
            decreases self.n - i,
        {
            let (k, v) = self.lens(at, Ghost(i as int));
            if less(key, self.key(at, k, Ghost(i as int))) {
                proof {
                    lemma_after(self.c@, i as int, key@);
                }
                return (i, last, at);
            }
            last = at;
            at = at + 4 + k + v;
            i += 1;
        }
        (i, last, at)
    }

    /// How many cells have a key before `key`, when the first `i` have, and where the next one lies.
    pub fn low(&self, key: &[u8], i0: usize, at0: usize) -> (r: (usize, usize))
        requires
            self.ok(),
            sorted(self.c@),
            lies(self.c@, i0 as int, at0 as int),
            forall|j: int| 0 <= j < i0 ==> lex_lt((#[trigger] self.c@[j]).k, key@),
        ensures
            below(self.c@, key@, r.0 as int),
            lies(self.c@, r.0 as int, r.1 as int),
            i0 <= r.0,
    {
        let (mut i, _, mut at) = self.stride(key, i0, at0);
        while i < self.n
            invariant
                self.ok(),
                sorted(self.c@),
                i0 <= i,
                lies(self.c@, i as int, at as int),
                forall|j: int| 0 <= j < i ==> lex_lt((#[trigger] self.c@[j]).k, key@),
            decreases self.n - i,
        {
            let (k, v) = self.lens(at, Ghost(i as int));
            if !less(self.key(at, k, Ghost(i as int)), key) {
                proof {
                    lemma_after(self.c@, i as int, key@);
                }
                return (i, at);
            }
            at = at + 4 + k + v;
            i += 1;
        }
        (i, at)
    }

    /// Where the entry of `key` lies, if it is there.
    pub fn hit(&self, key: &[u8]) -> (r: Option<(usize, Ghost<int>)>)
        requires
            self.ok(),
            sorted(self.c@),
        ensures
            r matches Some((at, i)) ==> 0 <= i@ < self.c@.len() && lies(self.c@, i@, at as int) && self.c@[i@].k == key@,
            r is None ==> forall|j: int| 0 <= j < self.c@.len() ==> (#[trigger] self.c@[j]).k != key@,
    {
        broadcast use order;

        assert(self.c@.take(0) =~= Seq::empty());
        let (i, at) = self.low(key, 0, 4);
        if i < self.n {
            let (k, _) = self.lens(at, Ghost(i as int));
            if !less(key, self.key(at, k, Ghost(i as int))) {
                proof {
                    lemma_lex_total(key@, self.c@[i as int].k);
                }
                return Some((at, Ghost(i as int)));
            }
            proof {
                lemma_after(self.c@, i as int, key@);
            }
        }
        None
    }

    /// `update::locate` on the bytes: the key's place, whether its entry is there, where that place is, and where the next cell lies.
    pub fn place(&self, key: &[u8]) -> (r: (usize, bool, usize, usize))
        requires
            self.ok(),
            sorted(self.c@),
        ensures
            place(self.c@, r.0 as int, r.0 + (if r.1 { 1int } else { 0 }), key@),
            lies(self.c@, r.0 as int, r.2 as int),
            lies(self.c@, r.0 + (if r.1 { 1int } else { 0 }), r.3 as int),
    {
        broadcast use order;

        assert(self.c@.take(0) =~= Seq::empty());
        let (i, at) = self.low(key, 0, 4);
        if i < self.n {
            let (k, v) = self.lens(at, Ghost(i as int));
            if !less(key, self.key(at, k, Ghost(i as int))) {
                proof {
                    lemma_lex_total(key@, self.c@[i as int].k);
                }
                return (i, true, at, at + 4 + k + v);
            }
            proof {
                lemma_after(self.c@, i as int, key@);
            }
        }
        (i, false, at, at)
    }

    /// Where the cells end, when cell `i0` lies at `at0`.
    pub fn end(&self, i0: usize, at0: usize) -> (r: usize)
        requires
            self.ok(),
            lies(self.c@, i0 as int, at0 as int),
        ensures
            r == 4 + size(self.c@),
            at0 <= r,
    {
        let mut i = i0;
        let mut at = at0;
        while i < self.n
            invariant
                self.ok(),
                lies(self.c@, i as int, at as int),
                at0 <= at,
            decreases self.n - i,
        {
            let (k, v) = self.lens(at, Ghost(i as int));
            at = at + 4 + k + v;
            i += 1;
        }
        assert(self.c@.take(i as int) =~= self.c@);
        at
    }

    /// The page in which cells `i` to `j`, which lie from `at` to `at2`, have made way for the entry of `key`. `end`: where the cells end.
    pub fn spliced(&self, key: &[u8], val: &Option<Vec<u8>>, hit: bool, at: usize, at2: usize, end: usize, Ghost(i): Ghost<int>, Ghost(j): Ghost<int>) -> (r:
        Vec<u8>)
        requires
            self.ok(),
            0 <= i <= j,
            j == i + (if hit { 1int } else { 0 }),
            lies(self.c@, i, at as int),
            lies(self.c@, j, at2 as int),
            end == 4 + size(self.c@),
            size(splice(self.c@, i, j, entry(key@, opt(*val)))) <= CAP,
            key@.len() < 65536,
            val matches Some(v) ==> v@.len() < 65536,
        ensures
            r@ == enc(self.leaf, splice(self.c@, i, j, entry(key@, opt(*val)))),
            r@.len() == PAGE,
    {
        hide(enc);
        hide(entry);
        hide(body);
        hide(size);
        hide(head);
        hide(splice);
        let ghost g = entry(key@, opt(*val));
        let ghost s = splice(self.c@, i, j, g);
        proof {
            lemma_spliced(self.leaf, self.c@, i, j, g);
            lemma_entry_len(key@, opt(*val));
            lemma_size_len(self.c@);
            lemma_size_len(s);
        }
        let n = if hit { self.n - 1 } else { self.n };
        let n = if val.is_some() { n + 1 } else { n };
        let mut r = joined(&self.b, self.leaf, n, at, at2, end, key, val);
        proof {
            lemma_assoc(head(self.leaf, s.len()), body(self.c@.take(i)), body(g), body(self.c@.skip(j)));
        }
        fill(&mut r, Ghost(self.leaf), Ghost(s));
        r
    }
}

} // verus!
