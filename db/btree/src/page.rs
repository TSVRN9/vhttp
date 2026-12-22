//! A node read where it lies, in the bytes of its page: a search looks at keys and copies nothing. What it answers is said of the
//! node's cells in the words of the decoded search (`Cells::find`), and those words leave one answer (`lemma_one_place`).
use crate::node::*;
use crate::order::*;
#[cfg(verus_only)]
use crate::store::PAGE;
use dbspec::bytes::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub struct Node {
    pub b: Vec<u8>,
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

impl Node {
    pub open spec fn ok(&self) -> bool {
        &&& self.b@ == enc(self.leaf, self.c@)
        &&& size(self.c@) <= CAP
        &&& self.n == self.c@.len()
    }

    pub fn new(b: Vec<u8>, Ghost(leaf): Ghost<bool>, Ghost(c): Ghost<Seq<CellV>>) -> (r: Node)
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
        let mut i: usize = 0;
        let mut at: usize = 4;
        let mut last: usize = 4;
        assert(self.c@.take(0) =~= Seq::empty());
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
        let mut i = i0;
        let mut at = at0;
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
}

} // verus!
