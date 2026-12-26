//! Tree nodes and their page format. A node is a sorted list of cells. In a leaf a cell is an entry; in an inner node it is
//! (least key of the child's range, child page id), so both kinds are searched, split and joined by the same code (btrfs).
//!
//! Page: kind (1 leaf, 2 inner), 0, cell count (u16), then per cell key length (u16), value length (u16), key, value; then
//! zeros. Integers are little-endian.
use crate::order::*;
use crate::store::PAGE;
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

pub const HDR: usize = 4;

/// Bytes for cells in a page.
pub const CAP: usize = 4088;

pub const MAX_KEY: usize = 511;

/// The largest cell, its 4 length bytes included.
pub const MAX_CELL: usize = 1022;

/// Key and value bytes of an entry together.
pub const MAX_ENTRY: usize = 1018;

/// Every node but the root holds at least this many bytes of cells.
pub const MIN_FILL: usize = 1022;

/// All the proofs use of the numbers.
pub proof fn lemma_consts()
    ensures
        HDR + CAP == PAGE,
        CAP < 65536,
        MAX_ENTRY + 4 == MAX_CELL,
        4 * MAX_CELL <= CAP,
        4 * MIN_FILL <= CAP,
        MAX_KEY + 12 < MIN_FILL,
        MAX_KEY + 12 <= MAX_CELL,
{
}

pub ghost struct CellV {
    pub k: Bytes,
    pub v: Bytes,
}

pub open spec fn csz(c: CellV) -> nat {
    4 + c.k.len() + c.v.len()
}

pub open spec fn size(c: Seq<CellV>) -> nat
    decreases c.len(),
{
    if c.len() == 0 {
        0
    } else {
        size(c.drop_last()) + csz(c.last())
    }
}

pub open spec fn sorted(c: Seq<CellV>) -> bool {
    forall|i: int, j: int| #![trigger c[i], c[j]] 0 <= i < j < c.len() ==> lex_lt(c[i].k, c[j].k)
}

pub proof fn lemma_size_add(a: Seq<CellV>, b: Seq<CellV>)
    ensures
        size(a + b) == size(a) + size(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_size_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

pub proof fn lemma_size_one(c: CellV)
    ensures
        size(seq![c]) == csz(c),
{
    assert(seq![c].drop_last() =~= Seq::empty());
    assert(size(Seq::<CellV>::empty()) == 0);
}

/// The size when cells `i..j` give way to `g`.
pub proof fn lemma_size_splice(a: Seq<CellV>, i: int, j: int, g: Seq<CellV>)
    requires
        0 <= i <= j <= a.len(),
    ensures
        size(a.take(i) + g + a.skip(j)) + size(a.subrange(i, j)) == size(a) + size(g),
{
    lemma_size_add(a.take(i) + g, a.skip(j));
    lemma_size_add(a.take(i), g);
    assert(a =~= a.take(i) + a.subrange(i, j) + a.skip(j));
    lemma_size_add(a.take(i) + a.subrange(i, j), a.skip(j));
    lemma_size_add(a.take(i), a.subrange(i, j));
}

pub proof fn lemma_size_take(c: Seq<CellV>, i: int)
    requires
        0 <= i < c.len(),
    ensures
        size(c.take(i + 1)) == size(c.take(i)) + csz(c[i]),
        size(c.take(i + 1)) <= size(c),
{
    assert(c.take(i + 1).drop_last() =~= c.take(i));
    lemma_size_add(c.take(i + 1), c.skip(i + 1));
    assert(c =~= c.take(i + 1) + c.skip(i + 1));
}

pub proof fn lemma_size_len(c: Seq<CellV>)
    ensures
        4 * c.len() <= size(c),
    decreases c.len(),
{
    if c.len() > 0 {
        lemma_size_len(c.drop_last());
    }
}

// Integers.

pub open spec fn p256(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        256 * p256((n - 1) as nat)
    }
}

pub open spec fn le_bytes(x: nat, n: nat) -> Bytes
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        seq![(x % 256) as u8] + le_bytes(x / 256, (n - 1) as nat)
    }
}

pub proof fn lemma_le_len(x: nat, n: nat)
    ensures
        le_bytes(x, n).len() == n,
    decreases n,
{
    if n > 0 {
        lemma_le_len(x / 256, (n - 1) as nat);
    }
}

pub proof fn lemma_p256()
    ensures
        p256(2) == 65536,
        p256(8) == 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(p256, 9);
}

pub fn put_le(out: &mut Vec<u8>, x: u64, n: usize)
    ensures
        final(out)@ == old(out)@ + le_bytes(x as nat, n as nat),
    decreases n,
{
    if n > 0 {
        out.push((x % 256) as u8);
        put_le(out, x / 256, n - 1);
    }
    assert(out@ =~= old(out)@ + le_bytes(x as nat, n as nat));
}

pub fn get_le(b: &Vec<u8>, at: usize, n: usize, Ghost(x): Ghost<u64>) -> (r: u64)
    requires
        at + n <= b@.len(),
        b@.subrange(at as int, at + n) == le_bytes(x as nat, n as nat),
        x < p256(n as nat),
    ensures
        r == x,
    decreases n,
{
    if n == 0 {
        return 0;
    }
    assert(at < b.len());
    proof {
        let s = b@.subrange(at as int, at + n);
        assert(s[0] == (x % 256) as u8);
        assert(b@.subrange(at + 1, at + n) =~= s.skip(1));
        assert(s.skip(1) =~= le_bytes(x as nat / 256, (n - 1) as nat));
        assert(((x / 256) as u64) as nat == x as nat / 256);
    }
    let hi = get_le(b, at + 1, n - 1, Ghost((x / 256) as u64));
    b[at] as u64 + 256 * hi
}

/// A child pointer as a cell's value.
pub open spec fn ptr(id: u64) -> Bytes {
    le_bytes(id as nat, 8)
}

pub fn ptr_of(id: u64) -> (r: Vec<u8>)
    ensures
        r@ == ptr(id),
        r@.len() == 8,
{
    let mut r = Vec::with_capacity(8);
    put_le(&mut r, id, 8);
    proof {
        lemma_le_len(id as nat, 8);
        assert(r@ =~= ptr(id));
    }
    r
}

pub fn ptr_get(b: &Vec<u8>, Ghost(id): Ghost<u64>) -> (r: u64)
    requires
        b@ == ptr(id),
    ensures
        r == id,
{
    proof {
        lemma_le_len(id as nat, 8);
        lemma_p256();
        assert(b@.subrange(0, 8) =~= b@);
    }
    get_le(b, 0, 8, Ghost(id))
}

pub proof fn lemma_le_inj(x: nat, y: nat, n: nat)
    requires
        x < p256(n),
        y < p256(n),
        le_bytes(x, n) == le_bytes(y, n),
    ensures
        x == y,
    decreases n,
{
    if n > 0 {
        let (a, b) = (le_bytes(x, n), le_bytes(y, n));
        assert(a[0] == (x % 256) as u8 && b[0] == (y % 256) as u8);
        assert(a.skip(1) =~= le_bytes(x / 256, (n - 1) as nat));
        assert(b.skip(1) =~= le_bytes(y / 256, (n - 1) as nat));
        lemma_le_inj(x / 256, y / 256, (n - 1) as nat);
    }
}

// Pages.

pub open spec fn enc_cell(c: CellV) -> Bytes {
    le_bytes(c.k.len(), 2) + le_bytes(c.v.len(), 2) + c.k + c.v
}

pub open spec fn body(c: Seq<CellV>) -> Bytes
    decreases c.len(),
{
    if c.len() == 0 {
        Seq::empty()
    } else {
        body(c.drop_last()) + enc_cell(c.last())
    }
}

pub open spec fn kind(leaf: bool) -> u8 {
    if leaf {
        1
    } else {
        2
    }
}

pub open spec fn head(leaf: bool, n: nat) -> Bytes {
    seq![kind(leaf), 0u8] + le_bytes(n, 2)
}

/// The page that holds a node of at most `CAP` bytes of cells.
pub open spec fn enc(leaf: bool, c: Seq<CellV>) -> Bytes {
    head(leaf, c.len()) + body(c) + Seq::new((CAP - size(c)) as nat, |i: int| 0u8)
}

pub proof fn lemma_cell_len(c: CellV)
    ensures
        enc_cell(c).len() == csz(c),
{
    lemma_le_len(c.k.len(), 2);
    lemma_le_len(c.v.len(), 2);
}

pub proof fn lemma_body_len(c: Seq<CellV>)
    ensures
        body(c).len() == size(c),
    decreases c.len(),
{
    if c.len() > 0 {
        lemma_body_len(c.drop_last());
        lemma_cell_len(c.last());
    }
}

pub proof fn lemma_body_add(a: Seq<CellV>, b: Seq<CellV>)
    ensures
        body(a + b) == body(a) + body(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(body(a) + body(b) =~= body(a));
    } else {
        lemma_body_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(body(a + b) =~= body(a) + body(b));
    }
}

/// Where cell `i` lies in the body.
pub proof fn lemma_body_at(c: Seq<CellV>, i: int)
    requires
        0 <= i < c.len(),
    ensures
        size(c.take(i)) + csz(c[i]) == size(c.take(i + 1)),
        size(c.take(i + 1)) <= size(c),
        body(c).len() == size(c),
        body(c).subrange(size(c.take(i)) as int, size(c.take(i + 1)) as int) == enc_cell(c[i]),
    decreases c.len(),
{
    let d = c.drop_last();
    lemma_size_take(c, i);
    lemma_body_len(c);
    lemma_body_len(d);
    lemma_cell_len(c.last());
    if i == c.len() - 1 {
        assert(c.take(i) =~= d);
        assert(c.take(i + 1) =~= c);
        assert(body(c).subrange(size(d) as int, size(c) as int) =~= enc_cell(c[i]));
    } else {
        lemma_body_at(d, i);
        assert(d.take(i) =~= c.take(i));
        assert(d.take(i + 1) =~= c.take(i + 1));
        assert(body(c).subrange(size(c.take(i)) as int, size(c.take(i + 1)) as int) =~= body(d).subrange(
            size(c.take(i)) as int,
            size(c.take(i + 1)) as int,
        ));
    }
}

/// A page's parts.
pub proof fn lemma_enc(leaf: bool, c: Seq<CellV>)
    requires
        size(c) <= CAP,
    ensures
        enc(leaf, c).len() == PAGE,
        enc(leaf, c)[0] == kind(leaf),
        enc(leaf, c).subrange(2, 4) == le_bytes(c.len(), 2),
        enc(leaf, c).subrange(4, 4 + size(c) as int) == body(c),
{
    lemma_body_len(c);
    lemma_le_len(c.len(), 2);
    assert(enc(leaf, c).subrange(2, 4) =~= le_bytes(c.len(), 2));
    assert(enc(leaf, c).subrange(4, 4 + size(c) as int) =~= body(c));
}

proof fn lemma_cell_parts(c: CellV)
    ensures
        ({
            let (z, n, w) = (enc_cell(c), c.k.len() as int, csz(c) as int);
            &&& z.len() == w
            &&& z.subrange(0, 2) == le_bytes(c.k.len(), 2)
            &&& z.subrange(2, 4) == le_bytes(c.v.len(), 2)
            &&& z.subrange(4, 4 + n) == c.k
            &&& z.subrange(4 + n, w) == c.v
        }),
{
    let (z, n, w) = (enc_cell(c), c.k.len() as int, csz(c) as int);
    lemma_le_len(c.k.len(), 2);
    lemma_le_len(c.v.len(), 2);
    assert(z.subrange(0, 2) =~= le_bytes(c.k.len(), 2));
    assert(z.subrange(2, 4) =~= le_bytes(c.v.len(), 2));
    assert(z.subrange(4, 4 + n) =~= c.k);
    assert(z.subrange(4 + n, w) =~= c.v);
}

pub proof fn lemma_enc_cell_at(leaf: bool, c: Seq<CellV>, i: int)
    requires
        size(c) <= CAP,
        0 <= i < c.len(),
    ensures
        ({
            let at = 4 + size(c.take(i)) as int;
            let (k, v) = (c[i].k, c[i].v);
            let (n, m) = (k.len() as int, v.len() as int);
            &&& at + 4 + n + m == 4 + size(c.take(i + 1))
            &&& at + 4 + n + m <= PAGE
            &&& enc(leaf, c).subrange(at, at + 2) == le_bytes(k.len(), 2)
            &&& enc(leaf, c).subrange(at + 2, at + 4) == le_bytes(v.len(), 2)
            &&& enc(leaf, c).subrange(at + 4, at + 4 + n) == k
            &&& enc(leaf, c).subrange(at + 4 + n, at + 4 + n + m) == v
        }),
{
    lemma_enc(leaf, c);
    lemma_body_at(c, i);
    let e = enc(leaf, c);
    let at = 4 + size(c.take(i)) as int;
    let (k, v) = (c[i].k, c[i].v);
    let (n, m) = (k.len() as int, v.len() as int);
    let w = csz(c[i]) as int;
    lemma_le_len(k.len(), 2);
    lemma_le_len(v.len(), 2);
    lemma_cell_parts(c[i]);
    let z = enc_cell(c[i]);
    let y = e.subrange(at, at + w);
    lemma_within(e, 4, 4 + size(c) as int, at - 4, at - 4 + w);
    assert(y == z);
    lemma_within(e, at, at + w, 0, 2);
    lemma_within(e, at, at + w, 2, 4);
    lemma_within(e, at, at + w, 4, 4 + n);
    lemma_within(e, at, at + w, 4 + n, w);
}

/// A part of a part is a part.
proof fn lemma_within(e: Bytes, lo: int, hi: int, a: int, b: int)
    requires
        0 <= lo <= hi <= e.len(),
        0 <= a <= b <= hi - lo,
    ensures
        e.subrange(lo, hi).subrange(a, b) == e.subrange(lo + a, lo + b),
{
    assert(e.subrange(lo, hi).subrange(a, b) =~= e.subrange(lo + a, lo + b));
}

/// A page's bytes determine its node.
pub proof fn lemma_enc_inj(l1: bool, c1: Seq<CellV>, l2: bool, c2: Seq<CellV>)
    requires
        size(c1) <= CAP,
        size(c2) <= CAP,
        enc(l1, c1) == enc(l2, c2),
    ensures
        l1 == l2,
        c1 == c2,
{
    lemma_enc(l1, c1);
    lemma_enc(l2, c2);
    lemma_size_len(c1);
    lemma_size_len(c2);
    lemma_p256();
    lemma_le_inj(c1.len(), c2.len(), 2);
    lemma_enc_inj_take(l1, c1, l2, c2, c1.len());
    assert(c1.take(c1.len() as int) =~= c1);
    assert(c2.take(c2.len() as int) =~= c2);
}

proof fn lemma_enc_inj_take(l1: bool, c1: Seq<CellV>, l2: bool, c2: Seq<CellV>, n: nat)
    requires
        size(c1) <= CAP,
        size(c2) <= CAP,
        enc(l1, c1) == enc(l2, c2),
        n <= c1.len() == c2.len(),
    ensures
        c1.take(n as int) == c2.take(n as int),
    decreases n,
{
    if n == 0 {
        assert(c1.take(0) =~= c2.take(0));
    } else {
        let i = n - 1;
        lemma_enc_inj_take(l1, c1, l2, c2, i as nat);
        lemma_enc_cell_at(l1, c1, i);
        lemma_enc_cell_at(l2, c2, i);
        lemma_p256();
        let (a, b) = (c1[i], c2[i]);
        lemma_le_inj(a.k.len(), b.k.len(), 2);
        lemma_le_inj(a.v.len(), b.v.len(), 2);
        assert(a == b);
        assert(c1.take(n as int) =~= c1.take(i).push(a));
        assert(c2.take(n as int) =~= c2.take(i).push(b));
    }
}

// Code.

pub struct Cell {
    pub k: Vec<u8>,
    pub v: Vec<u8>,
}

impl View for Cell {
    type V = CellV;

    open spec fn view(&self) -> CellV {
        CellV { k: self.k@, v: self.v@ }
    }
}

pub struct Cells {
    pub v: Vec<Cell>,
}

impl View for Cells {
    type V = Seq<CellV>;

    open spec fn view(&self) -> Seq<CellV> {
        self.v@.map_values(|c: Cell| c@)
    }
}

impl Cells {
    pub fn new() -> (r: Cells)
        ensures
            r@ == Seq::<CellV>::empty(),
    {
        let r = Cells { v: Vec::new() };
        assert(r@ =~= Seq::empty());
        r
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self@.len(),
    {
        self.v.len()
    }

    pub fn push(&mut self, c: Cell)
        ensures
            final(self)@ == old(self)@.push(c@),
    {
        self.v.push(c);
        assert(self@ =~= old(self)@.push(c@));
    }

    pub fn insert(&mut self, i: usize, c: Cell)
        requires
            i <= old(self)@.len(),
        ensures
            final(self)@ == old(self)@.insert(i as int, c@),
    {
        self.v.insert(i, c);
        assert(self@ =~= old(self)@.insert(i as int, c@));
    }

    pub fn remove(&mut self, i: usize) -> (c: Cell)
        requires
            i < old(self)@.len(),
        ensures
            final(self)@ == old(self)@.remove(i as int),
            c@ == old(self)@[i as int],
    {
        let c = self.v.remove(i);
        assert(self@ =~= old(self)@.remove(i as int));
        c
    }

    pub fn append(&mut self, mut o: Cells)
        ensures
            final(self)@ == old(self)@ + o@,
    {
        let ghost b = o@;
        self.v.append(&mut o.v);
        assert(self@ =~= old(self)@ + b);
    }

    /// Cuts the cells from `i` on off.
    pub fn split_off(&mut self, i: usize) -> (r: Cells)
        requires
            i <= old(self)@.len(),
        ensures
            final(self)@ == old(self)@.take(i as int),
            r@ == old(self)@.skip(i as int),
    {
        let r = Cells { v: self.v.split_off(i) };
        assert(self@ =~= old(self)@.take(i as int));
        assert(r@ =~= old(self)@.skip(i as int));
        r
    }

    /// How many cells have a key at or before `key`.
    pub fn find(&self, key: &[u8]) -> (n: usize)
        requires
            sorted(self@),
        ensures
            n <= self@.len(),
            forall|j: int| 0 <= j < n ==> lex_le((#[trigger] self@[j]).k, key@),
            forall|j: int| n <= j < self@.len() ==> lex_lt(key@, (#[trigger] self@[j]).k),
    {
        broadcast use order;

        let mut lo: usize = 0;
        let mut hi: usize = self.v.len();
        while lo < hi
            invariant
                lo <= hi <= self@.len(),
                self@.len() == self.v@.len(),
                sorted(self@),
                forall|j: int| 0 <= j < lo ==> lex_le((#[trigger] self@[j]).k, key@),
                forall|j: int| hi <= j < self@.len() ==> lex_lt(key@, (#[trigger] self@[j]).k),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let ghost c = self@[mid as int];
            assert(c == self.v@[mid as int]@);
            if less(key, self.v[mid].k.as_slice()) {
                assert forall|j: int| mid <= j < self@.len() implies lex_lt(key@, (#[trigger] self@[j]).k) by {
                    assert(lex_lt(key@, c.k));
                    if j != mid {
                        assert(lex_lt(self@[mid as int].k, self@[j].k));
                        lemma_lex_trans(key@, c.k, self@[j].k);
                    }
                }
                hi = mid;
            } else {
                assert forall|j: int| 0 <= j <= mid implies lex_le((#[trigger] self@[j]).k, key@) by {
                    assert(lex_le(c.k, key@));
                    if j != mid {
                        assert(lex_lt(self@[j].k, self@[mid as int].k));
                        if c.k != key@ {
                            lemma_lex_trans(self@[j].k, c.k, key@);
                        }
                    }
                }
                lo = mid + 1;
            }
        }
        lo
    }

    pub fn total(&self) -> (n: usize)
        requires
            size(self@) <= 0xffff_ffff,
        ensures
            n == size(self@),
    {
        let mut i: usize = 0;
        let mut n: usize = 0;
        assert(self@.take(0) =~= Seq::empty());
        while i < self.v.len()
            invariant
                i <= self.v@.len(),
                self@.len() == self.v@.len(),
                n == size(self@.take(i as int)),
                n <= size(self@) <= 0xffff_ffff,
            decreases self.v@.len() - i,
        {
            proof {
                lemma_size_take(self@, i as int);
                assert(self@[i as int] == self.v@[i as int]@);
            }
            n = n + 4 + self.v[i].k.len() + self.v[i].v.len();
            i += 1;
        }
        assert(self@.take(i as int) =~= self@);
        n
    }

    /// Where to cut an overfull node so that both parts are legal: in the middle, or if its last entry is the new one, as far to the
    /// right as it goes. Entries that come in key order never fill the left part again.
    pub fn split_for(&self, total: usize, last: bool) -> (m: usize)
        requires
            total == size(self@),
            CAP < total <= CAP + MAX_CELL,
            forall|i: int| 0 <= i < self@.len() ==> csz(#[trigger] self@[i]) <= MAX_CELL,
        ensures
            0 < m < self@.len(),
            MIN_FILL <= size(self@.take(m as int)) <= CAP,
            MIN_FILL <= size(self@.skip(m as int)) <= CAP,
    {
        let mut i = self.split_at(total);
        if !last {
            return i;
        }
        let mut n: usize = 0;
        let mut j: usize = 0;
        assert(self@.take(0) =~= Seq::empty());
        while j < self.v.len()
            invariant
                j <= self.v@.len(),
                self@.len() == self.v@.len(),
                total == size(self@) <= CAP + MAX_CELL,
                n == size(self@.take(j as int)),
                n <= total,
                0 < i < self@.len(),
                MIN_FILL <= size(self@.take(i as int)) <= CAP,
                MIN_FILL <= size(self@.skip(i as int)) <= CAP,
            decreases self.v@.len() - j,
        {
            proof {
                lemma_size_take(self@, j as int);
                assert(self@[j as int] == self.v@[j as int]@);
                lemma_size_add(self@.take(j + 1), self@.skip(j + 1));
                assert(self@ =~= self@.take(j + 1) + self@.skip(j + 1));
            }
            n = n + 4 + self.v[j].k.len() + self.v[j].v.len();
            j += 1;
            if n > CAP || total - n < MIN_FILL {
                return i;
            }
            assert(size(self@.take(j as int)) == n && size(self@.skip(j as int)) == total - n);
            if j > i && n >= MIN_FILL {
                assert(j < self.v.len()) by {
                    if j == self.v.len() {
                        assert(self@.take(j as int) =~= self@);
                    }
                }
                i = j;
            }
        }
        i
    }

    /// The cut in the middle.
    fn split_at(&self, total: usize) -> (m: usize)
        requires
            total == size(self@),
            CAP < total <= CAP + MAX_CELL,
            forall|i: int| 0 <= i < self@.len() ==> csz(#[trigger] self@[i]) <= MAX_CELL,
        ensures
            0 < m < self@.len(),
            MIN_FILL <= size(self@.take(m as int)) <= CAP,
            MIN_FILL <= size(self@.skip(m as int)) <= CAP,
    {
        let mut i: usize = 0;
        let mut n: usize = 0;
        proof {
            assert(self@.take(0) =~= Seq::empty());
            assert(self@.take(self@.len() as int) =~= self@);
        }
        while 2 * n < total
            invariant
                i <= self.v@.len(),
                self@.len() == self.v@.len(),
                total == size(self@),
                self@.take(self@.len() as int) == self@,
                CAP < total <= CAP + MAX_CELL,
                n == size(self@.take(i as int)),
                n <= total,
                2 * n < total + 2 * MAX_CELL,
                i == 0 ==> n == 0,
                forall|i: int| 0 <= i < self@.len() ==> csz(#[trigger] self@[i]) <= MAX_CELL,
            decreases self.v@.len() - i,
        {
            assert(i < self.v.len());
            proof {
                lemma_size_take(self@, i as int);
                assert(self@[i as int] == self.v@[i as int]@);
            }
            n = n + 4 + self.v[i].k.len() + self.v[i].v.len();
            i += 1;
        }
        proof {
            lemma_size_add(self@.take(i as int), self@.skip(i as int));
            assert(self@ =~= self@.take(i as int) + self@.skip(i as int));
        }
        i
    }
}

pub fn slice(b: &Vec<u8>, at: usize, n: usize) -> (r: Vec<u8>)
    requires
        at + n <= b@.len(),
    ensures
        r@ == b@.subrange(at as int, at + n),
{
    assert(at + n <= b.len());
    copy(vstd::slice::slice_subrange(b.as_slice(), at, at + n))
}

/// `slice(b, at, n)` put at the end of `out`.
pub fn add_slice(out: &mut Vec<u8>, b: &Vec<u8>, at: usize, n: usize)
    requires
        at + n <= b@.len(),
    ensures
        final(out)@ == old(out)@ + b@.subrange(at as int, at + n),
{
    assert(at + n <= b.len());
    out.extend_from_slice(vstd::slice::slice_subrange(b.as_slice(), at, at + n));
    assert(out@ =~= old(out)@ + b@.subrange(at as int, at + n));
}

/// Zeros at the end, up to `n` bytes in all.
pub(crate) fn pad(x: &mut Vec<u8>, n: usize)
    requires
        old(x)@.len() <= n,
    ensures
        final(x)@ == old(x)@ + Seq::new((n - old(x)@.len()) as nat, |i: int| 0u8),
{
    let ghost h = x@;
    x.resize(n, 0u8);
    proof {
        assert(x@.len() == n);
        assert forall|i: int| 0 <= i < n implies x@[i] == (h + Seq::new((n - h.len()) as nat, |i: int| 0u8))[i] by {
            if i < h.len() {
                assert(x@.take(h.len() as int)[i] == h[i]);
            } else {
                assert(cloned::<u8>(0u8, x@[i]));
            }
        }
        assert(x@ =~= h + Seq::new((n - h.len()) as nat, |i: int| 0u8));
    }
}

pub fn encode(leaf: bool, c: &Cells) -> (r: Vec<u8>)
    requires
        size(c@) <= CAP,
    ensures
        r@ == enc(leaf, c@),
        r@.len() == PAGE,
{
    let mut r: Vec<u8> = Vec::with_capacity(PAGE);
    r.push(if leaf { 1u8 } else { 2u8 });
    r.push(0u8);
    put_le(&mut r, c.v.len() as u64, 2);
    proof {
        lemma_le_len(c@.len(), 2);
        assert(r@ =~= head(leaf, c@.len()));
    }
    let mut i: usize = 0;
    assert(c@.take(0) =~= Seq::empty());
    assert(r@ =~= head(leaf, c@.len()) + body(c@.take(0)));
    while i < c.v.len()
        invariant
            i <= c.v@.len(),
            c@.len() == c.v@.len(),
            r@ == head(leaf, c@.len()) + body(c@.take(i as int)),
        decreases c.v@.len() - i,
    {
        let ghost r0 = r@;
        let ghost x = c@[i as int];
        assert(x == c.v@[i as int]@);
        put_le(&mut r, c.v[i].k.len() as u64, 2);
        put_le(&mut r, c.v[i].v.len() as u64, 2);
        r.extend_from_slice(c.v[i].k.as_slice());
        r.extend_from_slice(c.v[i].v.as_slice());
        i += 1;
        proof {
            assert(r@ =~= r0 + enc_cell(x));
            assert(c@.take(i as int).drop_last() =~= c@.take(i - 1));
            assert(c@.take(i as int).last() == x);
            assert(r@ =~= head(leaf, c@.len()) + body(c@.take(i as int)));
        }
    }
    let ghost h = r@;
    proof {
        assert(c@.take(i as int) =~= c@);
        lemma_body_len(c@);
        lemma_le_len(c@.len(), 2);
    }
    pad(&mut r, PAGE);
    assert(r@ =~= enc(leaf, c@));
    r
}

pub fn decode(b: &Vec<u8>, Ghost(leaf): Ghost<bool>, Ghost(c): Ghost<Seq<CellV>>) -> (r: (bool, Cells))
    requires
        b@ == enc(leaf, c),
        size(c) <= CAP,
    ensures
        r.0 == leaf,
        r.1@ == c,
{
    proof {
        lemma_enc(leaf, c);
        lemma_size_len(c);
        lemma_p256();
    }
    let l = b[0] == 1;
    let n = get_le(b, 2, 2, Ghost(c.len() as u64)) as usize;
    let mut r = Cells::new();
    let mut at: usize = 4;
    let mut i: usize = 0;
    assert(c.take(0) =~= Seq::empty());
    while i < n
        invariant
            i <= n == c.len(),
            b@ == enc(leaf, c),
            b@.len() == PAGE,
            size(c) <= CAP,
            at == 4 + size(c.take(i as int)),
            r@ == c.take(i as int),
        decreases n - i,
    {
        let ghost x = c[i as int];
        proof {
            lemma_enc_cell_at(leaf, c, i as int);
            lemma_p256();
        }
        let kl = get_le(b, at, 2, Ghost(x.k.len() as u64)) as usize;
        let vl = get_le(b, at + 2, 2, Ghost(x.v.len() as u64)) as usize;
        let k = slice(b, at + 4, kl);
        let v = slice(b, at + 4 + kl, vl);
        let cell = Cell { k, v };
        assert(cell@ == x);
        r.push(cell);
        at = at + 4 + kl + vl;
        i += 1;
        assert(r@ =~= c.take(i as int));
    }
    assert(c.take(i as int) =~= c);
    (l, r)
}

/// The number in any two bytes.
pub fn get16(b: &Vec<u8>, at: usize) -> (r: usize)
    requires
        at + 2 <= b@.len(),
    ensures
        r < 65536,
        le_bytes(r as nat, 2) == b@.subrange(at as int, at + 2),
{
    let n = b.len();
    assert(at + 2 <= n);
    let r = b[at] as usize + 256 * b[at + 1] as usize;
    proof {
        reveal_with_fuel(le_bytes, 3);
        assert(le_bytes(r as nat, 2) =~= b@.subrange(at as int, at + 2));
    }
    r
}

/// The child page in any cell value of an inner node.
pub fn get_ptr(b: &Vec<u8>) -> (r: u64)
    requires
        b@.len() == 8,
    ensures
        ptr(r) == b@,
{
    get_num(b, 0, 8).0
}

/// The number in `n` bytes, and `256^n`'s bound on it.
pub fn get_num(b: &Vec<u8>, at: usize, n: usize) -> (r: (u64, Ghost<nat>))
    requires
        at + n <= b@.len(),
        n <= 8,
    ensures
        le_bytes(r.0 as nat, n as nat) == b@.subrange(at as int, at + n),
        r.0 < p256(n as nat),
    decreases n,
{
    proof {
        reveal_with_fuel(p256, 9);
    }
    if n == 0 {
        assert(b@.subrange(at as int, at + n) =~= le_bytes(0, 0));
        return (0, Ghost(1));
    }
    let len = b.len();
    assert(at < len);
    let (hi, _) = get_num(b, at + 1, n - 1);
    let r = b[at] as u64 + 256 * hi;
    proof {
        assert(r as nat / 256 == hi && r as nat % 256 == b@[at as int]);
        assert(le_bytes(r as nat, n as nat) =~= b@.subrange(at as int, at + n));
    }
    (r, Ghost(p256(n as nat)))
}

/// The node in any bytes, if they are a node's page.
pub fn parse(b: &Vec<u8>) -> (r: Option<(bool, Cells)>)
    ensures
        r matches Some((leaf, c)) ==> size(c@) <= CAP && b@ == enc(leaf, c@),
        r is None ==> forall|leaf: bool, c: Seq<CellV>| size(c) <= CAP ==> b@ != #[trigger] enc(leaf, c),
{
    let ghost (gl, gc) = choose|leaf: bool, c: Seq<CellV>| size(c) <= CAP && b@ == #[trigger] enc(leaf, c);
    let ghost ok = size(gc) <= CAP && b@ == enc(gl, gc);
    proof {
        if ok {
            lemma_enc(gl, gc);
            lemma_size_len(gc);
            lemma_p256();
        }
    }
    if b.len() != PAGE {
        return None;
    }
    let leaf = b[0] == 1;
    let n = get16(b, 2);
    let mut c = Cells::new();
    let mut at: usize = 4;
    let mut i: usize = 0;
    proof {
        if ok {
            lemma_le_inj(n as nat, gc.len(), 2);
        }
        assert(gc.take(0) =~= Seq::empty());
        assert(c@.len() == 0);
    }
    while i < n
        invariant
            i <= n,
            b@.len() == PAGE,
            4 <= at <= PAGE,
            size(c@) == at - 4,
            ok == (size(gc) <= CAP && b@ == enc(gl, gc)),
            ok ==> n == gc.len() && at == 4 + size(gc.take(i as int)) && c@ == gc.take(i as int),
            !ok ==> forall|leaf: bool, c: Seq<CellV>| size(c) <= CAP ==> b@ != #[trigger] enc(leaf, c),
        decreases n - i,
    {
        let ghost x = gc[i as int];
        proof {
            if ok {
                lemma_enc_cell_at(gl, gc, i as int);
                lemma_size_take(gc, i as int);
                lemma_p256();
            }
        }
        if PAGE - at < 4 {
            return None;
        }
        let kl = get16(b, at);
        let vl = get16(b, at + 2);
        proof {
            if ok {
                lemma_le_inj(kl as nat, x.k.len(), 2);
                lemma_le_inj(vl as nat, x.v.len(), 2);
            }
        }
        if PAGE - at - 4 < kl + vl {
            return None;
        }
        let k = slice(b, at + 4, kl);
        let v = slice(b, at + 4 + kl, vl);
        let ghost c0 = c@;
        c.push(Cell { k, v });
        at = at + 4 + kl + vl;
        i += 1;
        proof {
            assert(c@.drop_last() =~= c0);
            if ok {
                assert(c@ =~= gc.take(i as int));
            }
        }
    }
    let e = encode(leaf, &c);
    proof {
        if ok {
            assert(gc.take(n as int) =~= gc);
        }
    }
    let mut j: usize = 0;
    while j < PAGE
        invariant
            j <= PAGE,
            e@.len() == b@.len() == PAGE,
            e@ == enc(leaf, c@),
            forall|m: int| 0 <= m < j ==> e@[m] == b@[m],
            ok ==> e@ == b@,
            !ok ==> forall|leaf: bool, c: Seq<CellV>| size(c) <= CAP ==> b@ != #[trigger] enc(leaf, c),
        decreases PAGE - j,
    {
        if e[j] != b[j] {
            return None;
        }
        j += 1;
    }
    assert(e@ =~= b@);
    Some((leaf, c))
}

} // verus!
