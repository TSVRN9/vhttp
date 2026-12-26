//! Which version of each page counts. A block of the page file says its version in its last 4 bytes under the checksum, and a
//! table says which version each page has, a table above it which version each table has, and the first record of the log, the
//! root, which version each of those. So an old block, left where a write was lost, is known to be old, in whatever way it was lost;
//! that it is in its own place `db_disk::crc::stamp` sees to. The 4 bytes the version takes from a page are in its table.
//!
//! A table has two blocks, used in turn: a checkpoint writes the changed ones where the root does not look, and the next root, which
//! empties the log, makes them count, all at once. So a checkpoint writes a table block only for a page that changed, two at most.
//!
//! The page file is cut into groups of 512 blocks: two for the table of the 508 pages in the last ones, and two for a table of 1020 such
//! tables, which only every 1020th group uses.
#[cfg(verus_only)]
use crate::fmt::zeros;
use crate::redo::*;
use db_disk::crc::*;
use db_disk::page::*;
use vstd::prelude::*;

verus! {

/// Pages of a table.
pub const LOW: u64 = 508;

/// Tables of a table.
pub const MID: u64 = 1020;

pub const GROUP: u64 = 512;

/// The root has room for no more. They take 2 TB.
pub const MOST: u64 = 528_523_200;

// --- words ---

/// Word `i` of a block's payload.
pub open spec fn word_at(d: Seq<u8>, i: int) -> u32 {
    num4(d.subrange(4 * i, 4 * i + 4))
}

/// The version of a block.
pub open spec fn vers(d: Seq<u8>) -> u32 {
    word_at(d, 1022)
}

pub open spec fn blank() -> Seq<u8> {
    zeros(PAGE as nat)
}

pub open spec fn with_word(d: Seq<u8>, i: int, w: u32) -> Seq<u8> {
    d.take(4 * i) + le32(w) + d.skip(4 * i + 4)
}

pub proof fn lemma_word_at(d: Seq<u8>, i: int, w: u32)
    requires
        0 <= i,
        4 * i + 4 <= d.len(),
        d.subrange(4 * i, 4 * i + 4) == le32(w),
    ensures
        word_at(d, i) == w,
{
    lemma_num4(w);
}

pub proof fn lemma_with_word(d: Seq<u8>, i: int, w: u32)
    requires
        0 <= i < 1023,
        d.len() == PAGE,
    ensures
        with_word(d, i, w).len() == PAGE,
        forall|j: int| 0 <= j < 1023 ==> #[trigger] word_at(with_word(d, i, w), j) == if j == i {
            w
        } else {
            word_at(d, j)
        },
{
    let x = with_word(d, i, w);
    assert forall|j: int| 0 <= j < 1023 implies #[trigger] word_at(x, j) == if j == i {
        w
    } else {
        word_at(d, j)
    } by {
        if j == i {
            assert(x.subrange(4 * j, 4 * j + 4) =~= le32(w));
            lemma_num4(w);
        } else {
            assert(x.subrange(4 * j, 4 * j + 4) =~= d.subrange(4 * j, 4 * j + 4));
        }
    }
}

pub proof fn lemma_blank()
    ensures
        blank().len() == PAGE,
        forall|j: int| 0 <= j < 1023 ==> #[trigger] word_at(blank(), j) == 0,
{
    assert(0u32 as u8 == 0 && (0u32 >> 8) as u8 == 0 && (0u32 >> 16) as u8 == 0 && (0u32 >> 24) as u8 == 0) by (bit_vector);
    assert forall|j: int| 0 <= j < 1023 implies #[trigger] word_at(blank(), j) == 0 by {
        assert(blank().subrange(4 * j, 4 * j + 4) =~= le32(0));
        lemma_num4(0);
    }
}

// --- where things are ---

/// The block of page `p`.
pub open spec fn page_block(p: int) -> int {
    p / 508 * 512 + 4 + p % 508
}

/// The block of the table of group `t`, for version `e` of it.
pub open spec fn low_block(t: int, e: int) -> int {
    t * 512 + e % 2
}

/// The block of the table of the tables of the groups from `s * 1020` on.
pub open spec fn mid_block(s: int, e: int) -> int {
    s * 522_240 + 2 + e % 2
}

/// Pages in a file of `f` blocks.
pub open spec fn page_count(f: int) -> int {
    let c = f / 512 * 508 + if f % 512 > 4 {
        f % 512 - 4
    } else {
        0
    };
    if c < MOST {
        c
    } else {
        MOST as int
    }
}

/// Tables for `n` pages.
pub open spec fn low_count(n: int) -> int {
    (n + 507) / 508
}

/// Tables for those.
pub open spec fn mid_count(n: int) -> int {
    (low_count(n) + 1019) / 1020
}

/// Everything that counts is in the file.
pub proof fn lemma_inside(f: int, n: int)
    requires
        0 <= n <= page_count(f),
        0 <= f,
    ensures
        n <= MOST,
        low_count(n) <= 1_040_400,
        mid_count(n) <= 1020,
        forall|p: int| 0 <= p < n ==> 0 <= #[trigger] page_block(p) < f && p / 508 < low_count(n) && p % 508 < 508,
        forall|t: int, e: int| 0 <= t < low_count(n) ==> 0 <= #[trigger] low_block(t, e) < f && t / 1020 < mid_count(n),
        forall|s: int, e: int| 0 <= s < mid_count(n) ==> 0 <= #[trigger] mid_block(s, e) < f,
{
}

/// A block has one group and one place in it.
proof fn lemma_one_place(a: int, i: int, b: int, j: int)
    requires
        0 <= i < 512,
        0 <= j < 512,
    ensures
        a * 512 + i == b * 512 + j ==> a == b && i == j,
{
}

/// And nothing is where something else is.
pub proof fn lemma_apart(p: int, q: int, t: int, u: int, s: int, r: int, e: int, g: int)
    requires
        0 <= p,
        0 <= q,
        0 <= t,
        0 <= u,
        0 <= s,
        0 <= r,
        0 <= e,
        0 <= g,
    ensures
        p != q ==> page_block(p) != page_block(q),
        page_block(p) != low_block(t, e),
        page_block(p) != mid_block(s, e),
        low_block(t, e) != mid_block(s, g),
        t != u || e % 2 != g % 2 ==> low_block(t, e) != low_block(u, g),
        s != r || e % 2 != g % 2 ==> mid_block(s, e) != mid_block(r, g),
{
    let (a, i) = (p / 508, 4 + p % 508);
    let (x, y) = (e % 2, g % 2);
    assert(0 <= x < 2 && 0 <= y < 2);
    assert(p == a * 508 + p % 508 && 4 <= i < 512);
    assert(q == q / 508 * 508 + q % 508 && 0 <= q % 508 < 508);
    lemma_one_place(a, i, q / 508, 4 + q % 508);
    lemma_one_place(a, i, t, x);
    lemma_one_place(a, i, s * 1020, 2 + x);
    lemma_one_place(t, x, s * 1020, 2 + y);
    lemma_one_place(t, x, u, y);
    lemma_one_place(s * 1020, 2 + x, r * 1020, 2 + y);
}

// --- the tables ---

/// The tables that count.
pub ghost struct Maps {
    pub top: Seq<u8>,
    pub mids: Seq<Seq<u8>>,
    pub lows: Seq<Seq<u8>>,
}

impl Maps {
    pub open spec fn mid_ver(self, s: int) -> u32 {
        word_at(self.top, s)
    }

    pub open spec fn low_ver(self, t: int) -> u32 {
        word_at(self.mids[t / 1020], t % 1020)
    }

    /// The version of page `p`; 0: it was never written.
    pub open spec fn page_ver(self, p: int) -> u32 {
        word_at(self.lows[p / 508], p % 508)
    }

    /// The last bytes of page `p`.
    pub open spec fn tail(self, p: int) -> u32 {
        word_at(self.lows[p / 508], 508 + p % 508)
    }

    /// The root looks at block `b`, for `n` pages.
    pub open spec fn uses(self, n: int, b: int) -> bool {
        ||| exists|s: int| 0 <= s < mid_count(n) && self.mid_ver(s) != 0 && b == #[trigger] mid_block(s, self.mid_ver(s) as int)
        ||| exists|t: int| 0 <= t < low_count(n) && self.low_ver(t) != 0 && b == #[trigger] low_block(t, self.low_ver(t) as int)
    }

    /// The tables for `n` pages in the blocks `r`.
    pub open spec fn held(self, r: Pgs, n: int) -> bool {
        &&& self.top.len() == PAGE
        &&& self.mids.len() == mid_count(n)
        &&& self.lows.len() == low_count(n)
        &&& forall|s: int| 0 <= s < mid_count(n) ==> is_at(r, mid_block(s, self.mid_ver(s) as int), self.mid_ver(s), #[trigger] self.mids[s])
        &&& forall|t: int| 0 <= t < low_count(n) ==> is_at(r, low_block(t, self.low_ver(t) as int), self.low_ver(t), #[trigger] self.lows[t])
    }

    /// The first `n` pages, in a file with room for `len`.
    pub open spec fn data(self, r: Pgs, n: int, len: int) -> Pgs {
        Seq::new(
            len as nat,
            |p: int|
                if p < n {
                    page_in(r[page_block(p)], self.page_ver(p), self.tail(p))
                } else {
                    None
                },
        )
    }
}

/// `c` is version `e` of the table with block `b`.
pub open spec fn is_at(r: Pgs, b: int, e: u32, c: Seq<u8>) -> bool {
    &&& c.len() == PAGE
    &&& if e == 0 {
        c == blank()
    } else {
        r[b] == Some(c) && vers(c) == e
    }
}

/// The page in a block with payload `y`, if it is version `e`. An older or a newer one is none, and so is one never written.
pub open spec fn page_in(y: Option<Seq<u8>>, e: u32, tail: u32) -> Option<Seq<u8>> {
    match y {
        Some(d) => if e != 0 && d.len() == PAGE && vers(d) == e {
            Some(d.take(4088) + le32(tail))
        } else {
            None
        },
        None => None,
    }
}

/// There is one way to read the tables.
pub proof fn lemma_one_map(a: Maps, b: Maps, r: Pgs, n: int)
    requires
        a.held(r, n),
        b.held(r, n),
        a.top == b.top,
        0 <= n,
    ensures
        a == b,
{
    assert forall|s: int| 0 <= s < mid_count(n) implies a.mids[s] == b.mids[s] by {
        assert(is_at(r, mid_block(s, a.mid_ver(s) as int), a.mid_ver(s), a.mids[s]));
        assert(is_at(r, mid_block(s, b.mid_ver(s) as int), b.mid_ver(s), b.mids[s]));
    }
    assert(a.mids =~= b.mids);
    assert forall|t: int| 0 <= t < low_count(n) implies a.lows[t] == b.lows[t] by {
        assert(is_at(r, low_block(t, a.low_ver(t) as int), a.low_ver(t), a.lows[t]));
        assert(is_at(r, low_block(t, b.low_ver(t) as int), b.low_ver(t), b.lows[t]));
    }
    assert(a.lows =~= b.lows);
}

/// Blocks the root does not look at may hold anything.
pub proof fn lemma_held_but(m: Maps, r: Pgs, q: Pgs, n: int, x: int)
    requires
        m.held(r, n),
        !m.uses(n, x),
        r.len() == q.len(),
        0 <= n <= page_count(r.len() as int),
        forall|b: int| 0 <= b < r.len() && b != x ==> #[trigger] q[b] == r[b],
    ensures
        m.held(q, n),
{
    lemma_inside(r.len() as int, n);
    assert forall|s: int| 0 <= s < mid_count(n) implies is_at(q, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), #[trigger] m.mids[s]) by {
        assert(is_at(r, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), m.mids[s]));
    }
    assert forall|t: int| 0 <= t < low_count(n) implies is_at(q, low_block(t, m.low_ver(t) as int), m.low_ver(t), #[trigger] m.lows[t]) by {
        assert(is_at(r, low_block(t, m.low_ver(t) as int), m.low_ver(t), m.lows[t]));
    }
}

// --- the root ---

/// Bytes of the root: the generation, the blocks of the device, the first table.
pub const ROOT: usize = 4104;

pub open spec fn root_size(x: Seq<u8>) -> int {
    word_at(x, 1) + 0x1_0000_0000 * word_at(x, 2)
}

pub open spec fn root_top(x: Seq<u8>) -> Seq<u8> {
    x.subrange(12, ROOT as int)
}

pub open spec fn root_of(gen: u32, size: u64, top: Seq<u8>) -> Seq<u8> {
    le32(gen) + le32((size % 0x1_0000_0000) as u32) + le32((size / 0x1_0000_0000) as u32) + top
}

pub proof fn lemma_root_of(gen: u32, size: u64, top: Seq<u8>)
    requires
        top.len() == PAGE,
    ensures
        root_of(gen, size, top).len() == ROOT,
        num4(root_of(gen, size, top).take(4)) == gen,
        root_size(root_of(gen, size, top)) == size,
        root_top(root_of(gen, size, top)) == top,
{
    let x = root_of(gen, size, top);
    let (lo, hi) = ((size % 0x1_0000_0000) as u32, (size / 0x1_0000_0000) as u32);
    assert(x.take(4) =~= le32(gen));
    lemma_num4(gen);
    assert(x.subrange(4, 8) =~= le32(lo));
    assert(x.subrange(8, 12) =~= le32(hi));
    lemma_word_at(x, 1, lo);
    lemma_word_at(x, 2, hi);
    assert(root_top(x) =~= top);
}

/// Pages the root `x` knows of, in a database whose journal has `n` blocks.
pub open spec fn root_pages(x: Seq<u8>, n: int) -> int {
    page_count(root_size(x) - 1 - n)
}

/// `rs` start with a root for a device of no more than `len` blocks, and the tables it leads to are `m`.
pub open spec fn rooted(rs: Seq<Seq<u8>>, m: Maps, r: Pgs, n: int, len: int) -> bool {
    &&& rs.len() > 0
    &&& rs[0].len() == ROOT
    &&& m.top == root_top(rs[0])
    &&& 1 + n <= root_size(rs[0]) <= len
    &&& m.held(r, root_pages(rs[0], n))
}

// --- what is refused ---

/// An old block, or a newer one, in the place of a page is no page.
pub proof fn lemma_old_page(m: Maps, r: Pgs, n: int, len: int, p: int, x: Seq<u8>)
    requires
        0 <= p < n <= len,
        0 <= page_block(p) < r.len(),
        vers(x) != m.page_ver(p),
    ensures
        m.data(r.update(page_block(p), Some(x)), n, len)[p] is None,
{
}

/// An old block in the place of a table that counts: no tables are found, so the file is refused.
pub proof fn lemma_old_table(m: Maps, r: Pgs, n: int, b: int, x: Seq<u8>)
    requires
        m.held(r, n),
        0 <= n <= page_count(r.len() as int),
        m.uses(n, b),
        r[b] matches Some(y) && vers(x) != vers(y),
    ensures
        forall|o: Maps| o.top == m.top ==> !#[trigger] o.held(r.update(b, Some(x)), n),
{
    lemma_inside(r.len() as int, n);
    let q = r.update(b, Some(x));
    assert forall|o: Maps| o.top == m.top implies !#[trigger] o.held(q, n) by {
        if o.held(q, n) {
            if exists|s: int| 0 <= s < mid_count(n) && m.mid_ver(s) != 0 && b == #[trigger] mid_block(s, m.mid_ver(s) as int) {
                let s = choose|s: int| 0 <= s < mid_count(n) && m.mid_ver(s) != 0 && b == #[trigger] mid_block(s, m.mid_ver(s) as int);
                assert(is_at(r, b, m.mid_ver(s), m.mids[s]));
                assert(is_at(q, b, o.mid_ver(s), o.mids[s]));
            } else {
                let t = choose|t: int| 0 <= t < low_count(n) && m.low_ver(t) != 0 && b == #[trigger] low_block(t, m.low_ver(t) as int);
                let s = t / 1020;
                assert(is_at(r, b, m.low_ver(t), m.lows[t]));
                assert(is_at(r, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), m.mids[s]));
                assert(is_at(q, mid_block(s, o.mid_ver(s) as int), o.mid_ver(s), o.mids[s]));
                lemma_apart(0, 0, t, 0, s, 0, m.low_ver(t) as int, m.mid_ver(s) as int);
                assert(o.mids[s] == m.mids[s]);
                assert(is_at(q, low_block(t, o.low_ver(t) as int), o.low_ver(t), o.lows[t]));
            }
        }
    }
}

} // verus!
