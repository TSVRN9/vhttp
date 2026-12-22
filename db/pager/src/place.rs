//! Blocks that are not what was last written there. The drive said a write was done and it was not, or it went elsewhere, or a read is
//! answered with another block: then a block has a right checksum and the wrong contents. The checksum covers the block's
//! number (`db_disk::crc::stamp`), so a block from elsewhere is not taken for the one asked for; and which version of a block counts
//! is said by the tables over it (`tree`), so an old one is not either. This is certain, not likely, as long as no generation comes
//! back (after 2^31 - 1 checkpoints).
//!
//! Here is what recovery makes of a file with such a block: a page that is wrong is none (`lemma_page_refused`), and if a table the root
//! leads to is wrong the file is refused (`lemma_table_refused`), so `open` gives back an error (`lemma_no_open`). A write of the log's flag that was lost loses nothing
//! (`Vol::lemma_lost`), and a block left from an earlier use of the log is refused (`db_disk::log::lemma_other_gen`).
use crate::duo::*;
use crate::pager::*;
use crate::redo::*;
use crate::store::*;
use crate::tree::*;
#[allow(unused_imports)]
use crate::vol::*;
use db_disk::disk::*;
use db_disk::either::*;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use vstd::prelude::*;

verus! {

/// Block `x`, read as block `c` of the page file, is not version `e` of it: it was written for another block, or is another version.
pub open spec fn wrong(c: int, x: Seq<u8>, e: u32) -> bool {
    ||| exists|b: int| 0 <= b <= u32::MAX && b != c && #[trigger] page_of(b, x) is Some
    ||| page_of(c, x) matches Some(d) && vers(d) != e
}

/// Then it is not taken for that version.
proof fn lemma_wrong(c: int, x: Seq<u8>, e: u32)
    requires
        wrong(c, x, e),
        0 <= c <= u32::MAX,
    ensures
        page_of(c, x) matches Some(d) ==> vers(d) != e,
{
    if exists|b: int| 0 <= b <= u32::MAX && b != c && #[trigger] page_of(b, x) is Some {
        let b = choose|b: int| 0 <= b <= u32::MAX && b != c && #[trigger] page_of(b, x) is Some;
        lemma_misplaced(b, c, x);
    }
}

/// Recovery finds the records `rs` and the tables `m`; the block of page `p`, which is not in the log, is not the version the tables say. Then
/// there is no page `p`: `read` returns an error. So what recovery finds is no committed state, or one in which `p` is neither
/// in use nor free, but was never handed out.
pub proof fn lemma_page_refused(img: Image, n: u64, rs: Records, m: Maps, p: int, a: Meta, fl: Seq<u64>)
    requires
        finds(img, n, rs, m),
        img.len() <= u32::MAX,
        0 <= p < root_pages(rs[0], n as int),
        top(rs.skip(1), p) is None,
        wrong(page_block(p), file_of(n, img)[page_block(p)], m.page_ver(p)),
        formed(shown(m, blocks_in(n, img), rs, n), a, fl),
    ensures
        redo(m.data(blocks_in(n, img), root_pages(rs[0], n as int), page_count(blocks_in(n, img).len() as int)), rs.skip(1))[p] is None,
        p >= a.hwm,
{
    let (r, c) = (blocks_in(n, img), root_pages(rs[0], n as int));
    lemma_rooted_pages(rs, m, r, n as int, img.len() as int);
    lemma_inside(r.len() as int, c);
    let b = page_block(p);
    assert(0 <= page_block(p) < r.len());
    lemma_wrong(b, file_of(n, img)[b], m.page_ver(p));
    let s = redo(m.data(r, c, page_count(r.len() as int)), rs.skip(1));
    assert(r[b] == page_of(b, file_of(n, img)[b]));
    assert(s[p] is None);
    lemma_formed_whole(trim(s), a, fl);
    if p < a.hwm {
        assert(trim(s)[p] is Some);
    }
}

/// A file in which block `b` is wrong, and the root leads there: recovery fails, and yields nothing. `x` is what is in the block, `y` what
/// was, of version `e`.
pub proof fn lemma_table_refused(img: Image, n: u64, rs: Records, m: Maps, b: int, x: Seq<u8>)
    requires
        img.len() <= u32::MAX,
        laid(img, n),
        log_yields(n, img, rs, rs),
        rooted(rs, m, blocks_in(n, img), n as int, img.len() as int),
        m.uses(root_pages(rs[0], n as int), b),
        blocks_in(n, img)[b] matches Some(y) && wrong(b, x, vers(y)),
    ensures
        0 <= b < blocks_in(n, img).len(),
        forall|r: Option<Pgs>| #[trigger] rec(img.update(1 + n + b, x), r) ==> r is None,
{
    let (r, c) = (blocks_in(n, img), root_pages(rs[0], n as int));
    lemma_rooted_pages(rs, m, r, n as int, img.len() as int);
    lemma_inside(r.len() as int, c);
    assert(0 <= b < r.len());
    let j = img.update(1 + n + b, x);
    lemma_one_block(n, img, b, x);
    let q = blocks_in(n, j);
    lemma_wrong(b, x, vers(r[b]->0));
    assert(file_of(n, j)[b] == x);
    assert(q[b] == page_of(b, x));
    lemma_not_rooted(rs, m, r, n as int, img.len() as int, b, q[b]);
    assert forall|r: Option<Pgs>| #[trigger] rec(j, r) implies r is None by {
        if let Some(w) = r {
            let (k, s, o) = choose|k: u64, s: Records, o: Maps| #[trigger] finds(j, k, s, o) && w == shown(o, blocks_in(k, j), s, k);
            lemma_laid(j, n, k);
            assert(s == rs);
            assert(q =~= blocks_in(n, img).update(b, q[b]));
            assert(!rooted(rs, o, blocks_in(n, img).update(b, q[b]), n as int, img.len() as int));
        }
    }
}

/// With another table at `b` the root leads to nothing.
proof fn lemma_not_rooted(rs: Records, m: Maps, r: Pgs, n: int, size: int, b: int, x: Option<Seq<u8>>)
    requires
        size <= u32::MAX,
        rooted(rs, m, r, n, size),
        r.len() == size - 1 - n,
        0 <= n,
        m.uses(root_pages(rs[0], n), b),
        r[b] matches Some(y) && (x matches Some(z) ==> vers(z) != vers(y)),
    ensures
        forall|o: Maps| !#[trigger] rooted(rs, o, r.update(b, x), n, size),
{
    lemma_rooted_pages(rs, m, r, n, size);
    assert forall|o: Maps| !#[trigger] rooted(rs, o, r.update(b, x), n, size) by {
        if rooted(rs, o, r.update(b, x), n, size) {
            lemma_wrong_table(m, r, root_pages(rs[0], n), b, x, o);
        }
    }
}

/// `lemma_old_table`, also for a block that holds nothing.
proof fn lemma_wrong_table(m: Maps, r: Pgs, n: int, b: int, x: Option<Seq<u8>>, o: Maps)
    requires
        m.held(r, n),
        0 <= n <= page_count(r.len() as int),
        m.uses(n, b),
        r[b] matches Some(y) && (x matches Some(z) ==> vers(z) != vers(y)),
        o.top == m.top,
    ensures
        !o.held(r.update(b, x), n),
{
    if let Some(z) = x {
        lemma_old_table(m, r, n, b, z);
    } else if o.held(r.update(b, x), n) {
        // a block that holds nothing is refused as one with the version 0 would be
        let y = r[b]->0;
        lemma_inside(r.len() as int, n);
        let q = r.update(b, x);
        if exists|s: int| 0 <= s < mid_count(n) && m.mid_ver(s) != 0 && b == #[trigger] mid_block(s, m.mid_ver(s) as int) {
            let s = choose|s: int| 0 <= s < mid_count(n) && m.mid_ver(s) != 0 && b == #[trigger] mid_block(s, m.mid_ver(s) as int);
            assert(is_at(q, b, o.mid_ver(s), o.mids[s]));
        } else {
            let t = choose|t: int| 0 <= t < low_count(n) && m.low_ver(t) != 0 && b == #[trigger] low_block(t, m.low_ver(t) as int);
            let s = t / 1020;
            assert(is_at(r, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), m.mids[s]));
            assert(is_at(q, mid_block(s, o.mid_ver(s) as int), o.mid_ver(s), o.mids[s]));
            lemma_apart(0, 0, t, 0, s, 0, m.low_ver(t) as int, m.mid_ver(s) as int);
            assert(o.mids[s] == m.mids[s]);
            assert(is_at(q, low_block(t, o.low_ver(t) as int), o.low_ver(t), o.lows[t]));
        }
    }
}

/// A device that holds a file that is refused is not opened, if it does not fail: `Vol::open` promises `came_from`, and there is nothing it could.
pub proof fn lemma_no_open<D: Disk>(v: &Vol<D>, m: Media)
    requires
        v.inv(),
        !v.dead(),
        v.came_from(m),
        forall|img: Image, r: Option<Pgs>| #[trigger] m.crash_image(img) && #[trigger] rec(img, r) ==> r is None,
    ensures
        false,
{
    v.lemma_came_from(m);
    let s = trim(v.pgs());
    assert(after_crash(m, Some(s)));
}

} // verus!
