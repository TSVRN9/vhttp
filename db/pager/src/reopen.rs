//! Why opening a file is harmless: what a crash leaves at any moment meanwhile, recovery makes of it what it could have made of what the crash
//! before left. `Store::open` finds the root and the tables, gives the log a definite form (one `turn`), writes the tables anew, and then has
//! a new root, for the size the device has now, name them (another).
use crate::duo::*;
use crate::redo::*;
use crate::store::*;
use crate::table::*;
use crate::tree::*;
use crate::update::*;
use db_disk::disk::*;
use db_disk::either::*;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::part::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use vstd::prelude::*;

verus! {

/// `o` is the device as it was opened after a crash at `m`, with the records `rs`; `trust`: what it found there was.
pub open spec fn begun<D: Disk>(o: Duo<D>, m: Media, trust: bool) -> bool {
    let rs = o.log()@.synced;
    &&& o.inv()
    &&& !o.dead()
    &&& rs.len() > 0
    &&& m.may.len() == o.dev().blocks()
    &&& trust ==> forall|t: Pgs| #[trigger] picks(o.file(), t) ==> found(m, o.n(), rs, t)
    &&& file_sure(m) ==> trust && forall|img: Image| #[trigger] o.dev().media.crash_image(img) ==> opens(m)(img)
    &&& forall|f: Image| #[trigger] file_part(o.n(), o.dev().blocks()).of(o.dev().media).crash_image(f) ==> picks(o.file(), pages_of(f))
    &&& forall|p: int| 0 <= p < o.count() && o.file().pages[p] is Some ==> #[trigger] o.file().settled[p]
}

/// Sizes, of a file as it was opened.
pub proof fn lemma_begun<D: Disk>(o: Duo<D>, m: Media, trust: bool)
    requires
        begun(o, m, trust),
    ensures
        o.inv(),
        !o.dead(),
        o.log()@.synced.len() > 0,
        m.may.len() == o.dev().blocks() == o.dev().media.may.len() <= u64::MAX,
        o.count() == m.may.len() - 1 - o.n(),
        lens(o.file(), o.count()),
{
    o.lemma_quiet();
}

/// What was found with the tables `a` a crash could leave.
pub proof fn lemma_found_so(m: Media, n: u64, rs: Records, t: Pgs, a: Maps)
    requires
        found(m, n, rs, t),
        rooted(rs, a, t, n as int, m.may.len() as int),
        m.may.len() <= u64::MAX,
    ensures
        after_crash(m, Some(shown(a, t, rs, n))),
{
    hide(rooted);
    hide(shown);
    let img = choose|img: Image| #[trigger] m.crash_image(img) && laid(img, n) && log_reads(n, img, rs) && pages_of(file_of(n, img)) == t;
    assert(finds(img, n, rs, a));
    assert(rec(img, Some(shown(a, t, rs, n))));
}

/// If recovery is sure to succeed there are tables.
pub proof fn lemma_found_sure(m: Media, n: u64, rs: Records, t: Pgs) -> (a: Maps)
    requires
        found(m, n, rs, t),
        file_sure(m),
        m.may.len() <= u64::MAX,
    ensures
        rooted(rs, a, t, n as int, m.may.len() as int),
        after_crash(m, Some(shown(a, t, rs, n))),
{
    hide(rooted);
    hide(shown);
    let img = choose|img: Image| #[trigger] m.crash_image(img) && laid(img, n) && log_reads(n, img, rs) && pages_of(file_of(n, img)) == t;
    assert(file_ok(img));
    let a = lemma_read_so(img, n, rs);
    lemma_found_so(m, n, rs, t, a);
    a
}

/// Whatever is found while the header and the log are.
pub proof fn lemma_opens_tame(m: Media, img: Image)
    requires
        file_sure(m),
        opens(m)(img),
        img.len() == m.may.len() <= u64::MAX,
    ensures
        tame(m)(img),
{
    hide(rooted);
    hide(shown);
    let n = choose|n: u64| #[trigger] laid(img, n) && log_good(n, img);
    let ok = |s: Pgs| after_crash(m, Some(s));
    let t = blocks_in(n, img);
    assert forall|rs: Records| #[trigger] log_reads(n, img, rs) implies exists|a: Maps| #[trigger] rooted(rs, a, t, n as int, img.len() as int)
        && ok(shown(a, t, rs, n)) by {
        assert(found(m, n, rs, t));
        let a = lemma_found_sure(m, n, rs, t);
        assert(rooted(rs, a, t, n as int, img.len() as int) && ok(shown(a, t, rs, n)));
    }
    lemma_each(img, n, ok);
}

/// Two logs with the same batches, whose roots name the same tables and size.
pub open spec fn alike(a: Records, b: Records) -> bool {
    &&& a.len() > 0
    &&& b.len() > 0
    &&& a[0].len() == ROOT
    &&& b[0].len() == ROOT
    &&& root_size(a[0]) == root_size(b[0])
    &&& root_top(a[0]) == root_top(b[0])
    &&& a.skip(1) == b.skip(1)
}

/// What else than `new` is read then was there before, with the same pages.
proof fn lemma_other_log<D: Disk>(o: Duo<D>, m: Media, new: Records, img: Image, q: Records)
    requires
        begun(o, m, true),
        file_sure(m),
        o.dev().blocks() <= u64::MAX,
        turned(o.n(), o.dev().media, new)(img),
        log_reads(o.n(), img, q),
        q != new,
    ensures
        found(m, o.n(), q, blocks_in(o.n(), img)),
{
    hide(found);
    hide(picks);
    hide(either_good);
    hide(either_reads);
    let n = o.n();
    o.lemma_quiet();
    assert(either_could(o.flushes(), log_part(n).of(o.dev().media), q)) by {
        reveal(log_reads);
    }
    let j = lemma_log_beside(o, q, file_of(n, img));
    assert(opens(m)(j));
    assert(img.len() == m.may.len());
}

/// What the log can be read as after a crash, it can be beside any pages the crash can leave.
proof fn lemma_log_beside<D: Disk>(o: Duo<D>, q: Records, f: Image) -> (j: Image)
    requires
        o.inv(),
        !o.dead(),
        either_could(o.flushes(), log_part(o.n()).of(o.dev().media), q),
        file_part(o.n(), o.dev().blocks()).of(o.dev().media).crash_image(f),
    ensures
        o.dev().media.crash_image(j),
        laid(j, o.n()),
        log_reads(o.n(), j, q),
        file_of(o.n(), j) == f,
{
    hide(either_reads);
    let l = choose|l: Image| #[trigger] log_part(o.n()).of(o.dev().media).crash_image(l) && either_reads(o.flushes(), l, q);
    let j = o.lemma_joined(l, f);
    reveal(log_reads);
    j
}

/// While the log gets a definite form.
pub proof fn lemma_first_turn<D: Disk>(o: Duo<D>, m: Media, new: Records, img: Image)
    requires
        begun(o, m, true),
        file_sure(m),
        o.dev().blocks() <= u64::MAX,
        turned(o.n(), o.dev().media, new)(img),
        rooted_shape(o.log()@.synced) ==> alike(new, o.log()@.synced),
    ensures
        tame(m)(img),
{
    hide(rooted);
    hide(shown);
    hide(found);
    hide(either_good);
    hide(either_turns);
    let (n, rs) = (o.n(), o.log()@.synced);
    let t = blocks_in(n, img);
    let ok = |s: Pgs| after_crash(m, Some(s));
    o.lemma_quiet();
    assert(log_good(n, img)) by {
        reveal(log_good);
        reveal(either_turns);
    }
    assert(picks(o.file(), t));
    assert forall|q: Records| #[trigger] log_reads(n, img, q) implies exists|a: Maps| #[trigger] rooted(q, a, t, n as int, img.len() as int)
        && ok(shown(a, t, q, n)) by {
        if q == new {
            assert(found(m, n, rs, t));
            let a = lemma_found_sure(m, n, rs, t);
            lemma_alike(new, rs, a, t, n, img.len() as int);
            assert(rooted(q, a, t, n as int, img.len() as int) && ok(shown(a, t, q, n)));
        } else {
            lemma_other_log(o, m, new, img, q);
            let a = lemma_found_sure(m, n, q, t);
            assert(rooted(q, a, t, n as int, img.len() as int) && ok(shown(a, t, q, n)));
        }
    }
    lemma_each(img, n, ok);
}

/// The first record has the form of a root.
pub open spec fn rooted_shape(rs: Records) -> bool {
    rs.len() > 0 && rs[0].len() == ROOT
}

pub proof fn lemma_alike(a: Records, b: Records, m: Maps, t: Pgs, n: u64, len: int)
    requires
        rooted(b, m, t, n as int, len),
        rooted_shape(b) ==> alike(a, b),
    ensures
        rooted(a, m, t, n as int, len),
        shown(m, t, a, n) == shown(m, t, b, n),
{
}

/// While the tables are written anew: the log reads as `rs`, the old tables are `a`, and the pages they name are what the crash at
/// `m` left.
pub open spec fn reopening(n: u64, rs: Records, a: Maps, m: Media) -> spec_fn(Image) -> bool {
    |img: Image|
        {
            &&& laid(img, n)
            &&& img.len() == m.may.len()
            &&& log_yields(n, img, rs, rs)
            &&& rooted(rs, a, blocks_in(n, img), n as int, img.len() as int)
            &&& forall|p: int|
                0 <= p < root_pages(rs[0], n as int) ==> block_image(m.may[1 + n + page_block(p)], img[1 + n + #[trigger] page_block(p)])
        }
}

/// One more page image is found: pages from `img`, all else as it is.
proof fn lemma_mixed<D: Disk>(o: Duo<D>, m: Media, a: Maps, img: Image) -> (t: Pgs)
    requires
        begun(o, m, true),
        rooted(o.log()@.synced, a, o.file().pages, o.n() as int, m.may.len() as int),
        img.len() == m.may.len(),
        forall|p: int|
            0 <= p < root_pages(o.log()@.synced[0], o.n() as int) ==> block_image(
                o.dev().media.may[1 + o.n() + page_block(p)],
                img[1 + o.n() + #[trigger] page_block(p)],
            ),
    ensures
        found(m, o.n(), o.log()@.synced, t),
        rooted(o.log()@.synced, a, t, o.n() as int, m.may.len() as int),
        t.len() == blocks_in(o.n(), img).len(),
        forall|p: int| 0 <= p < root_pages(o.log()@.synced[0], o.n() as int) ==> t[#[trigger] page_block(p)] == blocks_in(o.n(), img)[page_block(p)],
{
    hide(page_count);
    hide(Maps::uses);
    let (n, rs) = (o.n(), o.log()@.synced);
    let c = root_pages(rs[0], n as int);
    let fp = file_part(n, o.dev().blocks());
    let dm = o.dev().media;
    o.lemma_quiet();
    lemma_cur_image(dm);
    lemma_rooted_pages(rs, a, o.file().pages, n as int, m.may.len() as int);
    lemma_inside(o.count() as int, c);
    let f = Seq::new(o.count(), |b: int| if exists|p: int| 0 <= p < c && b == #[trigger] page_block(p) { img[1 + n + b] } else { dm.cur[1 + n + b] });
    assert(fp.of(dm).crash_image(f)) by {
        assert forall|b: int| 0 <= b < f.len() implies block_image(fp.of(dm).may[b], #[trigger] f[b]) by {
            assert(fp.of(dm).may[b] == dm.may[1 + n + b]);
            if exists|p: int| 0 <= p < c && b == #[trigger] page_block(p) {
                let p = choose|p: int| 0 <= p < c && b == #[trigger] page_block(p);
                assert(block_image(dm.may[1 + n + page_block(p)], img[1 + n + page_block(p)]));
            } else {
                assert(block_image(dm.may[1 + n + b], dm.cur[1 + n + b]));
            }
        }
    }
    let t = pages_of(f);
    assert(picks(o.file(), t));
    lemma_picked_held(a, o.file(), t, c);
    assert forall|p: int| 0 <= p < c implies t[#[trigger] page_block(p)] == blocks_in(n, img)[page_block(p)] by {
        let b = page_block(p);
        assert(0 <= page_block(p) < o.count());
        assert(f[b] == img[1 + n + b]);
        assert(file_of(n, img)[b] == img[1 + n + b]);
    }
    t
}

/// Tables that are there are there however the other blocks read.
pub proof fn lemma_picked_held(a: Maps, v: PagesView, t: Pgs, n: int)
    requires
        a.held(v.pages, n),
        0 <= n <= page_count(v.pages.len() as int),
        t.len() == v.pages.len(),
        forall|b: int| 0 <= b < t.len() && v.pages[b] is Some ==> #[trigger] t[b] == v.pages[b] || v.gives[b].contains(t[b]),
        forall|p: int| 0 <= p < v.pages.len() && v.pages[p] is Some ==> forall|x: Option<Seq<u8>>| #[trigger]
            v.gives[p].contains(x) ==> x == v.pages[p],
    ensures
        a.held(t, n),
{
    lemma_inside(v.pages.len() as int, n);
    assert forall|b: int| 0 <= b < t.len() && v.pages[b] is Some implies #[trigger] t[b] == v.pages[b] by {
        assert(t[b] == v.pages[b] || v.gives[b].contains(t[b]));
    }
    assert forall|s: int| 0 <= s < mid_count(n) implies is_at(t, mid_block(s, a.mid_ver(s) as int), a.mid_ver(s), #[trigger] a.mids[s]) by {
        assert(is_at(v.pages, mid_block(s, a.mid_ver(s) as int), a.mid_ver(s), a.mids[s]));
    }
    assert forall|u: int| 0 <= u < low_count(n) implies is_at(t, low_block(u, a.low_ver(u) as int), a.low_ver(u), #[trigger] a.lows[u]) by {
        assert(is_at(v.pages, low_block(u, a.low_ver(u) as int), a.low_ver(u), a.lows[u]));
    }
}

/// Only the blocks of its pages matter for what a root shows.
proof fn lemma_same_shown(a: Maps, b: Maps, r: Pgs, t: Pgs, x: Records, y: Records, n: u64)
    requires
        r.len() == t.len(),
        x.skip(1) == y.skip(1),
        0 <= root_pages(x[0], n as int) <= root_pages(y[0], n as int) <= page_count(r.len() as int),
        widened(a, b, root_pages(x[0], n as int), root_pages(y[0], n as int)),
        forall|p: int| 0 <= p < root_pages(x[0], n as int) ==> t[#[trigger] page_block(p)] == r[page_block(p)],
    ensures
        shown(b, r, y, n) == shown(a, t, x, n),
{
    let (c0, c1, len) = (root_pages(x[0], n as int), root_pages(y[0], n as int), page_count(r.len() as int));
    assert(a.data(t, c0, len) =~= b.data(r, c1, len)) by {
        assert forall|p: int| 0 <= p < len implies #[trigger] a.data(t, c0, len)[p] == b.data(r, c1, len)[p] by {
            if p < c1 {
                let (v, w) = (b.page_ver(p), b.tail(p));
                if p < c0 {
                    assert(t[page_block(p)] == r[page_block(p)]);
                }
            }
        }
    }
}

pub proof fn lemma_reopening_tame<D: Disk>(o: Duo<D>, m: Media, rs1: Records, a: Maps, img: Image)
    requires
        begun(o, m, true),
        rooted(o.log()@.synced, a, o.file().pages, o.n() as int, m.may.len() as int),
        alike(rs1, o.log()@.synced),
        reopening(o.n(), rs1, a, o.dev().media)(img),
    ensures
        tame(m)(img),
        after_crash(m, Some(shown(a, blocks_in(o.n(), img), rs1, o.n()))),
{
    hide(begun);
    hide(rooted);
    hide(shown);
    let (n, rs) = (o.n(), o.log()@.synced);
    lemma_begun(o, m, true);
    let t = lemma_mixed(o, m, a, img);
    let r = blocks_in(n, img);
    lemma_found_so(m, n, rs, t, a);
    assert(r.len() == o.count());
    lemma_rooted_pages(rs, a, t, n as int, m.may.len() as int);
    lemma_same_shown(a, a, r, t, rs, rs1, n);
    let ok = |s: Pgs| after_crash(m, Some(s));
    assert forall|q: Records| #[trigger] log_reads(n, img, q) implies exists|a: Maps| #[trigger] rooted(q, a, r, n as int, img.len() as int)
        && ok(shown(a, r, q, n)) by {
        assert(q == rs1);
        assert(rooted(q, a, r, n as int, img.len() as int) && ok(shown(a, r, q, n)));
    }
    lemma_each(img, n, ok);
}

/// Tables where the root does not look do not matter.
pub proof fn lemma_reopening_open(n: u64, rs: Records, a: Maps, was: Maps, m: Media, c: int)
    requires
        0 <= root_pages(rs[0], n as int) <= c <= page_count(m.may.len() - 1 - n),
        1 + n <= m.may.len() <= u64::MAX,
        a.top == was.top,
        a.mids == was.mids,
    ensures
        open_to(reopening(n, rs, a, m), 1 + n, was, root_pages(rs[0], n as int), c, Map::empty()),
{
    let c0 = root_pages(rs[0], n as int);
    let q = reopening(n, rs, a, m);
    let len = m.may.len() - 1 - n;
    lemma_inside(len, c);
    assert forall|t: int, e: int| 0 <= t < low_count(c) && 0 <= e && !was.uses(c0, #[trigger] low_block(t, e)) implies blind(
        q,
        1 + n + low_block(t, e),
    ) by {
        lemma_uses_same(a, was, c0, low_block(t, e));
        assert forall|p: int| 0 <= p < c0 implies #[trigger] page_block(p) != low_block(t, e) by {
            lemma_apart(p, 0, t, 0, 0, 0, e, 0);
        }
        lemma_reopening_blind(n, rs, a, m, low_block(t, e));
    }
    assert forall|s: int, e: int| 0 <= s < mid_count(c) && 0 <= e && !was.uses(c0, #[trigger] mid_block(s, e)) implies blind(
        q,
        1 + n + mid_block(s, e),
    ) by {
        lemma_uses_same(a, was, c0, mid_block(s, e));
        assert forall|p: int| 0 <= p < c0 implies #[trigger] page_block(p) != mid_block(s, e) by {
            lemma_apart(p, 0, 0, 0, s, 0, e, 0);
        }
        lemma_reopening_blind(n, rs, a, m, mid_block(s, e));
    }
}

pub proof fn lemma_uses_same(a: Maps, b: Maps, n: int, x: int)
    requires
        a.top == b.top,
        a.mids == b.mids,
    ensures
        a.uses(n, x) == b.uses(n, x),
{
    assert forall|s: int| a.mid_ver(s) == #[trigger] b.mid_ver(s) by {}
    assert forall|t: int| a.low_ver(t) == #[trigger] b.low_ver(t) by {}
    if a.uses(n, x) {
        if exists|s: int| 0 <= s < mid_count(n) && a.mid_ver(s) != 0 && x == #[trigger] mid_block(s, a.mid_ver(s) as int) {
            let s = choose|s: int| 0 <= s < mid_count(n) && a.mid_ver(s) != 0 && x == #[trigger] mid_block(s, a.mid_ver(s) as int);
            assert(x == mid_block(s, b.mid_ver(s) as int));
        } else {
            let t = choose|t: int| 0 <= t < low_count(n) && a.low_ver(t) != 0 && x == #[trigger] low_block(t, a.low_ver(t) as int);
            assert(x == low_block(t, b.low_ver(t) as int));
        }
    }
    if b.uses(n, x) {
        if exists|s: int| 0 <= s < mid_count(n) && b.mid_ver(s) != 0 && x == #[trigger] mid_block(s, b.mid_ver(s) as int) {
            let s = choose|s: int| 0 <= s < mid_count(n) && b.mid_ver(s) != 0 && x == #[trigger] mid_block(s, b.mid_ver(s) as int);
            assert(x == mid_block(s, a.mid_ver(s) as int));
        } else {
            let t = choose|t: int| 0 <= t < low_count(n) && b.low_ver(t) != 0 && x == #[trigger] low_block(t, b.low_ver(t) as int);
            assert(x == low_block(t, a.low_ver(t) as int));
        }
    }
}

proof fn lemma_reopening_blind(n: u64, rs: Records, a: Maps, m: Media, x: int)
    requires
        1 + n <= m.may.len() <= u64::MAX,
        0 <= x < m.may.len() - 1 - n,
        0 <= root_pages(rs[0], n as int) <= page_count(m.may.len() - 1 - n),
        !a.uses(root_pages(rs[0], n as int), x),
        forall|p: int| 0 <= p < root_pages(rs[0], n as int) ==> #[trigger] page_block(p) != x,
    ensures
        blind(reopening(n, rs, a, m), 1 + n + x),
{
    let q = reopening(n, rs, a, m);
    let c = root_pages(rs[0], n as int);
    assert forall|img: Image, y: Seq<u8>| q(img) && 0 <= 1 + n + x < img.len() implies #[trigger] q(img.update(1 + n + x, y)) by {
        let j = img.update(1 + n + x, y);
        lemma_one_block(n, img, x, y);
        lemma_held_but(a, blocks_in(n, img), blocks_in(n, j), c, x);
        assert forall|p: int| 0 <= p < c implies block_image(m.may[1 + n + page_block(p)], j[1 + n + #[trigger] page_block(p)]) by {
            assert(block_image(m.may[1 + n + page_block(p)], img[1 + n + page_block(p)]));
        }
    }
}

/// While the new root takes the place of the old one, whose tables `a` are.
pub proof fn lemma_last_turn<D: Disk>(o: Duo<D>, m: Media, e: Duo<D>, rs1: Records, a: Maps, rs2: Records, b: Maps, img: Image)
    requires
        begun(o, m, true),
        rooted(o.log()@.synced, a, o.file().pages, o.n() as int, m.may.len() as int),
        alike(rs1, o.log()@.synced),
        e.inv(),
        !e.dead(),
        e.n() == o.n(),
        e.dev().blocks() == m.may.len(),
        e.log().settled(),
        e.log()@.synced == rs1,
        all_sat(e.dev().media, reopening(o.n(), rs1, a, o.dev().media)),
        rs2.len() > 0,
        rs2[0].len() == ROOT,
        rs2.skip(1) == rs1.skip(1),
        root_size(rs2[0]) == m.may.len(),
        root_top(rs2[0]) == b.top,
        rests(b, e.file(), root_pages(rs2[0], o.n() as int)),
        widened(a, b, root_pages(rs1[0], o.n() as int), root_pages(rs2[0], o.n() as int)),
        turned(o.n(), e.dev().media, rs2)(img),
    ensures
        tame(m)(img),
{
    hide(begun);
    hide(rooted);
    hide(shown);
    hide(rests);
    hide(widened);
    hide(reopening);
    reveal(log_good);
    let n = o.n();
    let t = blocks_in(n, img);
    let ok = |s: Pgs| after_crash(m, Some(s));
    lemma_begun(o, m, true);
    assert(img.len() == e.dev().media.may.len());
    assert(e.dev().media.may.len() == m.may.len()) by {
        e.lemma_quiet();
    }
    assert forall|q: Records| #[trigger] log_reads(n, img, q) implies exists|a: Maps| #[trigger] rooted(q, a, t, n as int, img.len() as int)
        && ok(shown(a, t, q, n)) by {
        let c = lemma_last_one(o, m, e, rs1, a, rs2, b, img, q);
        assert(rooted(q, c, t, n as int, img.len() as int) && ok(shown(c, t, q, n)));
    }
    lemma_each(img, n, ok);
}

/// What the log reads as then: the records before the turn, or the new ones.
proof fn lemma_last_one<D: Disk>(o: Duo<D>, m: Media, e: Duo<D>, rs1: Records, a: Maps, rs2: Records, b: Maps, img: Image, q: Records) -> (c: Maps)
    requires
        begun(o, m, true),
        rooted(o.log()@.synced, a, o.file().pages, o.n() as int, m.may.len() as int),
        alike(rs1, o.log()@.synced),
        e.inv(),
        !e.dead(),
        e.n() == o.n(),
        e.dev().blocks() == m.may.len(),
        e.log().settled(),
        e.log()@.synced == rs1,
        all_sat(e.dev().media, reopening(o.n(), rs1, a, o.dev().media)),
        rs2.len() > 0,
        rs2[0].len() == ROOT,
        rs2.skip(1) == rs1.skip(1),
        root_size(rs2[0]) == m.may.len(),
        root_top(rs2[0]) == b.top,
        rests(b, e.file(), root_pages(rs2[0], o.n() as int)),
        widened(a, b, root_pages(rs1[0], o.n() as int), root_pages(rs2[0], o.n() as int)),
        turned(o.n(), e.dev().media, rs2)(img),
        log_reads(o.n(), img, q),
    ensures
        rooted(q, c, blocks_in(o.n(), img), o.n() as int, img.len() as int),
        after_crash(m, Some(shown(c, blocks_in(o.n(), img), q, o.n()))),
{
    hide(begun);
    hide(rooted);
    hide(shown);
    hide(rests);
    hide(widened);
    hide(reopening);
    hide(either_reads);
    let n = o.n();
    let f = file_of(n, img);
    let em = e.dev().media;
    let lm = log_part(n).of(em);
    lemma_begun(o, m, true);
    e.lemma_quiet();
    if either_could(e.flushes(), lm, q) {
        let l = choose|l: Image| #[trigger] lm.crash_image(l) && either_reads(e.flushes(), l, q);
        let j = e.lemma_joined(l, f);
        assert(log_reads(n, j, q)) by {
            reveal(log_reads);
        }
        assert(reopening(n, rs1, a, o.dev().media)(j));
        lemma_reopening_tame(o, m, rs1, a, j);
        lemma_reopening_reads(n, rs1, a, o.dev().media, j, q);
        a
    } else {
        assert(q == rs2) by {
            reveal(log_reads);
        }
        lemma_last_new(o, m, e, rs1, a, rs2, b, img);
        b
    }
}

/// While the tables are written the log reads as one thing.
proof fn lemma_reopening_reads(n: u64, rs: Records, a: Maps, m: Media, img: Image, q: Records)
    requires
        reopening(n, rs, a, m)(img),
        log_reads(n, img, q),
    ensures
        q == rs,
        rooted(rs, a, blocks_in(n, img), n as int, img.len() as int),
{
    hide(rooted);
}

/// The new root leads to the new tables, which show the same.
proof fn lemma_last_new<D: Disk>(o: Duo<D>, m: Media, e: Duo<D>, rs1: Records, a: Maps, rs2: Records, b: Maps, img: Image)
    requires
        begun(o, m, true),
        rooted(o.log()@.synced, a, o.file().pages, o.n() as int, m.may.len() as int),
        alike(rs1, o.log()@.synced),
        e.inv(),
        !e.dead(),
        e.n() == o.n(),
        e.dev().blocks() == m.may.len(),
        e.log().settled(),
        e.log()@.synced == rs1,
        all_sat(e.dev().media, reopening(o.n(), rs1, a, o.dev().media)),
        rs2.len() > 0,
        rs2[0].len() == ROOT,
        rs2.skip(1) == rs1.skip(1),
        root_size(rs2[0]) == m.may.len(),
        root_top(rs2[0]) == b.top,
        rests(b, e.file(), root_pages(rs2[0], o.n() as int)),
        widened(a, b, root_pages(rs1[0], o.n() as int), root_pages(rs2[0], o.n() as int)),
        turned(o.n(), e.dev().media, rs2)(img),
    ensures
        rooted(rs2, b, blocks_in(o.n(), img), o.n() as int, img.len() as int),
        after_crash(m, Some(shown(b, blocks_in(o.n(), img), rs2, o.n()))),
{
    hide(begun);
    hide(rooted);
    hide(shown);
    hide(rests);
    hide(widened);
    let n = o.n();
    let t = blocks_in(n, img);
    lemma_begun(o, m, true);
    e.lemma_quiet();
    let em = e.dev().media;
    lemma_cur_image(em);
    log_part(n).lemma_cut(em, em.cur);
    let j = e.lemma_joined(log_of(n, em.cur), file_of(n, img));
    assert(reopening(n, rs1, a, o.dev().media)(j));
    lemma_reopening_tame(o, m, rs1, a, j);
    assert(both(n, rs1, rs1, e.file(), -1)(j));
    lemma_both_held(n, rs1, b, e.file(), root_pages(rs2[0], n as int), j);
    assert(t.len() == e.file().pages.len());
    lemma_rooted_pages(rs1, a, t, n as int, m.may.len() as int);
    lemma_same_shown(a, b, t, t, rs1, rs2, n);
    assert(rooted(rs2, b, t, n as int, img.len() as int)) by {
        reveal(rooted);
    }
}

/// Durable tables are there after a crash.
pub proof fn lemma_both_held(n: u64, rs: Records, b: Maps, v: PagesView, c: int, img: Image)
    requires
        both(n, rs, rs, v, -1)(img),
        rests(b, v, c),
    ensures
        b.held(blocks_in(n, img), c),
{
    let r = blocks_in(n, img);
    let f = file_of(n, img);
    lemma_inside(v.pages.len() as int, c);
    assert forall|x: int| 0 <= x < v.pages.len() && v.settled[x] implies #[trigger] r[x] == v.pages[x] by {
        assert(page_of(x, f[x]) == v.pages[x]);
    }
    assert forall|s: int| 0 <= s < mid_count(c) implies is_at(r, mid_block(s, b.mid_ver(s) as int), b.mid_ver(s), #[trigger] b.mids[s]) by {
        assert(is_at(v.pages, mid_block(s, b.mid_ver(s) as int), b.mid_ver(s), b.mids[s]));
        if b.mid_ver(s) != 0 {
            assert(b.uses(c, mid_block(s, b.mid_ver(s) as int)));
        }
    }
    assert forall|t: int| 0 <= t < low_count(c) implies is_at(r, low_block(t, b.low_ver(t) as int), b.low_ver(t), #[trigger] b.lows[t]) by {
        assert(is_at(v.pages, low_block(t, b.low_ver(t) as int), b.low_ver(t), b.lows[t]));
        if b.low_ver(t) != 0 {
            assert(b.uses(c, low_block(t, b.low_ver(t) as int)));
        }
    }
}

/// Whatever will be read of the pages, a crash could have left it with the others: `r` are the blocks the tables `a` were read from, `b`
/// the tables now, and `v` the page file now.
pub proof fn lemma_came<D: Disk>(o: Duo<D>, m: Media, r: Pgs, a: Maps, b: Maps, v: PagesView, c: int, t: Pgs)
    requires
        begun(o, m, true),
        picks(o.file(), r),
        rooted(o.log()@.synced, a, r, o.n() as int, m.may.len() as int),
        c == page_count(o.count() as int),
        root_pages(o.log()@.synced[0], o.n() as int) <= c,
        widened(a, b, root_pages(o.log()@.synced[0], o.n() as int), c),
        lens(v, o.count()),
        forall|p: int| 0 <= p < root_pages(o.log()@.synced[0], o.n() as int) ==> v.gives[#[trigger] page_block(p)] == o.file().gives[page_block(p)],
        picks(through(b, v, c), t),
    ensures
        after_crash(m, Some(trim(redo(t, o.log()@.synced.skip(1))))),
{
    let (n, rs) = (o.n(), o.log()@.synced);
    let c0 = root_pages(rs[0], n as int);
    lemma_begun(o, m, true);
    lemma_rooted_pages(rs, a, r, n as int, m.may.len() as int);
    let u = lemma_blocks_of(o.file(), r, b, v, c0, c, t);
    lemma_held_beside(a, r, u, c0);
    assert(rooted(rs, a, u, n as int, m.may.len() as int));
    assert(found(m, n, rs, u));
    lemma_found_so(m, n, rs, u, a);
    assert(a.data(u, c0, c) =~= t) by {
        assert(t.len() == c);
        assert forall|p: int| 0 <= p < c implies #[trigger] a.data(u, c0, c)[p] == t[p] by {
            let (e, w) = (b.page_ver(p), b.tail(p));
            if p < c0 {
                assert(page_in(u[page_block(p)], e, w) == t[p]);
            } else {
                assert(through(b, v, c).gives[p].contains(t[p]));
            }
        }
    }
}

/// Blocks that read as the pages `t`, and for the rest as `r`.
proof fn lemma_blocks_of(f: PagesView, r: Pgs, b: Maps, v: PagesView, c0: int, c: int, t: Pgs) -> (u: Pgs)
    requires
        picks(f, r),
        lens(f, r.len()),
        lens(v, r.len()),
        0 <= c0 <= c == page_count(r.len() as int),
        forall|p: int| 0 <= p < c0 ==> v.gives[#[trigger] page_block(p)] == f.gives[page_block(p)],
        picks(through(b, v, c), t),
    ensures
        picks(f, u),
        u.len() == r.len(),
        forall|p: int| 0 <= p < c0 ==> page_in(u[#[trigger] page_block(p)], b.page_ver(p), b.tail(p)) == t[p],
        forall|x: int| 0 <= x < r.len() && x % 512 < 4 ==> #[trigger] u[x] == r[x],
{
    hide(page_count);
    hide(Maps::uses);
    let g = f.gives;
    lemma_inside(r.len() as int, c);
    let y = |p: int| choose|y: Option<Seq<u8>>| #[trigger] g[page_block(p)].contains(y) && page_in(y, b.page_ver(p), b.tail(p)) == t[p];
    assert forall|p: int| 0 <= p < c0 implies g[#[trigger] page_block(p)].contains(y(p)) && page_in(y(p), b.page_ver(p), b.tail(p)) == t[p] by {
        assert(0 <= page_block(p) < r.len());
        assert(through(b, v, c).gives[p].contains(t[p]));
        assert(v.gives[page_block(p)] == g[page_block(p)]);
    }
    let is = |x: int, p: int| 0 <= p < c0 && x == page_block(p);
    let u: Pgs = Seq::new(r.len(), |x: int| if exists|p: int| #[trigger] is(x, p) { y(choose|p: int| #[trigger] is(x, p)) } else { r[x] });
    assert forall|p: int| 0 <= p < c0 implies u[#[trigger] page_block(p)] == y(p) by {
        assert(0 <= page_block(p) < r.len());
        assert(is(page_block(p), p));
        let k = choose|k: int| #[trigger] is(page_block(p), k);
        lemma_apart(p, k, 0, 0, 0, 0, 0, 0);
    }
    assert forall|x: int| 0 <= x < u.len() implies #[trigger] g[x].contains(u[x]) by {
        if exists|p: int| #[trigger] is(x, p) {
            let p = choose|p: int| #[trigger] is(x, p);
            assert(g[page_block(p)].contains(y(p)));
        } else {
            assert(g[x].contains(r[x]));
        }
    }
    assert forall|x: int| 0 <= x < r.len() && x % 512 < 4 implies #[trigger] u[x] == r[x] by {
        if exists|p: int| #[trigger] is(x, p) {
            let p = choose|p: int| #[trigger] is(x, p);
            lemma_spots(p, 0, 0, 0);
        }
    }
    u
}

/// The first four blocks of a group are for tables.
pub proof fn lemma_spots(p: int, t: int, s: int, e: int)
    requires
        0 <= p,
        0 <= t,
        0 <= s,
        0 <= e,
    ensures
        page_block(p) % 512 >= 4,
        low_block(t, e) % 512 < 4,
        mid_block(s, e) % 512 < 4,
{
}

/// Tables stay whatever is in the blocks of pages.
proof fn lemma_held_beside(a: Maps, r: Pgs, u: Pgs, n: int)
    requires
        a.held(r, n),
        u.len() == r.len(),
        0 <= n <= page_count(r.len() as int),
        forall|x: int| 0 <= x < r.len() && x % 512 < 4 ==> #[trigger] u[x] == r[x],
    ensures
        a.held(u, n),
{
    hide(page_count);
    hide(Maps::uses);
    hide(low_block);
    hide(mid_block);
    lemma_inside(r.len() as int, n);
    assert forall|s: int| 0 <= s < mid_count(n) implies is_at(u, mid_block(s, a.mid_ver(s) as int), a.mid_ver(s), #[trigger] a.mids[s]) by {
        let b = mid_block(s, a.mid_ver(s) as int);
        assert(is_at(r, b, a.mid_ver(s), a.mids[s]));
        lemma_spots(0, 0, s, a.mid_ver(s) as int);
        assert(0 <= mid_block(s, a.mid_ver(s) as int) < r.len());
        assert(u[b] == r[b]);
    }
    assert forall|k: int| 0 <= k < low_count(n) implies is_at(u, low_block(k, a.low_ver(k) as int), a.low_ver(k), #[trigger] a.lows[k]) by {
        let b = low_block(k, a.low_ver(k) as int);
        assert(is_at(r, b, a.low_ver(k), a.lows[k]));
        lemma_spots(0, k, 0, a.low_ver(k) as int);
        assert(0 <= low_block(k, a.low_ver(k) as int) < r.len());
        assert(u[b] == r[b]);
    }
}

// --- the steps of `Store::open` ---

pub proof fn lemma_opens_steps(m: Media, a: DiskState, b: DiskState)
    requires
        file_sure(m),
        a.media == m,
        a.media.wf(),
        a.blocks() <= u64::MAX,
        steps(a, b, opens(m)),
        steps(a, b, any()),
    ensures
        steps(a, b, tame(m)),
{
    hide(tame);
    let p = opens(m);
    let q = tame(m);
    assert forall|t: int, img: Image| a.trace.len() <= t < b.trace.len() && #[trigger] b.trace[t].crash_image(img) implies q(img) by {
        assert(p(img));
        assert(img.len() == m.may.len());
        lemma_opens_tame(m, img);
    }
}

/// The tables are there if recovery is sure to succeed.
pub proof fn lemma_tables_there<D: Disk>(o: Duo<D>, m: Media) -> (a: Maps)
    requires
        begun(o, m, true),
        file_sure(m),
    ensures
        rooted(o.log()@.synced, a, o.file().pages, o.n() as int, m.may.len() as int),
{
    lemma_begun(o, m, true);
    o.lemma_quiet();
    assert(picks(o.file(), o.file().pages));
    lemma_found_sure(m, o.n(), o.log()@.synced, o.file().pages)
}

/// Then none is lost.
pub proof fn lemma_not_lost<D: Disk>(o: Duo<D>, a: Maps, n: int)
    requires
        o.inv(),
        !o.dead(),
        0 <= n <= page_count(o.count() as int),
        a.held(o.file().pages, n),
    ensures
        forall|s: int| 0 <= s < mid_count(n) ==> !#[trigger] lost(o.file(), mid_block(s, word_at(a.top, s) as int), word_at(a.top, s)),
        !lost_low(o.file(), a, n),
{
    let v = o.file();
    o.lemma_quiet();
    lemma_inside(o.count() as int, n);
    assert forall|s: int| 0 <= s < mid_count(n) implies !#[trigger] lost(v, mid_block(s, word_at(a.top, s) as int), word_at(a.top, s)) by {
        assert(is_at(v.pages, mid_block(s, a.mid_ver(s) as int), a.mid_ver(s), a.mids[s]));
        assert(0 <= mid_block(s, a.mid_ver(s) as int) < v.pages.len());
    }
    assert forall|t: int| 0 <= t < low_count(n) implies !#[trigger] lost(v, low_block(t, a.low_ver(t) as int), a.low_ver(t)) by {
        assert(is_at(v.pages, low_block(t, a.low_ver(t) as int), a.low_ver(t), a.lows[t]));
        assert(0 <= low_block(t, a.low_ver(t) as int) < v.pages.len());
    }
}

pub proof fn lemma_first_steps<D: Disk>(o: Duo<D>, m: Media, new: Records, d0: DiskState, d1: DiskState)
    requires
        begun(o, m, true),
        file_sure(m),
        steps(d0, o.dev(), tame(m)),
        steps(o.dev(), d1, turned(o.n(), o.dev().media, new)),
        rooted_shape(o.log()@.synced) ==> alike(new, o.log()@.synced),
    ensures
        steps(d0, d1, tame(m)),
{
    hide(begun);
    hide(tame);
    hide(turned);
    lemma_begun(o, m, true);
    let p = turned(o.n(), o.dev().media, new);
    let q = tame(m);
    assert forall|img: Image| #[trigger] p(img) implies q(img) by {
        lemma_first_turn(o, m, new, img);
    }
    lemma_steps_weaken(o.dev(), d1, p, q);
    lemma_steps_trans(d0, o.dev(), d1, q);
}

/// `e` is `o` after the first turn, `rs1` its records, and `was` the tables read, from blocks that read as `mr`.
pub open spec fn retakes<D: Disk>(o: Duo<D>, e: Duo<D>, rs1: Records, was: Tree, mr: Pgs) -> bool {
    let n0 = was.n as int;
    &&& e.inv()
    &&& !e.dead()
    &&& e.n() == o.n()
    &&& e.flushes() == o.flushes()
    &&& e.since() == o.since()
    &&& e.count() == o.count()
    &&& e.faulty() == o.faulty()
    &&& e.log().settled()
    &&& e.log()@.synced == rs1
    &&& e.log()@.buffered.len() == 0
    &&& e.file().pages == o.file().pages
    &&& e.file().gives == o.file().gives
    &&& forall|p: int| 0 <= p < o.count() && o.file().settled[p] ==> #[trigger] e.file().settled[p]
    &&& alike(rs1, o.log()@.synced)
    &&& 1 + o.n() <= root_size(rs1[0]) <= e.dev().blocks()
    &&& root_pages(rs1[0], o.n() as int) == n0
    &&& root_top(rs1[0]) == was.top@
    &&& was.top@.len() == PAGE
    &&& was.mids@.len() == mid_count(n0)
    &&& as_read(o.file(), mr, o.faulty())
    &&& forall|s: int| 0 <= s < mid_count(n0) ==> #[trigger] mid_at(mr, was.top@, s, was.mids@[s]@)
}

/// What is kept while the tables are written: something, if recovery was sure to succeed.
pub open spec fn writing<D: Disk>(o: Duo<D>, rs1: Records, a0: Maps, sure: bool) -> spec_fn(Image) -> bool {
    if sure {
        reopening(o.n(), rs1, a0, o.dev().media)
    } else {
        any()
    }
}

/// Tables read from blocks that read otherwise only where nothing was are the same.
pub proof fn lemma_loaded(a: Maps, v: PagesView, mr: Pgs, was: Tree, n: int, faulty: bool)
    requires
        a.held(v.pages, n),
        0 <= n <= page_count(v.pages.len() as int),
        as_read(v, mr, faulty),
        a.top == was.top@,
        was.mids@.len() == mid_count(n),
        forall|s: int| 0 <= s < mid_count(n) ==> #[trigger] mid_at(mr, was.top@, s, was.mids@[s]@),
    ensures
        a.mids == was.maps().mids,
{
    lemma_inside(v.pages.len() as int, n);
    assert forall|s: int| 0 <= s < mid_count(n) implies a.mids[s] == was.maps().mids[s] by {
        let b = mid_block(s, a.mid_ver(s) as int);
        assert(is_at(v.pages, b, a.mid_ver(s), a.mids[s]));
        assert(mid_at(mr, was.top@, s, was.mids@[s]@));
        assert(0 <= mid_block(s, a.mid_ver(s) as int) < v.pages.len());
        assert(mr[b] == v.pages[b] || v.pages[b] is None);
    }
    assert(a.mids =~= was.maps().mids);
}

/// What `renew` needs, before the first table is written.
pub proof fn lemma_retake<D: Disk>(o: Duo<D>, e: Duo<D>, m: Media, rs1: Records, was: Tree, mr: Pgs, a0: Maps, n: int, sure: bool)
    requires
        begun(o, m, sure || !o.faulty()),
        sure ==> file_sure(m) && rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, m.may.len() as int),
        retakes(o, e, rs1, was, mr),
        n == page_count(o.count() as int),
        steps(o.dev(), e.dev(), any()),
        sure ==> steps(o.dev(), e.dev(), turned(o.n(), o.dev().media, rs1)),
    ensures
        was.n <= n,
        all_sat(e.dev().media, writing(o, rs1, a0, sure)),
        open_to(writing(o, rs1, a0, sure), 1 + e.n(), was.maps(), was.n as int, n, Map::empty()),
        as_read(e.file(), mr, e.faulty()),
        sure ==> a0.mids == was.maps().mids && !lost_low(e.file(), was.maps(), was.n as int),
{
    hide(begun);
    hide(rooted);
    hide(reopening);
    hide(turned);
    let n0 = was.n as int;
    lemma_begun(o, m, sure || !o.faulty());
    lemma_smaller(rs1, o.n(), o.count());
    if sure {
        lemma_rooted_held(o.log()@.synced, a0, o.file().pages, o.n() as int, m.may.len() as int);
        lemma_loaded(a0, o.file(), mr, was, n0, o.faulty());
        lemma_reopening_open(o.n(), rs1, a0, was.maps(), o.dev().media, n);
        lemma_begin_writing(o, e, m, rs1, a0);
        lemma_not_lost(e, a0, n0);
        lemma_lost_same(e.file(), a0, was.maps(), n0);
    }
}

proof fn lemma_smaller(rs: Records, n: u64, c: nat)
    requires
        1 + n <= root_size(rs[0]) <= 1 + n + c,
    ensures
        0 <= root_pages(rs[0], n as int) <= page_count(c as int),
{
    let f = root_size(rs[0]) - 1 - n;
    lemma_more_room(f, c as int);
    assert(0 <= page_count(f));
}

proof fn lemma_rooted_held(rs: Records, a: Maps, t: Pgs, n: int, len: int)
    requires
        rooted(rs, a, t, n, len),
    ensures
        a.held(t, root_pages(rs[0], n)),
        a.top == root_top(rs[0]),
{
}

proof fn lemma_lost_same(v: PagesView, a: Maps, b: Maps, n: int)
    requires
        a.mids == b.mids,
        !lost_low(v, a, n),
    ensures
        !lost_low(v, b, n),
{
    if lost_low(v, b, n) {
        let t = choose|t: int| 0 <= t < low_count(n) && #[trigger] lost(v, low_block(t, b.low_ver(t) as int), b.low_ver(t));
        assert(a.low_ver(t) == b.low_ver(t));
        assert(lost(v, low_block(t, a.low_ver(t) as int), a.low_ver(t)));
    }
}

/// The tables the root led to are durable once everything found is.
pub proof fn lemma_still_rests<D: Disk>(o: Duo<D>, e: Duo<D>, m: Media, a0: Maps)
    requires
        begun(o, m, true),
        rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, m.may.len() as int),
        e.inv(),
        !e.dead(),
        e.count() == o.count(),
        e.file().pages == o.file().pages,
        forall|p: int| 0 <= p < o.count() && o.file().settled[p] ==> #[trigger] e.file().settled[p],
    ensures
        rests(a0, e.file(), root_pages(o.log()@.synced[0], o.n() as int)),
{
    let c = root_pages(o.log()@.synced[0], o.n() as int);
    o.lemma_quiet();
    e.lemma_quiet();
    lemma_rooted_pages(o.log()@.synced, a0, o.file().pages, o.n() as int, m.may.len() as int);
    lemma_inside(o.count() as int, c);
    assert forall|b: int| #[trigger] a0.uses(c, b) implies e.file().settled[b] by {
        lemma_used_some(a0, o.file().pages, c, b);
        assert(o.file().settled[b]);
    }
}

proof fn lemma_begin_writing<D: Disk>(o: Duo<D>, e: Duo<D>, m: Media, rs1: Records, a0: Maps)
    requires
        begun(o, m, true),
        rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, m.may.len() as int),
        alike(rs1, o.log()@.synced),
        e.inv(),
        !e.dead(),
        e.n() == o.n(),
        e.count() == o.count(),
        e.log().settled(),
        e.log()@.synced == rs1,
        e.file().pages == o.file().pages,
        forall|p: int| 0 <= p < o.count() && o.file().settled[p] ==> #[trigger] e.file().settled[p],
        steps(o.dev(), e.dev(), turned(o.n(), o.dev().media, rs1)),
    ensures
        all_sat(e.dev().media, reopening(o.n(), rs1, a0, o.dev().media)),
{
    let n = o.n();
    let c = root_pages(rs1[0], n as int);
    let dm = o.dev().media;
    let t = turned(n, dm, rs1);
    o.lemma_quiet();
    e.lemma_quiet();
    lemma_rooted_pages(o.log()@.synced, a0, o.file().pages, n as int, m.may.len() as int);
    lemma_inside(o.count() as int, c);
    assert(rests(a0, e.file(), c)) by {
        assert forall|b: int| #[trigger] a0.uses(c, b) implies e.file().settled[b] by {
            lemma_used_some(a0, o.file().pages, c, b);
            assert(o.file().settled[b]);
        }
    }
    assert forall|img: Image| #[trigger] e.dev().media.crash_image(img) implies reopening(n, rs1, a0, dm)(img) by {
        let more = o.dev().trace.len() < e.dev().trace.len();
        if more {
            assert(e.dev().trace.last().crash_image(img));
            assert(t(img));
        } else {
            assert(e.dev().trace =~= o.dev().trace);
        }
        assert(both(n, rs1, rs1, e.file(), -1)(img));
        lemma_both_held(n, rs1, a0, e.file(), c, img);
        let f = file_of(n, img);
        assert forall|p: int| 0 <= p < c implies block_image(dm.may[1 + n + page_block(p)], img[1 + n + #[trigger] page_block(p)]) by {
            let b = page_block(p);
            assert(0 <= page_block(p) < o.count());
            if more {
                assert(block_image(file_part(n, dm.may.len()).of(dm).may[b], f[b]));
            }
        }
    }
}

pub proof fn lemma_writing_steps<D: Disk>(o: Duo<D>, m: Media, rs1: Records, a0: Maps, sure: bool, d0: DiskState, d1: DiskState, d2: DiskState)
    requires
        sure ==> begun(o, m, true) && rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, m.may.len() as int),
        sure ==> alike(rs1, o.log()@.synced),
        steps(d0, d1, any()),
        sure ==> steps(d0, d1, tame(m)),
        steps(d1, d2, writing(o, rs1, a0, sure)),
    ensures
        steps(d0, d2, any()),
        sure ==> steps(d0, d2, tame(m)),
{
    hide(begun);
    hide(rooted);
    hide(tame);
    hide(reopening);
    let p = writing(o, rs1, a0, sure);
    lemma_steps_weaken(d1, d2, p, any());
    lemma_steps_trans(d0, d1, d2, any());
    if sure {
        let q = tame(m);
        assert forall|img: Image| #[trigger] p(img) implies q(img) by {
            lemma_reopening_tame(o, m, rs1, a0, img);
        }
        lemma_steps_weaken(d1, d2, p, q);
        lemma_steps_trans(d0, d1, d2, q);
    }
}

/// The tables `renew` read are those that are there.
pub proof fn lemma_same_tables<D: Disk>(o: Duo<D>, e: Duo<D>, a0: Maps, a: Maps, r: Pgs, n: int)
    requires
        a0.held(o.file().pages, n),
        e.file().pages == o.file().pages,
        0 <= n <= page_count(o.file().pages.len() as int),
        as_read(e.file(), r, e.faulty()),
        a.held(r, n),
        a.top == a0.top,
    ensures
        a == a0,
{
    let v = o.file();
    lemma_inside(v.pages.len() as int, n);
    assert forall|s: int| 0 <= s < mid_count(n) implies is_at(r, mid_block(s, a0.mid_ver(s) as int), a0.mid_ver(s), #[trigger] a0.mids[s]) by {
        assert(is_at(v.pages, mid_block(s, a0.mid_ver(s) as int), a0.mid_ver(s), a0.mids[s]));
        let b = mid_block(s, a0.mid_ver(s) as int);
        assert(0 <= mid_block(s, a0.mid_ver(s) as int) < r.len());
        assert(r[b] == v.pages[b] || v.pages[b] is None);
    }
    assert forall|u: int| 0 <= u < low_count(n) implies is_at(r, low_block(u, a0.low_ver(u) as int), a0.low_ver(u), #[trigger] a0.lows[u]) by {
        assert(is_at(v.pages, low_block(u, a0.low_ver(u) as int), a0.low_ver(u), a0.lows[u]));
        let b = low_block(u, a0.low_ver(u) as int);
        assert(0 <= low_block(u, a0.low_ver(u) as int) < r.len());
        assert(r[b] == v.pages[b] || v.pages[b] is None);
    }
    lemma_one_map(a, a0, r, n);
}

pub proof fn lemma_last_steps<D: Disk>(
    o: Duo<D>,
    m: Media,
    e: Duo<D>,
    rs1: Records,
    a: Maps,
    rs2: Records,
    b: Maps,
    d0: DiskState,
    d3: DiskState,
)
    requires
        begun(o, m, true),
        rooted(o.log()@.synced, a, o.file().pages, o.n() as int, m.may.len() as int),
        alike(rs1, o.log()@.synced),
        e.inv(),
        !e.dead(),
        e.n() == o.n(),
        e.dev().blocks() == m.may.len(),
        e.log().settled(),
        e.log()@.synced == rs1,
        all_sat(e.dev().media, reopening(o.n(), rs1, a, o.dev().media)),
        rs2.len() > 0,
        rs2[0].len() == ROOT,
        rs2.skip(1) == rs1.skip(1),
        root_size(rs2[0]) == m.may.len(),
        root_top(rs2[0]) == b.top,
        rests(b, e.file(), root_pages(rs2[0], o.n() as int)),
        widened(a, b, root_pages(rs1[0], o.n() as int), root_pages(rs2[0], o.n() as int)),
        steps(d0, e.dev(), tame(m)),
        steps(e.dev(), d3, turned(o.n(), e.dev().media, rs2)),
    ensures
        steps(d0, d3, tame(m)),
{
    hide(begun);
    hide(rooted);
    hide(tame);
    hide(turned);
    hide(rests);
    hide(widened);
    hide(reopening);
    let p = turned(o.n(), e.dev().media, rs2);
    let q = tame(m);
    assert forall|img: Image| #[trigger] p(img) implies q(img) by {
        lemma_last_turn(o, m, e, rs1, a, rs2, b, img);
    }
    lemma_steps_weaken(e.dev(), d3, p, q);
    lemma_steps_trans(d0, e.dev(), d3, q);
}

/// After a flush nothing the tables name is in flight.
pub proof fn lemma_flushed_covers(m: Maps, f: PagesView, n: int, bs: Records)
    requires
        0 <= n <= page_count(f.pages.len() as int),
        forall|y: int| 0 <= y < f.pages.len() && f.pages[y] is Some ==> #[trigger] f.settled[y],
    ensures
        covers(through(m, f, n), bs),
{
    lemma_inside(f.pages.len() as int, n);
    let t = through(m, f, n);
    assert forall|b: int| 0 <= b < n && #[trigger] top(bs, b) is None && t.pages[b] is Some implies t.settled[b] by {
        assert(0 <= page_block(b) < f.pages.len());
    }
}

/// The blocks of pages are not written while the tables are.
pub proof fn lemma_same_gives(v: PagesView, w: PagesView, m: Maps, n: int)
    requires
        but(v, w, spare(m, n, Map::empty())),
        lens(v, v.pages.len()),
        0 <= n <= page_count(v.pages.len() as int),
    ensures
        forall|p: int| 0 <= p < n ==> w.gives[#[trigger] page_block(p)] == v.gives[page_block(p)],
{
    lemma_inside(v.pages.len() as int, n);
    let s = spare(m, n, Map::<u64, Seq<u8>>::empty());
    assert forall|p: int| 0 <= p < n implies w.gives[#[trigger] page_block(p)] == v.gives[page_block(p)] by {
        lemma_spots(p, 0, 0, 0);
        assert(0 <= page_block(p) < v.pages.len());
        assert(!s(page_block(p)));
    }
}

pub proof fn lemma_came_so<D: Disk>(
    o: Duo<D>,
    e: Duo<D>,
    m: Media,
    a: Maps,
    r1: Pgs,
    sure: bool,
    a0: Maps,
    b: Maps,
    v: PagesView,
    n: int,
    was: Tree,
    rs1: Records,
    t: Pgs,
)
    requires
        begun(o, m, true),
        sure || !o.faulty(),
        sure ==> a == a0 && rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, m.may.len() as int),
        alike(rs1, o.log()@.synced),
        root_pages(rs1[0], o.n() as int) == was.n,
        1 + o.n() <= root_size(rs1[0]) <= m.may.len(),
        root_top(rs1[0]) == a.top,
        e.faulty() == o.faulty(),
        e.file().pages == o.file().pages,
        e.file().gives == o.file().gives,
        as_read(e.file(), r1, e.faulty()),
        a.held(r1, was.n as int),
        n == page_count(o.count() as int),
        widened(a, b, was.n as int, n),
        lens(v, o.count()),
        forall|p: int| 0 <= p < was.n ==> v.gives[#[trigger] page_block(p)] == e.file().gives[page_block(p)],
        picks(through(b, v, n), t),
    ensures
        after_crash(m, Some(trim(redo(t, rs1.skip(1))))),
{
    hide(begun);
    hide(widened);
    hide(after_crash);
    lemma_begun(o, m, true);
    o.lemma_quiet();
    let r = if sure { o.file().pages } else { r1 };
    lemma_smaller(rs1, o.n(), o.count());
    assert(picks(o.file(), r)) by {
        assert forall|x: int| 0 <= x < r.len() implies #[trigger] o.file().gives[x].contains(r[x]) by {
            assert(o.file().gives[x].contains(o.file().pages[x]));
            assert(r1[x] == o.file().pages[x] || o.file().gives[x].contains(r1[x]) || o.faulty());
        }
    }
    lemma_came(o, m, r, a, b, v, n, t);
}

/// The same of everything that can be read.
pub proof fn lemma_all_came<D: Disk>(
    o: Duo<D>,
    e: Duo<D>,
    m: Media,
    a: Maps,
    r1: Pgs,
    sure: bool,
    a0: Maps,
    b: Maps,
    v: PagesView,
    n: int,
    was: Tree,
    rs1: Records,
)
    requires
        begun(o, m, true),
        sure || !o.faulty(),
        sure ==> a == a0 && rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, m.may.len() as int),
        alike(rs1, o.log()@.synced),
        root_pages(rs1[0], o.n() as int) == was.n,
        1 + o.n() <= root_size(rs1[0]) <= m.may.len(),
        root_top(rs1[0]) == a.top,
        e.faulty() == o.faulty(),
        e.file().pages == o.file().pages,
        e.file().gives == o.file().gives,
        as_read(e.file(), r1, e.faulty()),
        a.held(r1, was.n as int),
        n == page_count(o.count() as int),
        widened(a, b, was.n as int, n),
        lens(v, o.count()),
        forall|p: int| 0 <= p < was.n ==> v.gives[#[trigger] page_block(p)] == e.file().gives[page_block(p)],
    ensures
        forall|t: Pgs| #[trigger] picks(through(b, v, n), t) ==> after_crash(m, Some(trim(redo(t, rs1.skip(1))))),
{
    hide(begun);
    hide(widened);
    hide(after_crash);
    hide(picks);
    assert forall|t: Pgs| #[trigger] picks(through(b, v, n), t) implies after_crash(m, Some(trim(redo(t, rs1.skip(1))))) by {
        lemma_came_so(o, e, m, a, r1, sure, a0, b, v, n, was, rs1, t);
    }
}

} // verus!
