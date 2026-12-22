//! The file as the volume sees it: numbered pages, each known to be the newest one written (`tree`), and a log of batches. The root, the
//! first record of the log, is this module's: it says how large the device was, and which tables count. What recovery makes of a device is
//! defined here (`rec`).
use crate::cache::*;
use crate::duo::*;
use crate::redo::*;
use crate::refused::*;
#[cfg(verus_only)]
use crate::reopen::*;
use crate::table::*;
use crate::tree::*;
use crate::update::*;
use db_disk::crc::*;
use db_disk::disk::*;
use db_disk::either::*;
#[cfg(verus_only)]
use db_disk::journal::next;
use db_disk::journal::next_exec;
#[allow(unused_imports)]
#[cfg(verus_only)]
use db_disk::log::blocks_of;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::part::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use dbspec::seams::{Damage, Harm, Place};
use vstd::prelude::*;

verus! {

// --- recovery ---

/// What the blocks of the page file hold.
pub open spec fn blocks_in(n: u64, img: Image) -> Pgs {
    pages_of(file_of(n, img))
}

/// The pages that the log's records `rs`, a root and then batches, leave, with the tables `m` and the blocks `r`.
pub open spec fn shown(m: Maps, r: Pgs, rs: Records, n: u64) -> Pgs {
    trim(redo(m.data(r, root_pages(rs[0], n as int), page_count(r.len() as int)), rs.skip(1)))
}

/// Recovery of `img` succeeds: there is a header and a log, and whichever way that is read, a root that fits the device, and
/// every table it leads to.
pub open spec fn file_ok(img: Image) -> bool {
    exists|n: u64| #[trigger]
        laid(img, n) && log_good(n, img) && forall|rs: Records| #[trigger]
            log_reads(n, img, rs) ==> exists|m: Maps| #[trigger] rooted(rs, m, blocks_in(n, img), n as int, img.len() as int)
}

/// Recovery finds the records `rs` and the tables `m`.
pub open spec fn finds(img: Image, n: u64, rs: Records, m: Maps) -> bool {
    &&& laid(img, n)
    &&& log_reads(n, img, rs)
    &&& rooted(rs, m, blocks_in(n, img), n as int, img.len() as int)
}

/// Recovery of `img` may yield `r`, the pages that count; `None`: it is not a database file, or not all there.
pub open spec fn rec(img: Image, r: Option<Pgs>) -> bool {
    match r {
        None => !file_ok(img),
        Some(s) => exists|n: u64, rs: Records, m: Maps| #[trigger] finds(img, n, rs, m) && s == shown(m, blocks_in(n, img), rs, n),
    }
}

/// After a crash at `m` recovery may yield `r`.
pub open spec fn after_crash(m: Media, r: Option<Pgs>) -> bool {
    exists|img: Image| #[trigger] m.crash_image(img) && rec(img, r)
}

/// Whatever a crash at `m` leaves, recovery succeeds.
pub open spec fn file_sure(m: Media) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> file_ok(img)
}

/// Recovery succeeds and yields `s` or `t`.
pub open spec fn only(s: Pgs, t: Pgs) -> spec_fn(Image) -> bool {
    |img: Image| file_ok(img) && forall|r: Option<Pgs>| #[trigger] rec(img, r) ==> r == Some(s) || r == Some(t)
}

/// Recovery succeeds and yields what it could after a crash at `m`.
pub open spec fn tame(m: Media) -> spec_fn(Image) -> bool {
    |img: Image| file_ok(img) && forall|r: Option<Pgs>| #[trigger] rec(img, r) ==> r is Some && after_crash(m, r)
}

pub proof fn lemma_file_sure(m: Media)
    requires
        file_sure(m),
    ensures
        duo_sure(m),
{
    assert forall|img: Image| #[trigger] m.crash_image(img) implies readable(img) by {
        assert(file_ok(img));
    }
}

/// Recovery that succeeds yields something.
pub proof fn lemma_file_ok(img: Image) -> (s: Pgs)
    requires
        file_ok(img),
    ensures
        rec(img, Some(s)),
{
    let n = choose|n: u64| #[trigger]
        laid(img, n) && log_good(n, img) && forall|rs: Records| #[trigger]
            log_reads(n, img, rs) ==> exists|m: Maps| #[trigger] rooted(rs, m, blocks_in(n, img), n as int, img.len() as int);
    let rs = lemma_log_reads(n, img);
    let m = choose|m: Maps| #[trigger] rooted(rs, m, blocks_in(n, img), n as int, img.len() as int);
    assert(finds(img, n, rs, m));
    shown(m, blocks_in(n, img), rs, n)
}

/// What is needed of one image: for every way to read its log a root and tables, and the pages those show satisfy `ok`.
pub proof fn lemma_each(img: Image, n: u64, ok: spec_fn(Pgs) -> bool)
    requires
        laid(img, n),
        img.len() <= u64::MAX,
        log_good(n, img),
        forall|rs: Records| #[trigger]
            log_reads(n, img, rs) ==> exists|m: Maps| #[trigger] rooted(rs, m, blocks_in(n, img), n as int, img.len() as int) && ok(
                shown(m, blocks_in(n, img), rs, n),
            ),
    ensures
        file_ok(img),
        forall|r: Option<Pgs>| #[trigger] rec(img, r) ==> r is Some && ok(r->0),
{
    hide(shown);
    hide(rooted);
    let b = blocks_in(n, img);
    let len = img.len() as int;
    assert(file_ok(img)) by {
        assert forall|rs: Records| #[trigger] log_reads(n, img, rs) implies exists|m: Maps| #[trigger] rooted(rs, m, b, n as int, len) by {
            let m = choose|m: Maps| #[trigger] rooted(rs, m, b, n as int, len) && ok(shown(m, b, rs, n));
            assert(rooted(rs, m, b, n as int, len));
        }
    }
    assert forall|r: Option<Pgs>| #[trigger] rec(img, r) implies r is Some && ok(r->0) by {
        if r is Some {
            let (k, rs, m) = choose|k: u64, rs: Records, m: Maps| #[trigger] finds(img, k, rs, m) && r->0 == shown(m, blocks_in(k, img), rs, k);
            lemma_laid(img, n, k);
            let o = choose|o: Maps| #[trigger] rooted(rs, o, b, n as int, len) && ok(shown(o, b, rs, n));
            lemma_rooted_one(rs, m, o, b, n as int, len);
        }
    }
}

pub proof fn lemma_rooted_pages(rs: Records, m: Maps, b: Pgs, n: int, len: int)
    requires
        rooted(rs, m, b, n, len),
        b.len() == len - 1 - n,
        0 <= n,
    ensures
        0 <= root_pages(rs[0], n) <= page_count(b.len() as int),
{
    hide(Maps::held);
    hide(root_size);
    hide(root_top);
    let x = root_size(rs[0]) - 1 - n;
    assert(0 <= x <= b.len());
    lemma_more_room(x, b.len() as int);
    assert(0 <= page_count(x));
}

pub proof fn lemma_rooted_one(rs: Records, m: Maps, o: Maps, b: Pgs, n: int, len: int)
    requires
        rooted(rs, m, b, n, len),
        rooted(rs, o, b, n, len),
        b.len() == len - 1 - n,
        0 <= n,
    ensures
        m == o,
{
    lemma_rooted_pages(rs, m, b, n, len);
    lemma_one_map(m, o, b, root_pages(rs[0], n));
}

/// The other way round: how one image is read.
pub proof fn lemma_read_so(img: Image, n: u64, rs: Records) -> (m: Maps)
    requires
        file_ok(img),
        laid(img, n),
        log_reads(n, img, rs),
    ensures
        rooted(rs, m, blocks_in(n, img), n as int, img.len() as int),
        rec(img, Some(shown(m, blocks_in(n, img), rs, n))),
{
    hide(shown);
    hide(rooted);
    let k = choose|n: u64| #[trigger]
        laid(img, n) && log_good(n, img) && forall|rs: Records| #[trigger]
            log_reads(n, img, rs) ==> exists|m: Maps| #[trigger] rooted(rs, m, blocks_in(n, img), n as int, img.len() as int);
    lemma_laid(img, n, k);
    let m = choose|m: Maps| #[trigger] rooted(rs, m, blocks_in(n, img), n as int, img.len() as int);
    assert(finds(img, n, rs, m));
    m
}

// --- what is kept while the pages are written ---

/// A page the log says nothing about is settled in the file, or holds nothing.
pub open spec fn covers(v: PagesView, rs: Records) -> bool {
    &&& v.settled.len() == v.pages.len()
    &&& forall|b: int| 0 <= b < v.pages.len() && #[trigger] top(rs, b) is None && v.pages[b] is Some ==> v.settled[b]
}

/// The log reads as `rs`, the tables are `m`, and of the pages that the log says nothing about those that are settled in `v` are there.
pub open spec fn stays_so(n: u64, rs: Records, m: Maps, v: PagesView) -> spec_fn(Image) -> bool {
    |img: Image|
        {
            let r = blocks_in(n, img);
            &&& laid(img, n)
            &&& img.len() == 1 + n + v.pages.len()
            &&& log_yields(n, img, rs, rs)
            &&& rooted(rs, m, r, n as int, img.len() as int)
            &&& forall|p: int|
                0 <= p < root_pages(rs[0], n as int) && top(rs.skip(1), p) is None && v.settled[page_block(p)] ==> r[#[trigger] page_block(p)]
                    == v.pages[page_block(p)]
        }
}

/// Then recovery yields the pages of `v` under the log.
proof fn lemma_stays_only(n: u64, rs: Records, m: Maps, v: PagesView, img: Image)
    requires
        stays_so(n, rs, m, v)(img),
        img.len() <= u64::MAX,
        v.settled.len() == v.pages.len(),
        v.gives.len() == v.pages.len(),
        1 + n <= root_size(rs[0]) <= 1 + n + v.pages.len(),
        ({
            let t = through(m, v, page_count(v.pages.len() as int));
            &&& root_pages(rs[0], n as int) == page_count(v.pages.len() as int)
            &&& covers(t, rs.skip(1))
            &&& whole(redo(t.pages, rs.skip(1)))
        }),
    ensures
        ({
            let s = trim(redo(through(m, v, page_count(v.pages.len() as int)).pages, rs.skip(1)));
            only(s, s)(img)
        }),
{
    let c = page_count(v.pages.len() as int);
    let t = through(m, v, c);
    let bs = rs.skip(1);
    let s = trim(redo(t.pages, bs));
    let r = blocks_in(n, img);
    assert(r.len() == v.pages.len());
    lemma_inside(r.len() as int, c);
    let d = m.data(r, c, c);
    let (x, y) = (redo(t.pages, bs), redo(d, bs));
    assert forall|b: int| 0 <= b < x.len() && b < mark(x) implies #[trigger] y[b] == x[b] by {
        if top(bs, b) is None {
            assert(x[b] is Some);
            assert(t.settled[b]);
            assert(r[page_block(b)] == v.pages[page_block(b)]);
        }
    }
    lemma_trim_same(x, y);
    assert forall|q: Records| #[trigger] log_reads(n, img, q) implies exists|m: Maps| #[trigger]
        rooted(q, m, r, n as int, img.len() as int) && shown(m, r, q, n) == s by {
        assert(q == rs);
        assert(rooted(rs, m, r, n as int, img.len() as int) && shown(m, r, rs, n) == s);
    }
    lemma_each(img, n, |u: Pgs| u == s);
}

/// Between calls, and while the log takes a record.
proof fn lemma_both_stays(n: u64, a: Records, rs: Records, m: Maps, v: PagesView, img: Image)
    requires
        both(n, rs, a, v, -1)(img),
        img.len() == 1 + n + v.pages.len(),
        rooted(rs, m, v.pages, n as int, img.len() as int),
        rests(m, v, root_pages(rs[0], n as int)),
    ensures
        rooted(rs, m, blocks_in(n, img), n as int, img.len() as int),
        forall|p: int|
            0 <= p < root_pages(rs[0], n as int) && v.settled[page_block(p)] ==> blocks_in(n, img)[#[trigger] page_block(p)] == v.pages[page_block(p)],
{
    let c = root_pages(rs[0], n as int);
    let r = blocks_in(n, img);
    let q = v.pages;
    let f = file_of(n, img);
    lemma_inside(v.pages.len() as int, c);
    assert forall|b: int| 0 <= b < q.len() && v.settled[b] implies #[trigger] r[b] == q[b] by {
        assert(page_of(b, f[b]) == v.pages[b]);
    }
    assert forall|s: int| 0 <= s < mid_count(c) implies is_at(r, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), #[trigger] m.mids[s]) by {
        assert(is_at(q, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), m.mids[s]));
        if m.mid_ver(s) != 0 {
            assert(m.uses(c, mid_block(s, m.mid_ver(s) as int)));
        }
    }
    assert forall|t: int| 0 <= t < low_count(c) implies is_at(r, low_block(t, m.low_ver(t) as int), m.low_ver(t), #[trigger] m.lows[t]) by {
        assert(is_at(q, low_block(t, m.low_ver(t) as int), m.low_ver(t), m.lows[t]));
        if m.low_ver(t) != 0 {
            assert(m.uses(c, low_block(t, m.low_ver(t) as int)));
        }
    }
}

// --- one image, changed in one block ---

pub proof fn lemma_one_block(n: u64, img: Image, x: int, y: Seq<u8>)
    requires
        1 + n <= img.len() <= u64::MAX,
        0 <= x < img.len() - 1 - n,
    ensures
        ({
            let j = img.update(1 + n + x, y);
            &&& log_of(n, j) == log_of(n, img)
            &&& laid(j, n) == laid(img, n)
            &&& log_good(n, j) == log_good(n, img)
            &&& forall|rs: Records| #[trigger] log_reads(n, j, rs) == log_reads(n, img, rs)
            &&& blocks_in(n, j).len() == blocks_in(n, img).len()
            &&& forall|b: int| 0 <= b < blocks_in(n, img).len() && b != x ==> #[trigger] blocks_in(n, j)[b] == blocks_in(n, img)[b]
        }),
{
    let j = img.update(1 + n + x, y);
    assert(log_of(n, j) =~= log_of(n, img));
    assert(j[0] == img[0]);
    lemma_same_log(n, j, img);
    assert forall|b: int| 0 <= b < blocks_in(n, img).len() && b != x implies #[trigger] blocks_in(n, j)[b] == blocks_in(n, img)[b] by {
        assert(file_of(n, j)[b] == file_of(n, img)[b]);
    }
}

/// Neither the pages the log has nor the tables the root does not look at matter.
proof fn lemma_stays_open(n: u64, rs: Records, m: Maps, v: PagesView, over: Map<u64, Seq<u8>>)
    requires
        1 + n + v.pages.len() <= u64::MAX,
        root_pages(rs[0], n as int) == page_count(v.pages.len() as int),
        forall|p: u64| #[trigger] over.contains_key(p) ==> p < page_count(v.pages.len() as int) && top(rs.skip(1), p as int) is Some,
    ensures
        ({
            let c = page_count(v.pages.len() as int);
            open_to(stays_so(n, rs, m, v), 1 + n, m, c, c, over)
        }),
{
    let c = page_count(v.pages.len() as int);
    let q = stays_so(n, rs, m, v);
    lemma_inside(v.pages.len() as int, c);
    assert forall|p: u64| #[trigger] over.contains_key(p) implies blind(q, 1 + n + page_block(p as int)) by {
        lemma_page_free(m, c, p as int);
        assert(0 <= page_block(p as int) < v.pages.len());
        assert forall|p2: int| 0 <= p2 < c && #[trigger] page_block(p2) == page_block(p as int) implies top(rs.skip(1), p2) is Some by {
            lemma_apart(p2, p as int, 0, 0, 0, 0, 0, 0);
        }
        lemma_stays_blind(n, rs, m, v, page_block(p as int));
    }
    assert forall|t: int, e: int| 0 <= t < low_count(c) && 0 <= e && !m.uses(c, #[trigger] low_block(t, e)) implies blind(q, 1 + n + low_block(t, e)) by {
        assert forall|p2: int| 0 <= p2 < c && #[trigger] page_block(p2) == low_block(t, e) implies top(rs.skip(1), p2) is Some by {
            lemma_apart(p2, 0, t, 0, 0, 0, e, 0);
        }
        lemma_stays_blind(n, rs, m, v, low_block(t, e));
    }
    assert forall|s: int, e: int| 0 <= s < mid_count(c) && 0 <= e && !m.uses(c, #[trigger] mid_block(s, e)) implies blind(q, 1 + n + mid_block(s, e)) by {
        assert forall|p2: int| 0 <= p2 < c && #[trigger] page_block(p2) == mid_block(s, e) implies top(rs.skip(1), p2) is Some by {
            lemma_apart(p2, 0, 0, 0, s, 0, e, 0);
        }
        lemma_stays_blind(n, rs, m, v, mid_block(s, e));
    }
}

proof fn lemma_stays_blind(n: u64, rs: Records, m: Maps, v: PagesView, x: int)
    requires
        1 + n + v.pages.len() <= u64::MAX,
        root_pages(rs[0], n as int) == page_count(v.pages.len() as int),
        0 <= x < v.pages.len(),
        !m.uses(page_count(v.pages.len() as int), x),
        forall|p: int| 0 <= p < page_count(v.pages.len() as int) && #[trigger] page_block(p) == x ==> top(rs.skip(1), p) is Some,
    ensures
        blind(stays_so(n, rs, m, v), 1 + n + x),
{
    hide(shown);
    let q = stays_so(n, rs, m, v);
    let c = page_count(v.pages.len() as int);
    lemma_inside(v.pages.len() as int, c);
    assert forall|img: Image, y: Seq<u8>| q(img) && 0 <= 1 + n + x < img.len() implies #[trigger] q(img.update(1 + n + x, y)) by {
        let j = img.update(1 + n + x, y);
        lemma_one_block(n, img, x, y);
        lemma_held_but(m, blocks_in(n, img), blocks_in(n, j), c, x);
        assert forall|p: int| 0 <= p < c && top(rs.skip(1), p) is None && v.settled[page_block(p)] implies blocks_in(n, j)[#[trigger] page_block(p)]
            == v.pages[page_block(p)] by {
            assert(page_block(p) != x);
            assert(blocks_in(n, img)[page_block(p)] == v.pages[page_block(p)]);
        }
    }
}

// --- the root ---

/// A root alone fits in any log.
proof fn lemma_root_fits(k: Flushes, cap: int)
    requires
        0 <= cap,
    ensures
        4108 <= k.load() * (cap + 2),
{
    assert(4108 <= k.load() * (cap + 2)) by (nonlinear_arith)
        requires
            3509 <= k.load(),
            0 <= cap,
    ;
}

/// The bytes of a root alone in the log.
pub proof fn lemma_root_bytes(rs: Records)
    requires
        rs.len() > 0,
        rs[0].len() == ROOT,
    ensures
        encode(rs).len() == 4108 + encode(rs.skip(1)).len(),
{
    assert(rs =~= rs.take(1) + rs.skip(1));
    lemma_encode_add(rs.take(1), rs.skip(1));
    reveal_with_fuel(encode, 2);
    assert(rs.take(1).drop_last() =~= Seq::empty());
}

fn root_exec(gen: u32, size: u64, top: &Vec<u8>) -> (r: Vec<u8>)
    requires
        top@.len() == PAGE,
    ensures
        r@ == root_of(gen, size, top@),
        r@.len() == ROOT,
        num4(r@.take(4)) == gen,
        root_size(r@) == size,
        root_top(r@) == top@,
{
    let mut r: Vec<u8> = Vec::with_capacity(ROOT);
    push_le32(&mut r, gen);
    push_le32(&mut r, (size % 0x1_0000_0000) as u32);
    push_le32(&mut r, (size / 0x1_0000_0000) as u32);
    r.extend_from_slice(top.as_slice());
    proof {
        assert(r@ =~= root_of(gen, size, top@));
        lemma_root_of(gen, size, top@);
    }
    r
}

/// The records in memory.
pub open spec fn recs_of(rs: Seq<Vec<u8>>) -> Records {
    rs.map_values(|x: Vec<u8>| x@)
}

// --- the store ---

/// The device `d` holds a file with room for `log` blocks of batches and with `pages` pages: its header, block 0, says how many blocks the two logs have, and all that is
/// left is for pages, but for the tables, four blocks in 512 (`page_count`, at most 2 TiB).
pub open spec fn sized(d: DiskState, log: int, pages: int) -> bool {
    exists|n: u64| #[trigger] headed(d.media, n) && log == cap_of(n as int) && pages == page_count(d.blocks() - 1 - n)
}

/// Not more pages than blocks.
pub proof fn lemma_no_more_pages(d: DiskState, log: int, pages: int)
    requires
        sized(d, log, pages),
    ensures
        pages <= d.blocks(),
{
    let n = choose|n: u64| #[trigger] headed(d.media, n) && log == cap_of(n as int) && pages == page_count(d.blocks() - 1 - n);
    let f = d.blocks() - 1 - n;
    if f >= 0 {
        assert(f / 512 * 508 + f % 512 <= f);
    } else {
        assert(f / 512 <= -1);
    }
}

pub struct Store<D: Disk> {
    duo: Duo<D>,
    tree: Tree,
}

impl<D: Disk> Store<D> {
    pub closed spec fn inv(&self) -> bool {
        &&& self.duo.inv()
        &&& !self.dead() ==> self.ready()
    }

    spec fn ready(&self) -> bool {
        let rs = self.duo.log()@.synced;
        &&& self.duo.log().settled()
        &&& rs.len() > 0
        &&& rs[0].len() == ROOT
        &&& root_size(rs[0]) == self.duo.dev().blocks()
        &&& root_top(rs[0]) == self.tree.top@
        &&& self.tree.inv(self.duo.file(), self.duo.faulty())
        &&& self.tree.n < usize::MAX
    }

    /// The device.
    pub closed spec fn dev(&self) -> DiskState {
        self.duo.dev()
    }

    pub closed spec fn dead(&self) -> bool {
        self.duo.dead()
    }

    /// The device may fail. The same over its whole life.
    pub open spec fn faulty(&self) -> bool {
        self.dev().faulty
    }

    /// Pages.
    pub closed spec fn count(&self) -> nat {
        self.tree.n as nat
    }

    /// How often a commit flushes: what the file was created with.
    pub closed spec fn flushes(&self) -> Flushes {
        self.duo.flushes()
    }

    /// The state of the trace from which on block 0 has said that (`Duo::since`).
    pub closed spec fn since(&self) -> nat {
        self.duo.since()
    }

    /// A crash now, or in any call since the file was made or opened, leaves a file with the same kind of log.
    pub proof fn lemma_kind(&self)
        requires
            self.inv(),
        ensures
            self.since() < self.dev().trace.len(),
            always(self.dev().trace, self.since() as int, self.flushes()),
    {
        self.duo.lemma_kind();
    }

    pub fn flushes_exec(&self) -> (k: Flushes)
        ensures
            k == self.flushes(),
    {
        self.duo.flushes_exec()
    }

    /// Blocks of the log for batches when there are none.
    pub closed spec fn cap(&self) -> int {
        cap_of(self.duo.n() as int)
    }

    /// The pages are all of the device but the log, twice, and the tables.
    pub proof fn lemma_count(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            sized(self.dev(), self.cap(), self.count() as int),
    {
        hide(rests);
        self.duo.lemma_quiet();
        assert(headed(self.dev().media, self.duo.n()));
    }

    /// Those not in use.
    pub closed spec fn room(&self) -> int {
        self.duo.log().room()
    }

    /// The batches in the log.
    pub closed spec fn synced(&self) -> Records {
        self.duo.log()@.synced.skip(1)
    }

    /// Those that wait for a `sync`.
    pub closed spec fn buffered(&self) -> Records {
        self.duo.log()@.buffered
    }

    /// The pages in the file.
    pub closed spec fn file(&self) -> PagesView {
        through(self.tree.maps(), self.duo.file(), self.tree.n as int)
    }

    /// The device, given back.
    pub fn into_dev(self) -> (r: D)
        ensures
            r@ == self.dev(),
            self.inv() ==> always(r@.trace, self.since() as int, self.flushes()),
    {
        self.duo.into_dev()
    }

    pub proof fn lemma_dev(&self)
        requires
            self.inv(),
        ensures
            self.dead() == self.dev().dead,
            self.dev().trace.len() > 0,
            self.dev().trace.last() == self.dev().media,
            2 <= self.cap() <= 1_002_000,
            self.file().pages.len() == self.count(),
    {
        hide(rests);
        self.duo.lemma_quiet();
    }

    /// What is in the file, page by page.
    pub proof fn lemma_file(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            self.file().pages.len() == self.count() < usize::MAX,
            self.file().settled.len() == self.count(),
            self.file().gives.len() == self.count(),
            forall|p: int| 0 <= p < self.count() ==> #[trigger] self.file().gives[p].contains(self.file().pages[p]),
            forall|p: int| 0 <= p < self.count() && self.file().pages[p] is Some ==> forall|v: Option<Seq<u8>>| #[trigger]
                self.file().gives[p].contains(v) ==> v == self.file().pages[p],
            self.dev().media.some_image(),
    {
        hide(rests);
        let v = self.duo.file();
        let m = self.tree.maps();
        let n = self.tree.n as int;
        self.duo.lemma_quiet();
        lemma_inside(v.pages.len() as int, n);
        assert forall|p: int| 0 <= p < n implies #[trigger] self.file().gives[p].contains(self.file().pages[p]) by {
            let b = page_block(p);
            assert(0 <= page_block(p) < v.pages.len());
            assert(v.gives[b].contains(v.pages[b]));
        }
        assert forall|p: int, x: Option<Seq<u8>>| 0 <= p < n && self.file().pages[p] is Some && #[trigger] self.file().gives[p].contains(x) implies x
            == self.file().pages[p] by {
            let b = page_block(p);
            assert(0 <= page_block(p) < v.pages.len());
            let y = choose|y: Option<Seq<u8>>| #[trigger] v.gives[b].contains(y) && page_in(y, m.page_ver(p), m.tail(p)) == x;
            assert(y == v.pages[b]);
        }
    }

    /// Between two calls a crash loses the batches that wait and nothing else.
    pub proof fn lemma_quiet(&self)
        requires
            self.inv(),
            !self.dead(),
            covers(self.file(), self.synced()),
            whole(redo(self.file().pages, self.synced())),
        ensures
            ({
                let s = trim(redo(self.file().pages, self.synced()));
                forall|img: Image| #[trigger] self.dev().media.crash_image(img) ==> only(s, s)(img)
            }),
    {
        hide(rests);
        let s = trim(redo(self.file().pages, self.synced()));
        self.duo.lemma_quiet();
        let rs = self.duo.log()@.synced;
        assert forall|img: Image| #[trigger] self.dev().media.crash_image(img) implies only(s, s)(img) by {
            assert(both(self.duo.n(), rs, rs, self.duo.file(), -1)(img));
            self.lemma_now(rs, img);
            lemma_stays_only(self.duo.n(), rs, self.tree.maps(), self.duo.file(), img);
        }
    }

    /// The block of the device whose flag let in the last batches.
    pub closed spec fn hinge(&self) -> int {
        1 + self.duo.log().hinge()
    }

    /// `x` differs from what the log has there at most in the flag.
    pub closed spec fn unflagged(&self, x: Seq<u8>) -> bool {
        self.duo.log().unflagged(x)
    }

    /// If the drive lost that write, recovery does not take the log to end before it: it finds the same as if it had not. **Only with two flushes a commit.** With one the log ends
    /// before a batch whose write was lost, that batch and those after it are gone, and nobody notices.
    pub proof fn lemma_lost(&self, img: Image, x: Seq<u8>)
        requires
            self.flushes() is Two,
            self.inv(),
            !self.dead(),
            covers(self.file(), self.synced()),
            whole(redo(self.file().pages, self.synced())),
            self.dev().media.crash_image(img),
            self.unflagged(x),
        ensures
            0 < self.hinge() < img.len(),
            ({
                let s = trim(redo(self.file().pages, self.synced()));
                only(s, s)(img.update(self.hinge(), x))
            }),
    {
        hide(rests);
        self.duo.lemma_quiet();
        self.duo.lemma_lost(img, x);
        let rs = self.duo.log()@.synced;
        let j = img.update(self.hinge(), x);
        self.lemma_now(rs, j);
        lemma_stays_only(self.duo.n(), rs, self.tree.maps(), self.duo.file(), j);
    }

    /// An image that may be what is in the file with `rs` in the log.
    proof fn lemma_now(&self, rs: Records, img: Image)
        requires
            self.inv(),
            !self.dead(),
            both(self.duo.n(), rs, rs, self.duo.file(), -1)(img),
            img.len() == self.dev().media.may.len(),
            rs.len() > 0,
            rs[0] == self.duo.log()@.synced[0],
        ensures
            stays_so(self.duo.n(), rs, self.tree.maps(), self.duo.file())(img),
    {
        self.duo.lemma_quiet();
        lemma_both_stays(self.duo.n(), rs, rs, self.tree.maps(), self.duo.file(), img);
    }

    /// The batches fit in the log.
    pub proof fn lemma_size(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            encode(self.synced() + self.buffered()).len() <= self.flushes().load() * (self.cap() + 2) - 4108,
    {
        self.duo.lemma_size();
        let (a, b) = (self.duo.log()@.synced, self.duo.log()@.buffered);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        lemma_root_bytes(a + b);
        self.duo.lemma_quiet();
    }

    // --- calls ---

    /// Pages.
    pub fn len(&self) -> (n: u64)
        ensures
            n == self.count(),
    {
        self.tree.n
    }

    /// Blocks for batches in the empty log.
    pub fn cap_exec(&self) -> (n: u64)
        requires
            self.inv(),
        ensures
            n == self.cap(),
    {
        proof {
            self.duo.lemma_quiet();
        }
        let h = self.duo.log_len() / 2;
        h - h / 1361 - 5
    }

    pub fn read(&self, p: u64) -> (r: Result<Vec<u8>, Damage>)
        requires
            self.inv(),
            !self.dead(),
            p < self.count(),
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.file().pages[p as int] matches Some(x) ==> d@ == x),
            r matches Ok(d) ==> self.faulty() || self.file().gives[p as int].contains(Some(d@)),
            r is Err ==> self.faulty() || self.file().pages[p as int] is None,
            r is Err ==> self.faulty() || self.file().gives[p as int].contains(None),
            r matches Err(e) ==> e.place.is_of(p),
    {
        self.tree.read(&self.duo, p)
    }

    pub fn free(&self) -> (r: u64)
        requires
            self.inv(),
            !self.dead(),
        ensures
            r == self.room(),
    {
        self.duo.free()
    }

    /// Reads the table of page `p` from the device.
    pub fn probe(&self, p: u64) -> (r: Result<(), PageError>)
        requires
            self.inv(),
            !self.dead(),
            p < self.count(),
        ensures
            r is Err ==> self.faulty(),
    {
        self.tree.probe(&self.duo, p / LOW)
    }

    /// Bytes that wait for a `sync`.
    pub fn waiting(&self) -> (r: usize)
        requires
            self.inv(),
            !self.dead(),
        ensures
            r == encode(self.buffered()).len(),
    {
        self.duo.waiting()
    }

    pub fn idle(&self) -> (r: bool)
        requires
            self.inv(),
            !self.dead(),
        ensures
            r == (self.buffered().len() == 0),
    {
        self.duo.idle()
    }

    /// Bytes `n` of one more batch fit with those that wait.
    pub open spec fn fits(&self, n: nat) -> bool {
        &&& n <= u32::MAX
        &&& encode(self.buffered()).len() + 4 + n + self.flushes().load() <= usize::MAX
        &&& self.flushes().blocks(encode(self.buffered()).len() + 4 + n) <= self.room()
    }

    /// Adds a batch to those that wait. Nothing reaches the device.
    pub fn append(&mut self, rec: &[u8]) -> (r: Result<(), WalError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            !final(self).dead(),
            final(self).dev() == old(self).dev(),
            final(self).same(old(self)),
            final(self).file() == old(self).file(),
            final(self).room() == old(self).room(),
            final(self).synced() == old(self).synced(),
            r is Ok ==> final(self).buffered() == old(self).buffered().push(rec@),
            r is Ok ==> old(self).flushes().blocks(encode(final(self).buffered()).len()) <= old(self).room(),
            r is Err ==> final(self).buffered() == old(self).buffered(),
            r matches Err(e) ==> e is Full && !old(self).fits(rec@.len()),
    {
        self.duo.append(rec)
    }

    /// What no call changes.
    pub open spec fn same(&self, o: &Self) -> bool {
        &&& self.count() == o.count()
        &&& self.cap() == o.cap()
        &&& self.flushes() == o.flushes()
        &&& self.since() == o.since()
        &&& self.faulty() == o.faulty()
    }

    /// `lows` is all that a checkpoint of the pages `over` must have read.
    pub closed spec fn ready_for(&self, over: Map<u64, Seq<u8>>, lows: Map<u64, Seq<u8>>) -> bool {
        gathered(self.tree.maps(), self.tree.n as int, over, lows)
    }

    /// Reads what a checkpoint of the pages `over` needs. The checkpoint itself reads nothing, so a read that fails does no harm.
    pub fn gather(&self, over: &Pages) -> (r: Result<Table, Damage>)
        requires
            self.inv(),
            !self.dead(),
            over.inv(),
            paged(over@, self.count()),
        ensures
            r is Err ==> self.faulty(),
            r matches Ok(lows) ==> lows.inv() && self.ready_for(over@, lows@),
    {
        gather(&self.duo, &self.tree, over)
    }

    /// `b` is this store after a `sync` that did or did not work.
    pub open spec fn flushed(&self, b: &Self, ok: bool) -> bool {
        &&& b.inv()
        &&& b.dead() == !ok
        &&& b.same(self)
        &&& !ok ==> self.faulty()
        &&& calls(self.dev(), b.dev()) <= self.flushes().blocks(encode(self.buffered()).len()) + self.flushes().ends()
        &&& steps(self.dev(), b.dev(), any())
        &&& ok ==> b.synced() == self.synced() + self.buffered()
        &&& ok ==> b.buffered().len() == 0
        &&& forall|o: Map<u64, Seq<u8>>, l: Map<u64, Seq<u8>>| self.ready_for(o, l) ==> #[trigger] b.ready_for(o, l)
        &&& ok && self.buffered().len() > 0 ==> b.room() == self.room() - self.flushes().blocks(encode(self.buffered()).len())
        &&& ok ==> b.file().pages == self.file().pages && b.file().gives == self.file().gives
        &&& ok ==> b.file().settled.len() == self.file().settled.len() && forall|p: int|
            0 <= p < self.count() && self.file().settled[p] ==> #[trigger] b.file().settled[p]
        &&& ({
            let (v, x, y) = (self.file(), self.synced(), self.synced() + self.buffered());
            covers(v, x) && covers(v, y) && whole(redo(v.pages, x)) && whole(redo(v.pages, y)) ==> steps(
                self.dev(),
                b.dev(),
                only(trim(redo(v.pages, x)), trim(redo(v.pages, y))),
            )
        })
    }

    /// Makes the batches that wait durable, all at once.
    pub fn sync(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            old(self).flushed(final(self), r is Ok),
    {
        hide(rests);
        let ghost o = *self;
        let r = self.duo.sync();
        proof {
            Self::lemma_synced(&o, self);
            o.duo.lemma_quiet();
            self.duo.lemma_quiet();
            let (a, b) = (o.duo.log()@.synced, o.duo.log()@.buffered);
            assert((a + b).skip(1) =~= a.skip(1) + b);
            lemma_steps_weaken(o.dev(), self.dev(), both(o.duo.n(), a, a + b, o.duo.file(), -1), any());
            if r is Ok {
                let n = self.tree.n as int;
                let m = self.tree.maps();
                lemma_inside(o.duo.count() as int, n);
                lemma_rests(m, o.duo.file(), self.duo.file(), n, |b: int| false);
                assert(self.file().settled.len() == n);
                assert forall|p: int| 0 <= p < n && o.file().settled[p] implies #[trigger] self.file().settled[p] by {
                    assert(0 <= page_block(p) < o.duo.count());
                }
            }
        }
        r
    }

    proof fn lemma_synced(o: &Self, s: &Self)
        requires
            o.inv(),
            !o.dead(),
            ({
                let (a, b) = (o.duo.log()@.synced, o.duo.log()@.buffered);
                steps(o.dev(), s.dev(), both(o.duo.n(), a, a + b, o.duo.file(), -1))
            }),
        ensures
            ({
                let (v, a, b) = (o.file(), o.synced(), o.synced() + o.buffered());
                covers(v, a) && covers(v, b) && whole(redo(v.pages, a)) && whole(redo(v.pages, b)) ==> steps(
                    o.dev(),
                    s.dev(),
                    only(trim(redo(v.pages, a)), trim(redo(v.pages, b))),
                )
            }),
    {
        hide(rests);
        let (v, a, b) = (o.file(), o.synced(), o.synced() + o.buffered());
        let (ra, bf) = (o.duo.log()@.synced, o.duo.log()@.buffered);
        let rb = ra + bf;
        assert(rb.skip(1) =~= b);
        o.duo.lemma_quiet();
        if covers(v, a) && covers(v, b) && whole(redo(v.pages, a)) && whole(redo(v.pages, b)) {
            let n = o.duo.n();
            let m = o.tree.maps();
            let f = o.duo.file();
            let (x, y) = (trim(redo(v.pages, a)), trim(redo(v.pages, b)));
            let p = both(n, ra, rb, f, -1);
            let q = only(x, y);
            assert forall|img: Image| #[trigger] p(img) implies q(img) by {
                o.lemma_either(ra, rb, img);
            }
            lemma_steps_weaken(o.dev(), s.dev(), p, q);
        }
    }

    /// The log reads as `a` or as `b`, both with this root.
    proof fn lemma_either(&self, a: Records, b: Records, img: Image)
        requires
            self.inv(),
            !self.dead(),
            a.len() > 0,
            b.len() > 0,
            a[0] == self.duo.log()@.synced[0],
            b[0] == a[0],
            both(self.duo.n(), a, b, self.duo.file(), -1)(img),
            img.len() == self.dev().blocks(),
            covers(self.file(), a.skip(1)),
            covers(self.file(), b.skip(1)),
            whole(redo(self.file().pages, a.skip(1))),
            whole(redo(self.file().pages, b.skip(1))),
        ensures
            only(trim(redo(self.file().pages, a.skip(1))), trim(redo(self.file().pages, b.skip(1))))(img),
    {
        let n = self.duo.n();
        let m = self.tree.maps();
        let f = self.duo.file();
        self.duo.lemma_quiet();
        lemma_both_stays(n, b, a, m, f, img);
        let r = blocks_in(n, img);
        let v = self.file();
        let ok = |u: Pgs| u == trim(redo(v.pages, a.skip(1))) || u == trim(redo(v.pages, b.skip(1)));
        assert forall|q: Records| #[trigger] log_reads(n, img, q) implies exists|m: Maps| #[trigger]
            rooted(q, m, r, n as int, img.len() as int) && ok(shown(m, r, q, n)) by {
            assert(q == a || q == b);
            lemma_shown(m, f, r, q, n);
            assert(rooted(q, m, r, n as int, img.len() as int) && ok(shown(m, r, q, n)));
        }
        lemma_each(img, n, ok);
    }

    /// `b` is this store after a `checkpoint` of `held` pages that did or did not work.
    pub open spec fn emptied(&self, b: &Self, held: nat, ok: bool) -> bool {
        &&& b.inv()
        &&& b.dead() == !ok
        &&& b.same(self)
        &&& !ok ==> self.faulty()
        &&& calls(self.dev(), b.dev()) <= checkpoint_calls(held, self.cap() as nat)
        &&& steps(self.dev(), b.dev(), any())
        &&& ({
            let s = redo(self.file().pages, self.synced());
            &&& whole(s) ==> steps(self.dev(), b.dev(), only(trim(s), trim(s)))
            &&& ok ==> {
                &&& b.synced().len() == 0
                &&& b.buffered().len() == 0
                &&& b.room() == b.cap()
                &&& b.file().pages == s
                &&& covers(b.file(), b.synced())
                &&& forall|p: int| 0 <= p < s.len() && s[p] is None ==> #[trigger] b.file().gives[p] == self.file().gives[p]
            }
        })
    }

    /// Writes the pages of the log, `over`, where they belong, and empties the log.
    pub fn checkpoint(&mut self, over: &Pages, lows: Table) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            lows.inv(),
            old(self).ready_for(over@, lows@),
            !old(self).dead(),
            old(self).buffered().len() == 0,
            over.inv(),
            paged(over@, old(self).count()),
            forall|b: int| 0 <= b < old(self).count() ==> #[trigger] at(over@, b) == top(old(self).synced(), b),
            covers(old(self).file(), old(self).synced()),
        ensures
            old(self).emptied(final(self), over@.len(), r is Ok),
    {
        hide(rests);
        hide(stays_so);
        let ghost o = *self;
        let ghost (k, n, m, f0) = (self.duo.n(), self.tree.n as int, self.tree.maps(), self.duo.file());
        let ghost rs = self.duo.log()@.synced;
        let ghost q = stays_so(k, rs, m, f0);
        let ghost d0 = self.duo.dev();
        let gen = next_exec(self.duo.gen_exec());
        proof {
            o.duo.lemma_quiet();
            lemma_steps_refl(d0, q);
            assert(rs + self.duo.log()@.buffered =~= rs);
            assert forall|img: Image| #[trigger] d0.media.crash_image(img) implies q(img) by {
                assert(both(k, rs, rs, f0, -1)(img));
                o.lemma_now(rs, img);
            }
            lemma_root_pages(rs, d0.blocks(), k, f0);
            assert forall|p: u64| #[trigger] over@.contains_key(p) implies p < n && top(rs.skip(1), p as int) is Some by {
                assert(at(over@, p as int) == top(rs.skip(1), p as int));
            }
            lemma_stays_open(k, rs, m, f0, over@);
        }
        let (d, ws) = match prepare(&mut self.duo, &self.tree, over, lows, gen, Ghost(d0), Ghost(q)) {
            Ok(x) => x,
            Err(_) => {
                proof {
                    Self::lemma_prepared(&o, self.duo.dev());
                }
                return Err(IoError);
            },
        };
        let ghost o1 = *self;
        let ghost s = redo(o.file().pages, rs.skip(1));
        proof {
            Self::lemma_prepared(&o, self.duo.dev());
            self.duo.lemma_quiet();
            lemma_moved(m, d.m@, f0, self.duo.file(), n, over@, rs.skip(1), gen);
        }
        let r = self.put_root(d, ws, gen, Ghost(s));
        proof {
            let (d1, d2) = (o1.dev(), self.dev());
            lemma_steps_trans(d0, d1, d2, any());
            if whole(s) {
                lemma_steps_trans(d0, d1, d2, only(trim(s), trim(s)));
            }
        }
        r
    }

    /// The tables are the root's, or the draft's in the file already, and either way the pages with the log are `s`.
    spec fn drafts(&self, m1: Maps, s: Pgs) -> bool {
        let n = self.tree.n as int;
        let m = self.tree.maps();
        let f = self.duo.file();
        let rs = self.duo.log()@.synced;
        &&& self.duo.inv()
        &&& !self.dead()
        &&& self.duo.log().settled()
        &&& self.duo.log()@.buffered.len() == 0
        &&& rs.len() > 0
        &&& rs[0].len() == ROOT
        &&& root_size(rs[0]) == self.duo.dev().blocks()
        &&& root_top(rs[0]) == self.tree.top@
        &&& n == page_count(f.pages.len() as int) < usize::MAX
        &&& self.tree.cache.clean() == clean_lows(self.tree.lows@, self.duo.faulty())
        &&& rests(m, f, n)
        &&& rests(m1, f, n)
        &&& redo(through(m, f, n).pages, rs.skip(1)) == s
        &&& through(m1, f, n).pages == s
        &&& covers(through(m, f, n), rs.skip(1))
        &&& covers(through(m1, f, n), Seq::empty())
    }

    /// Makes the tables of `d` count, and empties the log.
    fn put_root(&mut self, d: Draft, ws: Vec<(u64, Vec<u8>)>, gen: u32, Ghost(s): Ghost<Pgs>) -> (r: Result<(), IoError>)
        requires
            old(self).drafts(d.m@, s),
            gen == next(old(self).duo.log().gen()),
            d.of(old(self).tree.maps(), old(self).tree.n as int),
            forall|t: int| 0 <= t < low_count(old(self).tree.n as int) && !listed(ws@, t) ==> #[trigger] d.m@.lows[t] == old(self).tree.lows@[t],
        ensures
            final(self).inv(),
            final(self).dead() == (r is Err),
            final(self).same(old(self)),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) <= 10 + (old(self).cap() + 5) / 1360,
            steps(old(self).dev(), final(self).dev(), any()),
            whole(s) ==> steps(old(self).dev(), final(self).dev(), only(trim(s), trim(s))),
            r is Ok ==> {
                &&& final(self).synced().len() == 0
                &&& final(self).buffered().len() == 0
                &&& final(self).room() == final(self).cap()
                &&& final(self).file().pages == s
                &&& covers(final(self).file(), final(self).synced())
                &&& final(self).file().gives == through(d.m@, old(self).duo.file(), old(self).tree.n as int).gives
            },
    {
        let ghost o1 = *self;
        let ghost (k, n, m, f1) = (self.duo.n(), self.tree.n as int, self.tree.maps(), self.duo.file());
        let ghost rs = self.duo.log()@.synced;
        let ghost m1 = d.m@;
        let blocks = self.duo.blocks_exec();
        proof {
            self.duo.lemma_quiet();
            lemma_sized(m1, f1.pages, n);
        }
        let root = root_exec(gen, blocks, &d.top);
        let mut recs: Vec<Vec<u8>> = Vec::with_capacity(1);
        recs.push(root);
        let ghost new = recs_of(recs@);
        proof {
            assert(new =~= seq![root@]);
            assert(new.skip(1) =~= Seq::empty());
            lemma_root_bytes(new);
            assert(encode(Seq::<Seq<u8>>::empty()).len() == 0);
            lemma_root_fits(self.duo.flushes(), cap_of(k as int));
        }
        let r = self.duo.turn(&recs);
        proof {
            let d1 = o1.dev();
            self.duo.lemma_quiet();
            if whole(s) {
                let p = both(k, new, rs, f1, -1);
                let w = only(trim(s), trim(s));
                assert(redo(through(m1, f1, n).pages, new.skip(1)) =~= s);
                assert forall|img: Image| #[trigger] p(img) implies w(img) by {
                    lemma_turn_image(k, new, rs, m1, m, f1, n, s, img);
                }
                lemma_steps_weaken(d1, self.duo.dev(), p, w);
            }
            let h = k as int / 2;
            let c = o1.cap();
            assert(h / 1361 <= (c + 5) / 1360);
        }
        r?;
        self.tree.adopt(d, &ws, Ghost(self.duo.dev().faulty));
        proof {
            let f2 = self.duo.file();
            lemma_rests(m1, f1, f2, n, |b: int| false);
            assert(self.duo.log()@.synced.skip(1) =~= Seq::empty());
            lemma_settled_through(m1, f1, f2, n);
        }
        Ok(())
    }

    /// A file in which no page was ever written, with a log of kind `how` on `k` blocks. Nothing is promised about a crash before it returns.
    pub fn create(dev: D, k: u64, what: Content, how: Flushes) -> (r: Result<Self, WalError>)
        requires
            dev@.ready(),
            log_ok(k as int),
            k < dev@.blocks() <= usize::MAX,
        ensures
            r matches Ok(d) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.synced().len() == 0
                &&& d.buffered().len() == 0
                &&& d.count() == page_count(dev@.blocks() - 1 - k)
                &&& d.cap() == cap_of(k as int)
                &&& d.flushes() == how
                &&& d.room() == d.cap()
                &&& d.faulty() == dev@.faulty
                &&& forall|p: int| 0 <= p < d.count() ==> #[trigger] d.file().pages[p] is None
                &&& steps(dev@, d.dev(), any())
            },
            r is Err ==> dev@.faulty,
    {
        let ghost d0 = dev@;
        let mut duo = Duo::create(dev, k, what, how)?;
        let blocks = duo.blocks_exec();
        let n = page_count_exec(duo.len());
        let tree = Tree::none(n, Ghost(duo.faulty()));
        let root = root_exec(next_exec(duo.gen_exec()), blocks, &tree.top);
        let mut recs: Vec<Vec<u8>> = Vec::with_capacity(1);
        recs.push(root);
        let ghost d1 = duo.dev();
        let ghost new = recs_of(recs@);
        proof {
            duo.lemma_quiet();
            lemma_blank();
            assert(new =~= seq![root@]);
            assert(new.skip(1) =~= Seq::empty());
            lemma_root_bytes(new);
            assert(encode(Seq::<Seq<u8>>::empty()).len() == 0);
            lemma_root_fits(how, cap_of(k as int));
        }
        let r = duo.turn(&recs);
        if r.is_err() {
            return Err(WalError::Io);
        }
        proof {
            duo.lemma_quiet();
            lemma_steps_trans(d0, d1, duo.dev(), any());
            lemma_none_rests(tree, duo.file(), n as int);
            assert(duo.log()@.synced.skip(1) =~= Seq::empty());
        }
        Ok(Store { duo, tree })
    }

    /// Opens a file, whatever is on the device; also the batches in its log. Every table is read once and written anew,
    /// unless it is `known` that recovery is sure and the device is as large as it was: then they stay. If recovery is
    /// sure to succeed, or the device does not fail, what is found is what the crash could leave; and in the first case a
    /// crash meanwhile, or after this failed, has no outcome that one before could not. It is refused if a table is not the one the root
    /// leads to, or if the device is smaller than it was.
    pub fn open(dev: D, known: bool) -> (r: Result<(Self, Vec<Vec<u8>>), (Refused, D)>)
        requires
            dev@.ready(),
            dev@.blocks() <= usize::MAX,
            known ==> file_sure(dev@.media),
        ensures
            r matches Ok((d, bs)) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.synced() == recs_of(bs@)
                &&& d.buffered().len() == 0
                &&& d.faulty() == dev@.faulty
                &&& covers(d.file(), d.synced())
                &&& steps(dev@, d.dev(), any())
                &&& 2 <= d.cap() < dev@.blocks()
                &&& d.flushes() is One ==> may_be_one(dev@)
                &&& kind_found(dev@, file_sure(dev@.media), d.flushes(), d.since())
                &&& calls(dev@, d.dev()) <= open_calls(d.flushes(), d.cap(), dev@.blocks() as int)
                &&& file_sure(dev@.media) || !dev@.faulty ==> forall|t: Pgs| #[trigger]
                    picks(d.file(), t) ==> after_crash(dev@.media, Some(trim(redo(t, d.synced()))))
                &&& file_sure(dev@.media) ==> steps(dev@, d.dev(), tame(dev@.media))
            },
            r matches Err((e, d)) ==> {
                &&& steps(dev@, d@, any())
                &&& gave_up(dev@, d@)
                &&& fair(e, dev@)
                &&& file_sure(dev@.media) ==> steps(dev@, d@, tame(dev@.media)) && kind_kept(dev@, d@)
                &&& dev@.faulty || !file_sure(dev@.media)
            },
    {
        hide(tame);
        hide(begun);
        hide(picks);
        hide(file_sure);
        hide(may_be_one);
        hide(fair);
        hide(gave_up);
        hide(steps);
        hide(after_crash);
        hide(covers);
        hide(rooted_calls);
        hide(open_calls);
        hide(log_ok);
        hide(redo);
        hide(trim);
        hide(encode);
        let ghost d0 = dev@;
        let (duo, recs) = Self::log_open(dev)?;
        let ghost (o, k) = (duo.dev(), duo.flushes());
        proof {
            lemma_open_calls(k, duo.n() as int, d0.blocks() as int);
            assert(d0.media.may.len() == d0.blocks());
        }
        let r = Self::rooted_open(duo, recs, known, Ghost(d0));
        proof {
            if let Err((_, ref d)) = r {
                lemma_gave_up_at(k, d0, d@, cap_of(duo.n() as int));
                if file_sure(d0.media) {
                    lemma_found_kept(d0, d@, k, duo.since());
                }
            }
        }
        r
    }

    /// The first half of `open`: the log.
    fn log_open(dev: D) -> (r: Result<(Duo<D>, Vec<Vec<u8>>), (Refused, D)>)
        requires
            dev@.ready(),
            dev@.blocks() <= usize::MAX,
        ensures
            r matches Ok((duo, recs)) ==> {
                &&& begun(duo, dev@.media, file_sure(dev@.media) || !dev@.faulty)
                &&& duo.faulty() == dev@.faulty
                &&& duo.log()@.synced == recs_of(recs@)
                &&& duo.log()@.buffered.len() == 0
                &&& duo.log().sure() || !file_sure(dev@.media)
                &&& encode(duo.log()@.synced).len() <= duo.flushes().load() * (cap_of(duo.n() as int) + 2)
                &&& steps(dev@, duo.dev(), any())
                &&& file_sure(dev@.media) ==> steps(dev@, duo.dev(), tame(dev@.media))
                &&& calls(dev@, duo.dev()) <= 3 + duo.flushes().opening(duo.n() as nat)
                &&& log_ok(duo.n() as int)
                &&& 1 + duo.n() + duo.count() == dev@.blocks()
                &&& duo.flushes() is One ==> may_be_one(dev@)
                &&& kind_found(dev@, file_sure(dev@.media), duo.flushes(), duo.since())
            },
            r matches Err((e, d)) ==> {
                &&& steps(dev@, d@, any())
                &&& gave_up(dev@, d@)
                &&& fair(e, dev@)
                &&& file_sure(dev@.media) ==> steps(dev@, d@, tame(dev@.media)) && kind_kept(dev@, d@)
                &&& dev@.faulty || !file_sure(dev@.media)
            },
    {
        hide(tame);
        hide(opens);
        hide(found);
        hide(picks);
        let ghost d0 = dev@;
        let ghost m0 = d0.media;
        proof {
            if file_sure(m0) {
                lemma_file_sure(m0);
            }
        }
        match Duo::open(dev) {
            Ok((duo, recs)) => {
                proof {
                    duo.lemma_quiet();
                    if file_sure(m0) {
                        lemma_opens_steps(m0, d0, duo.dev());
                    }
                }
                Ok((duo, recs))
            },
            Err((e, dev)) => {
                proof {
                    lemma_gave_up_log(d0, dev@);
                    if file_sure(m0) {
                        lemma_opens_steps(m0, d0, dev@);
                    }
                }
                Err((e, dev))
            },
        }
    }

    /// The first turn of `open`: the records that were found, the root with the generation that follows.
    fn root_again(duo: &mut Duo<D>, recs: &mut Vec<Vec<u8>>, was: &Tree, size: u64, Ghost(d0): Ghost<DiskState>, Ghost(mr): Ghost<Pgs>) -> (r: Result<(), IoError>)
        requires
            begun(*old(duo), d0.media, file_sure(d0.media) || !d0.faulty),
            old(duo).faulty() == d0.faulty,
            old(duo).log()@.synced == recs_of(old(recs)@),
            old(duo).log().sure() || !file_sure(d0.media),
            encode(old(duo).log()@.synced).len() <= old(duo).flushes().load() * (cap_of(old(duo).n() as int) + 2),
            steps(d0, old(duo).dev(), any()),
            file_sure(d0.media) ==> steps(d0, old(duo).dev(), tame(d0.media)),
            old(recs)@[0]@.len() == ROOT,
            root_size(old(recs)@[0]@) == size,
            root_top(old(recs)@[0]@) == was.top@,
            1 + old(duo).n() <= size <= old(duo).dev().blocks(),
            root_pages(old(recs)@[0]@, old(duo).n() as int) == was.n,
            was.top@.len() == PAGE,
            was.mids@.len() == mid_count(was.n as int),
            as_read(old(duo).file(), mr, old(duo).faulty()),
            forall|s: int| 0 <= s < mid_count(was.n as int) ==> #[trigger] mid_at(mr, was.top@, s, was.mids@[s]@),
        ensures
            final(duo).inv(),
            final(duo).dead() == (r is Err),
            final(duo).faulty() == d0.faulty,
            final(duo).n() == old(duo).n(),
            final(duo).count() == old(duo).count(),
            final(duo).flushes() == old(duo).flushes(),
            final(duo).since() == old(duo).since(),
            r is Err ==> d0.faulty,
            r is Ok ==> retakes(*old(duo), *final(duo), recs_of(final(recs)@), *was, mr),
            root_size(recs_of(final(recs)@)[0]) == size,
            encode(recs_of(final(recs)@)).len() <= old(duo).flushes().load() * (cap_of(old(duo).n() as int) + 2),
            calls(old(duo).dev(), final(duo).dev()) <= log_calls(old(duo).n() as int),
            steps(d0, final(duo).dev(), any()),
            steps(old(duo).dev(), final(duo).dev(), any()),
            file_sure(d0.media) ==> steps(d0, final(duo).dev(), tame(d0.media)) && steps(
                old(duo).dev(),
                final(duo).dev(),
                turned(old(duo).n(), old(duo).dev().media, recs_of(final(recs)@)),
            ),
    {
        hide(tame);
        hide(found);
        hide(picks);
        hide(begun);
        hide(turned);
        hide(rests);
        hide(file_sure);
        hide(encode);
        hide(log_calls);
        let ghost m0 = d0.media;
        let ghost sure = file_sure(m0);
        let ghost o = *duo;
        let ghost rs = o.log()@.synced;
        proof {
            lemma_begun(o, m0, sure || !d0.faulty);
            o.lemma_quiet();
        }
        assert(rs[0] == recs@[0]@);
        let g1 = next_exec(duo.gen_exec());
        let root = root_exec(g1, size, &was.top);
        recs.set(0, root);
        let ghost rs1 = recs_of(recs@);
        proof {
            assert(rs1.skip(1) =~= rs.skip(1));
            lemma_root_bytes(rs);
            lemma_root_bytes(rs1);
            lemma_log_calls(o.flushes(), o.n() as int, encode(rs1).len());
        }
        let r = duo.turn(recs);
        proof {
            duo.lemma_quiet();
            lemma_steps_trans(d0, o.dev(), duo.dev(), any());
            if sure {
                lemma_first_steps(o, m0, rs1, d0, duo.dev());
            }
        }
        r
    }

    /// The rest of `open`, once there is a log.
    fn rooted_open(duo: Duo<D>, recs: Vec<Vec<u8>>, known: bool, Ghost(d0): Ghost<DiskState>) -> (r: Result<(Self, Vec<Vec<u8>>), (Refused, D)>)
        requires
            known ==> file_sure(d0.media),
            d0.media.may.len() <= usize::MAX,
            begun(duo, d0.media, file_sure(d0.media) || !d0.faulty),
            duo.faulty() == d0.faulty,
            duo.log()@.synced == recs_of(recs@),
            duo.log()@.buffered.len() == 0,
            duo.log().sure() || !file_sure(d0.media),
            encode(duo.log()@.synced).len() <= duo.flushes().load() * (cap_of(duo.n() as int) + 2),
            steps(d0, duo.dev(), any()),
            file_sure(d0.media) ==> steps(d0, duo.dev(), tame(d0.media)),
        ensures
            r matches Ok((d, bs)) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.synced() == recs_of(bs@)
                &&& d.buffered().len() == 0
                &&& d.faulty() == d0.faulty
                &&& covers(d.file(), d.synced())
                &&& steps(d0, d.dev(), any())
                &&& d.duo.n() == duo.n()
                &&& d.flushes() == duo.flushes()
                &&& d.since() == duo.since()
                &&& calls(duo.dev(), d.dev()) <= rooted_calls(duo.n() as int, duo.count() as int)
                &&& file_sure(d0.media) || !d0.faulty ==> forall|t: Pgs| #[trigger]
                    picks(d.file(), t) ==> after_crash(d0.media, Some(trim(redo(t, d.synced()))))
                &&& file_sure(d0.media) ==> steps(d0, d.dev(), tame(d0.media))
            },
            r matches Err((e, d)) ==> {
                &&& steps(d0, d@, any())
                &&& always(d@.trace, duo.since() as int, duo.flushes())
                &&& calls(duo.dev(), d@) <= rooted_calls(duo.n() as int, duo.count() as int)
                &&& file_sure(d0.media) ==> steps(d0, d@, tame(d0.media))
                &&& fair(e, d0)
                &&& d0.faulty || !file_sure(d0.media)
            },
    {
        hide(tame);
        hide(opens);
        hide(found);
        hide(picks);
        hide(fair);
        hide(begun);
        hide(after_crash);
        hide(covers);
        hide(turned);
        hide(rests);
        hide(file_sure);
        hide(encode);
        hide(rooted_calls);
        hide(log_calls);
        let ghost m0 = d0.media;
        let ghost sure = file_sure(m0);
        let ghost trust = sure || !d0.faulty;
        let ghost o = duo;
        let ghost k = duo.n();
        let ghost rs = duo.log()@.synced;
        let mut duo = duo;
        let mut recs = recs;
        let ghost a0 = arbitrary::<Maps>();
        proof {
            lemma_begun(o, m0, trust);
            if sure {
                a0 = lemma_tables_there(o, m0);
            }
        }
        let blocks = duo.blocks_exec();
        assert(rs[0] == recs@[0]@);
        proof {
            o.lemma_quiet();
            assert(0 <= page_count(o.count() as int));
            lemma_rooted_calls(k as int, o.count() as int, 0);
        }
        let (size, top) = match read_root(&recs[0], duo.log_len(), blocks) {
            Ok(x) => x,
            Err(size) => {
                return Err((wrong_size(size, blocks), duo.into_dev()));
            },
        };
        let n0 = page_count_exec(size - 1 - duo.log_len());
        let n = page_count_exec(duo.len());
        proof {
            lemma_more_room(size - 1 - k, o.count() as int);
        }
        let ghost all = seq![top@];
        let (was, Ghost(mr)) = match Tree::load(&duo, n0, top) {
            Ok(x) => x,
            Err(e) => {
                proof {
                    if sure {
                        lemma_not_lost(o, a0, n0 as int);
                    }
                }
                return Err((untold(e), duo.into_dev()));
            },
        };
        proof {
            assert(rs[0].len() == ROOT && root_top(rs[0]) == was.top@ && root_size(rs[0]) == size);
        }
        // the log, in a definite form
        if Self::root_again(&mut duo, &mut recs, &was, size, Ghost(d0), Ghost(mr)).is_err() {
            assert(fair(Refused::Io, d0)) by {
                reveal(fair);
            }
            return Err((Refused::Io, duo.into_dev()));
        }
        if known && size == blocks {
            return Ok(Self::resume(duo, recs, was, Ghost(d0), Ghost(o), Ghost(mr), Ghost(a0)));
        }
        Self::retable(duo, recs, was, n, Ghost(d0), Ghost(o), Ghost(mr), Ghost(a0))
    }

    /// The store with the tables `was`, where they are. They are durable: what was in flight at the crash was flushed when the header was
    /// read, and nothing was written there since. The turn before this has taken the generation the crash may have cut off, so
    /// no later checkpoint writes a version that is in the file already.
    fn resume(
        duo: Duo<D>,
        recs: Vec<Vec<u8>>,
        was: Tree,
        Ghost(d0): Ghost<DiskState>,
        Ghost(o): Ghost<Duo<D>>,
        Ghost(mr): Ghost<Pgs>,
        Ghost(a0): Ghost<Maps>,
    ) -> (r: (Self, Vec<Vec<u8>>))
        requires
            d0.media.may.len() <= usize::MAX,
            file_sure(d0.media),
            begun(o, d0.media, true),
            o.faulty() == d0.faulty,
            rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, d0.media.may.len() as int),
            retakes(o, duo, recs_of(recs@), was, mr),
            root_size(recs_of(recs@)[0]) == d0.media.may.len(),
        ensures
            ({
                let (d, bs) = r;
                &&& d.inv()
                &&& !d.dead()
                &&& d.duo == duo
                &&& d.synced() == recs_of(bs@)
                &&& d.buffered().len() == 0
                &&& covers(d.file(), d.synced())
                &&& forall|t: Pgs| #[trigger] picks(d.file(), t) ==> after_crash(d0.media, Some(trim(redo(t, d.synced()))))
            }),
    {
        hide(found);
        hide(picks);
        hide(begun);
        hide(after_crash);
        let ghost m0 = d0.media;
        let ghost rs1 = recs_of(recs@);
        let ghost n = was.n as int;
        let mut recs = recs;
        let _ = recs.remove(0);
        proof {
            lemma_begun(o, m0, true);
            duo.lemma_quiet();
            lemma_still_rests(o, duo, m0, a0);
            lemma_loaded(a0, o.file(), mr, was, n, o.faulty());
            assert(recs_of(recs@) =~= rs1.skip(1));
        }
        let tree = Tree { n: was.n, top: was.top, mids: was.mids, lows: Ghost(a0.lows), cache: Cache::new(PAGES, Ghost(clean_lows(a0.lows, duo.faulty()))) };
        let d = Store { duo, tree };
        proof {
            assert(tree.maps() == a0);
            assert(forall|p: int| 0 <= p < o.file().pages.len() && o.file().pages[p] is Some ==> #[trigger] o.file().settled[p]) by {
                reveal(begun);
                o.lemma_quiet();
            }
            lemma_kept_covers(a0, o.file(), duo.file(), n, rs1.skip(1));
            assert forall|t: Pgs| #[trigger] picks(d.file(), t) implies after_crash(m0, Some(trim(redo(t, d.synced())))) by {
                lemma_came_so(o, duo, m0, a0, o.file().pages, true, a0, a0, duo.file(), n, was, rs1, t);
            }
        }
        (d, recs)
    }

    /// Writes the tables `was` anew, for `n` pages, and has a new root name them.
    fn retable(
        duo: Duo<D>,
        recs: Vec<Vec<u8>>,
        was: Tree,
        n: u64,
        Ghost(d0): Ghost<DiskState>,
        Ghost(o): Ghost<Duo<D>>,
        Ghost(mr): Ghost<Pgs>,
        Ghost(a0): Ghost<Maps>,
    ) -> (r: Result<(Self, Vec<Vec<u8>>), (Refused, D)>)
        requires
            d0.media.may.len() <= usize::MAX,
            begun(o, d0.media, file_sure(d0.media) || !d0.faulty),
            o.faulty() == d0.faulty,
            file_sure(d0.media) ==> rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, d0.media.may.len() as int),
            retakes(o, duo, recs_of(recs@), was, mr),
            n == page_count(o.count() as int),
            encode(recs_of(recs@)).len() <= o.flushes().load() * (cap_of(o.n() as int) + 2),
            steps(d0, duo.dev(), any()),
            steps(o.dev(), duo.dev(), any()),
            file_sure(d0.media) ==> steps(d0, duo.dev(), tame(d0.media)) && steps(
                o.dev(),
                duo.dev(),
                turned(o.n(), o.dev().media, recs_of(recs@)),
            ),
        ensures
            r matches Ok((d, bs)) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.synced() == recs_of(bs@)
                &&& d.buffered().len() == 0
                &&& d.faulty() == d0.faulty
                &&& covers(d.file(), d.synced())
                &&& steps(d0, d.dev(), any())
                &&& d.duo.n() == duo.n()
                &&& d.flushes() == duo.flushes()
                &&& d.since() == duo.since()
                &&& calls(duo.dev(), d.dev()) <= rooted_calls(duo.n() as int, duo.count() as int) - log_calls(duo.n() as int)
                &&& file_sure(d0.media) || !d0.faulty ==> forall|t: Pgs| #[trigger]
                    picks(d.file(), t) ==> after_crash(d0.media, Some(trim(redo(t, d.synced()))))
                &&& file_sure(d0.media) ==> steps(d0, d.dev(), tame(d0.media))
            },
            r matches Err((e, d)) ==> {
                &&& steps(d0, d@, any())
                &&& always(d@.trace, duo.since() as int, duo.flushes())
                &&& calls(duo.dev(), d@) <= rooted_calls(duo.n() as int, duo.count() as int) - log_calls(duo.n() as int)
                &&& file_sure(d0.media) ==> steps(d0, d@, tame(d0.media))
                &&& fair(e, d0)
                &&& d0.faulty || !file_sure(d0.media)
            },
    {
        hide(tame);
        hide(found);
        hide(picks);
        hide(rests);
        hide(widened);
        hide(reopening);
        hide(begun);
        hide(turned);
        hide(after_crash);
        hide(covers);
        hide(rooted_calls);
        hide(log_calls);
        let ghost m0 = d0.media;
        let ghost sure = file_sure(m0);
        let ghost o1 = duo;
        let ghost k = o.n();
        let ghost rs1 = recs_of(recs@);
        let ghost n0 = was.n as int;
        let ghost q = writing(o, rs1, a0, sure);
        let mut duo = duo;
        let mut recs = recs;
        proof {
            o1.lemma_quiet();
            lemma_begun(o, m0, sure || !d0.faulty);
            lemma_retake(o, o1, m0, rs1, was, mr, a0, n as int, sure);
            lemma_rooted_calls(k as int, o1.count() as int, n0);
            lemma_steps_refl(o1.dev(), q);
        }
        let g2 = next_exec(duo.gen_exec());
        let blocks = duo.blocks_exec();
        let r = renew(&mut duo, &was, n, g2, Ghost(mr), Ghost(o1.dev()), Ghost(q));
        let ghost o2 = duo;
        proof {
            lemma_writing_steps(o, m0, rs1, a0, sure, d0, o1.dev(), o2.dev());
        }
        let (tree, Ghost(a), Ghost(r1)) = match r {
            Ok(x) => x,
            Err(PageError::Io) => return Err((Refused::Io, duo.into_dev())),
            Err(PageError::Corrupt) => {
                return Err((Refused::Damaged(Damage { place: Place::Unsaid, kind: Harm::Wrong }), duo.into_dev()));
            },
        };
        let ghost x = Moved { o, o1, was, mr, a0, a, r1, n, rs1, sure };
        proof {
            assert(copied(x, d0, duo, tree)) by {
                reveal(copied);
            }
        }
        Self::rename(duo, recs, tree, g2, blocks, Ghost(d0), Ghost(x))
    }

    /// The second half of `retable`: a root that names the new tables.
    fn rename(duo: Duo<D>, recs: Vec<Vec<u8>>, tree: Tree, g2: u32, blocks: u64, Ghost(d0): Ghost<DiskState>, Ghost(x): Ghost<Moved<D>>) -> (r: Result<
        (Self, Vec<Vec<u8>>),
        (Refused, D),
    >)
        requires
            copied(x, d0, duo, tree),
            recs_of(recs@) == x.rs1,
            g2 == next(x.o1.log().gen()),
            blocks == x.o1.dev().blocks(),
        ensures
            r matches Ok((d, bs)) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.synced() == recs_of(bs@)
                &&& d.buffered().len() == 0
                &&& d.faulty() == d0.faulty
                &&& covers(d.file(), d.synced())
                &&& steps(d0, d.dev(), any())
                &&& d.duo.n() == x.o1.n()
                &&& d.flushes() == x.o1.flushes()
                &&& d.since() == x.o1.since()
                &&& calls(x.o1.dev(), d.dev()) <= rooted_calls(x.o1.n() as int, x.o1.count() as int) - log_calls(x.o1.n() as int)
                &&& file_sure(d0.media) || !d0.faulty ==> forall|t: Pgs| #[trigger]
                    picks(d.file(), t) ==> after_crash(d0.media, Some(trim(redo(t, d.synced()))))
                &&& file_sure(d0.media) ==> steps(d0, d.dev(), tame(d0.media))
            },
            r matches Err((e, d)) ==> {
                &&& steps(d0, d@, any())
                &&& always(d@.trace, x.o1.since() as int, x.o1.flushes())
                &&& calls(x.o1.dev(), d@) <= rooted_calls(x.o1.n() as int, x.o1.count() as int) - log_calls(x.o1.n() as int)
                &&& file_sure(d0.media) ==> steps(d0, d@, tame(d0.media))
                &&& fair(e, d0)
                &&& d0.faulty || !file_sure(d0.media)
            },
    {
        hide(tame);
        hide(found);
        hide(picks);
        hide(rests);
        hide(widened);
        hide(reopening);
        hide(begun);
        hide(turned);
        hide(after_crash);
        hide(covers);
        hide(rooted_calls);
        hide(log_calls);
        let ghost o2 = duo;
        let mut duo = duo;
        let mut recs = recs;
        proof {
            lemma_copied(x, d0, duo, tree);
        }
        let root = root_exec(g2, blocks, &tree.top);
        recs.set(0, root);
        let ghost rs2 = recs_of(recs@);
        proof {
            assert(rs2.skip(1) =~= x.rs1.skip(1));
            assert(rs2[0] == root@);
            lemma_new_root(x, d0, o2, tree, rs2);
        }
        let r = duo.turn(&recs);
        let ghost o3 = duo;
        proof {
            lemma_renamed(x, d0, o2, tree, rs2, o3);
        }
        if r.is_err() {
            return Err((Refused::Io, duo.into_dev()));
        }
        let _ = recs.remove(0);
        let d = Store { duo, tree };
        proof {
            o3.lemma_quiet();
            assert(recs_of(recs@) =~= rs2.skip(1));
            lemma_tables_moved(x, d0, o2, tree, o3);
        }
        Ok((d, recs))
    }

    /// Until the new root counts a crash finds what it did.
    proof fn lemma_prepared(o: &Self, d1: DiskState)
        requires
            o.inv(),
            !o.dead(),
            covers(o.file(), o.synced()),
            steps(o.dev(), d1, stays_so(o.duo.n(), o.duo.log()@.synced, o.tree.maps(), o.duo.file())),
        ensures
            steps(o.dev(), d1, any()),
            ({
                let s = redo(o.file().pages, o.synced());
                whole(s) ==> steps(o.dev(), d1, only(trim(s), trim(s)))
            }),
    {
        hide(rests);
        let q = stays_so(o.duo.n(), o.duo.log()@.synced, o.tree.maps(), o.duo.file());
        lemma_steps_weaken(o.dev(), d1, q, any());
        o.duo.lemma_quiet();
        let s = redo(o.file().pages, o.synced());
        if whole(s) {
            let w = only(trim(s), trim(s));
            assert forall|img: Image| #[trigger] q(img) implies w(img) by {
                lemma_stays_only(o.duo.n(), o.duo.log()@.synced, o.tree.maps(), o.duo.file(), img);
            }
            lemma_steps_weaken(o.dev(), d1, q, w);
        }
    }
}

/// The size and the first table a root names, if it can be one of this device. `Err`: the size it names, 0 if none.
fn read_root(x: &Vec<u8>, n: u64, blocks: u64) -> (r: Result<(u64, Vec<u8>), u64>)
    requires
        n < blocks,
    ensures
        r matches Ok((size, top)) ==> x@.len() == ROOT && root_size(x@) == size && root_top(x@) == top@ && 1 + n <= size <= blocks
            && top@.len() == PAGE,
        r is Err ==> x@.len() != ROOT || !(1 + n <= root_size(x@) <= blocks),
{
    if x.len() != ROOT {
        return Err(0);
    }
    let (lo, hi) = (read_le32(x.as_slice(), 4), read_le32(x.as_slice(), 8));
    proof {
        lemma_word_at(x@, 1, lo);
        lemma_word_at(x@, 2, hi);
    }
    let size = lo as u64 + 0x1_0000_0000 * hi as u64;
    if size < 1 + n || size > blocks {
        return Err(size);
    }
    let mut top: Vec<u8> = Vec::with_capacity(PAGE);
    top.extend_from_slice(vstd::slice::slice_subrange(x.as_slice(), 12, ROOT));
    assert(top@ =~= root_top(x@));
    Ok((size, top))
}

pub proof fn lemma_more_room(a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        page_count(a) <= page_count(b),
{
    assert(a / 512 <= b / 512);
    if a / 512 == b / 512 {
        assert(a % 512 <= b % 512);
    }
}

/// Tables that say nothing need nothing in the file.
proof fn lemma_none_rests(t: Tree, f: PagesView, n: int)
    requires
        n == page_count(f.pages.len() as int),
        lens(f, f.pages.len()),
        t.top@ == blank(),
        t.mids@.len() == mid_count(n),
        forall|s: int| 0 <= s < mid_count(n) ==> (#[trigger] t.mids@[s])@ == blank(),
        t.lows@ == Seq::new(low_count(n) as nat, |t: int| blank()),
    ensures
        rests(t.maps(), f, n),
        forall|p: int| 0 <= p < n ==> #[trigger] through(t.maps(), f, n).pages[p] is None,
{
    let m = t.maps();
    lemma_blank();
    lemma_inside(f.pages.len() as int, n);
    assert forall|s: int| 0 <= s < mid_count(n) implies is_at(f.pages, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), #[trigger] m.mids[s]) by {
        assert(m.mids[s] == t.mids@[s]@);
    }
    assert forall|u: int| 0 <= u < low_count(n) implies #[trigger] m.low_ver(u) == 0 by {
        lemma_t_mid(n, u);
        assert(m.mids[u / 1020] == t.mids@[u / 1020]@);
    }
    assert forall|u: int| 0 <= u < low_count(n) implies is_at(f.pages, low_block(u, m.low_ver(u) as int), m.low_ver(u), #[trigger] m.lows[u]) by {
        assert(m.low_ver(u) == 0);
    }
    assert forall|p: int| 0 <= p < n implies #[trigger] through(m, f, n).pages[p] is None by {
        assert(0 <= p / 508 < low_count(n));
        assert(m.lows[p / 508] == blank());
        assert(m.page_ver(p) == 0);
    }
}

/// The most calls that write the log anew, `n` blocks, whatever is in it.
pub open spec fn log_calls(n: int) -> int {
    cap_of(n) + n / 2 / 1361 + 10
}

proof fn lemma_log_calls(k: Flushes, n: int, len: nat)
    requires
        len <= k.load() * (cap_of(n) + 2),
        2 <= cap_of(n),
    ensures
        k.blocks(len) + n / 2 / 1361 + 8 <= log_calls(n),
{
    lemma_blocks_fit(k, len, cap_of(n) + 2);
}

/// How `rooted_calls` adds up, when the tables are those of `w` pages.
proof fn lemma_rooted_calls(n: int, f: int, w: int)
    requires
        2 <= cap_of(n),
        0 <= n,
        0 <= f,
        0 <= w <= page_count(f),
    ensures
        0 <= log_calls(n) <= rooted_calls(n, f) - log_calls(n),
        low_count(w) + mid_count(page_count(f)) + 1 + log_calls(n) <= rooted_calls(n, f) - log_calls(n),
{
    lemma_table_counts(w, page_count(f));
}

/// Fewer pages have no more tables.
proof fn lemma_table_counts(a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        low_count(a) <= low_count(b),
        mid_count(a) <= mid_count(b),
{
}

/// Those of an open once the log is found: it is written twice, and between them each table of `f` blocks of pages once.
pub open spec fn rooted_calls(n: int, f: int) -> int {
    2 * log_calls(n) + low_count(page_count(f)) + mid_count(page_count(f)) + 1
}

/// Those until the header and the log are found, if it has room for `cap` blocks of batches. A log of one flush is written back, and the rest of its blocks blank, as a crash may
/// have left any of them half written (`db_disk::ring::Ring::open`): both logs' blocks once.
pub open spec fn found_calls(k: Flushes, cap: int) -> int {
    match k {
        Flushes::Two => 8,
        Flushes::One => 16 + 2 * (cap + (cap + 5) / 1360),
    }
}

/// The most writes and flushes of an open of `blocks` blocks when the log has room for `cap` of batches: the log is found, and written twice, and
/// each table once, which is 1 block in 508. No page is among them.
pub open spec fn open_calls(k: Flushes, cap: int, blocks: int) -> int {
    found_calls(k, cap) + 21 + 2 * (cap + (cap + 5) / 1360) + low_count(page_count(blocks)) + mid_count(page_count(blocks))
}

/// An open that failed made no more calls than one that finds a log of some size, or found none. One of one flush it can only have found where block 0 may say so (`may_be_one`).
pub open spec fn gave_up(a: DiskState, b: DiskState) -> bool {
    ||| calls(a, b) <= 8
    ||| exists|cap: int| 2 <= cap < a.blocks() && calls(a, b) <= #[trigger] open_calls(Flushes::Two, cap, a.blocks() as int)
    ||| may_be_one(a) && exists|cap: int| 2 <= cap < a.blocks() && calls(a, b) <= #[trigger] open_calls(Flushes::One, cap, a.blocks() as int)
}

proof fn lemma_gave_up_at(k: Flushes, a: DiskState, b: DiskState, cap: int)
    requires
        k is One ==> may_be_one(a),
        2 <= cap < a.blocks(),
        calls(a, b) <= open_calls(k, cap, a.blocks() as int),
    ensures
        gave_up(a, b),
{
}

proof fn lemma_gave_up_log(a: DiskState, b: DiskState)
    requires
        gave_up_log(a, b),
    ensures
        gave_up(a, b),
{
    if calls(a, b) > 8 {
        let n = choose|n: u64| #[trigger] log_ok(n as int) && n < a.blocks() && calls(a, b) <= n + 6;
        let cap = cap_of(n as int);
        lemma_found_calls(Flushes::One, n as int);
        assert(calls(a, b) <= open_calls(Flushes::One, cap, a.blocks() as int));
    }
}

proof fn lemma_found_calls(k: Flushes, n: int)
    requires
        log_ok(n),
    ensures
        3 + k.opening(n as nat) <= found_calls(k, cap_of(n)),
        2 <= cap_of(n) < n,
{
    let h = n / 2;
    assert(h / 1361 <= (cap_of(n) + 5) / 1360);
}

proof fn lemma_open_calls(k: Flushes, n: int, blocks: int)
    requires
        log_ok(n),
        n < blocks,
    ensures
        3 + k.opening(n as nat) + rooted_calls(n, blocks - 1 - n) <= open_calls(k, cap_of(n), blocks),
        2 <= cap_of(n) < blocks,
{
    lemma_found_calls(k, n);
    lemma_more_room(blocks - 1 - n, blocks);
    lemma_table_counts(page_count(blocks - 1 - n), page_count(blocks));
}

/// The most calls of a checkpoint of `n` pages when the log has room for `cap` blocks of batches: each page once, its table and that one's
/// table at most, two blocks of the new root, and what it takes to begin one log and empty the other.
pub open spec fn checkpoint_calls(n: nat, cap: nat) -> nat {
    3 * n + 11 + (cap + 5) / 1360
}

/// The root of the whole device covers the whole page file.
pub proof fn lemma_root_pages(rs: Records, blocks: nat, k: u64, f: PagesView)
    requires
        root_size(rs[0]) == blocks,
        blocks == 1 + k + f.pages.len(),
    ensures
        root_pages(rs[0], k as int) == page_count(f.pages.len() as int),
{
}

/// The pages of the log are in the file, and the new tables say so.
proof fn lemma_moved(m: Maps, m1: Maps, f0: PagesView, f1: PagesView, n: int, over: Map<u64, Seq<u8>>, bs: Records, g: u32)
    requires
        rests(m, f0, n),
        n == page_count(f0.pages.len() as int),
        m1.held(f1.pages, n),
        lens(f1, f0.pages.len()),
        but(f0, f1, spare(m, n, over)),
        renewed(m, m1, n, over, g),
        1 <= g <= 0x7fff_ffff,
        paged(over, n as nat),
        forall|p: u64| #[trigger] over.contains_key(p) ==> put_at(f1.pages, over, p, g),
        forall|y: int| 0 <= y < f1.pages.len() && f1.pages[y] is Some ==> #[trigger] f1.settled[y],
        forall|b: int| 0 <= b < n ==> #[trigger] at(over, b) == top(bs, b),
        covers(through(m, f0, n), bs),
    ensures
        rests(m, f1, n),
        rests(m1, f1, n),
        through(m1, f1, n).pages == redo(through(m, f0, n).pages, bs),
        redo(through(m, f1, n).pages, bs) == redo(through(m, f0, n).pages, bs),
        covers(through(m, f1, n), bs),
        covers(through(m1, f1, n), Seq::empty()),
        forall|b: int| 0 <= b < n && top(bs, b) is None ==> #[trigger] through(m1, f1, n).gives[b] == through(m, f0, n).gives[b],
{
    hide(rests);
    hide(through);
    let (t0, t1, u) = (through(m, f0, n), through(m1, f1, n), through(m, f1, n));
    let s = redo(t0.pages, bs);
    lemma_spare_rests(m, f0, f1, n, over);
    lemma_rests_flushed(m1, f1, n);
    assert forall|p: int| 0 <= p < n implies #[trigger] moved_at(t0, t1, u, bs, p) by {
        lemma_moved_at(m, m1, f0, f1, n, over, bs, g, p);
    }
    assert(t1.pages.len() == n && t0.pages.len() == n && u.pages.len() == n && t1.settled.len() == n && u.settled.len() == n) by {
        reveal(through);
    }
    assert(t1.pages =~= s) by {
        assert forall|p: int| 0 <= p < n implies #[trigger] t1.pages[p] == s[p] by {
            assert(moved_at(t0, t1, u, bs, p));
        }
    }
    assert(redo(u.pages, bs) =~= s) by {
        assert forall|p: int| 0 <= p < n implies #[trigger] redo(u.pages, bs)[p] == s[p] by {
            assert(moved_at(t0, t1, u, bs, p));
        }
    }
    assert forall|b: int| 0 <= b < n && #[trigger] top(bs, b) is None && u.pages[b] is Some implies u.settled[b] by {
        assert(moved_at(t0, t1, u, bs, b));
    }
    assert forall|b: int| 0 <= b < n && #[trigger] top(Seq::empty(), b) is None && t1.pages[b] is Some implies t1.settled[b] by {
        assert(moved_at(t0, t1, u, bs, b));
    }
    assert forall|b: int| 0 <= b < n && top(bs, b) is None implies #[trigger] t1.gives[b] == t0.gives[b] by {
        assert(moved_at(t0, t1, u, bs, b));
    }
}

/// After a flush every table that is there is durable.
pub proof fn lemma_rests_flushed(m: Maps, f: PagesView, n: int)
    requires
        m.held(f.pages, n),
        0 <= n <= page_count(f.pages.len() as int),
        lens(f, f.pages.len()),
        forall|y: int| 0 <= y < f.pages.len() && f.pages[y] is Some ==> #[trigger] f.settled[y],
    ensures
        rests(m, f, n),
{
    assert forall|b: int| #[trigger] m.uses(n, b) implies f.settled[b] by {
        lemma_used_some(m, f.pages, n, b);
    }
}

/// Of page `p`: `t0` before it was written, `t1` with the new tables, `u` with the old ones.
spec fn moved_at(t0: PagesView, t1: PagesView, u: PagesView, bs: Records, p: int) -> bool {
    &&& t1.pages[p] == or(top(bs, p), t0.pages[p])
    &&& top(bs, p) is None ==> u.pages[p] == t0.pages[p] && t1.gives[p] == t0.gives[p] && (t0.settled[p] && t0.pages[p] is Some
        ==> u.settled[p])
    &&& t1.pages[p] is Some ==> t1.settled[p]
}

proof fn lemma_moved_at(m: Maps, m1: Maps, f0: PagesView, f1: PagesView, n: int, over: Map<u64, Seq<u8>>, bs: Records, g: u32, p: int)
    requires
        0 <= p < n,
        n == page_count(f0.pages.len() as int),
        lens(f1, f0.pages.len()),
        but(f0, f1, spare(m, n, over)),
        renewed(m, m1, n, over, g),
        1 <= g <= 0x7fff_ffff,
        paged(over, n as nat),
        forall|p: u64| #[trigger] over.contains_key(p) ==> put_at(f1.pages, over, p, g),
        forall|y: int| 0 <= y < f1.pages.len() && f1.pages[y] is Some ==> #[trigger] f1.settled[y],
        at(over, p) == top(bs, p),
    ensures
        moved_at(through(m, f0, n), through(m1, f1, n), through(m, f1, n), bs, p),
{
    hide(top);
    lemma_inside(f0.pages.len() as int, n);
    let w = spare(m, n, over);
    let b = page_block(p);
    assert(0 <= page_block(p) < f0.pages.len());
    let (v0, v1) = (m.page_ver(p), m1.page_ver(p));
    if over.contains_key(p as u64) {
        assert(put_at(f1.pages, over, p as u64, g));
        lemma_page_back(over[p as u64], (2 * g) as u32);
    } else {
        assert(!w(b)) by {
            assert forall|x: u64| #[trigger] over.contains_key(x) implies b != page_block(x as int) by {
                lemma_apart(p, x as int, 0, 0, 0, 0, 0, 0);
            }
        }
    }
}

/// While the new root takes the place of the old one, either shows the pages `s`.
proof fn lemma_turn_image(k: u64, new: Records, rs: Records, m1: Maps, m: Maps, f: PagesView, n: int, s: Pgs, img: Image)
    requires
        both(k, new, rs, f, -1)(img),
        img.len() <= u64::MAX,
        lens(f, f.pages.len()),
        n == page_count(f.pages.len() as int),
        new.len() > 0,
        rs.len() > 0,
        new[0].len() == ROOT,
        rs[0].len() == ROOT,
        root_size(new[0]) == img.len(),
        root_size(rs[0]) == img.len(),
        root_top(new[0]) == m1.top,
        root_top(rs[0]) == m.top,
        rests(m, f, n),
        rests(m1, f, n),
        whole(s),
        redo(through(m, f, n).pages, rs.skip(1)) == s,
        redo(through(m1, f, n).pages, new.skip(1)) == s,
        covers(through(m, f, n), rs.skip(1)),
        covers(through(m1, f, n), new.skip(1)),
    ensures
        only(trim(s), trim(s))(img),
{
    let r = blocks_in(k, img);
    let ok = |u: Pgs| u == trim(s);
    lemma_both_stays(k, rs, new, m1, f, img);
    assert(both(k, rs, new, f, -1)(img));
    lemma_both_stays(k, new, rs, m, f, img);
    assert forall|q: Records| #[trigger] log_reads(k, img, q) implies exists|m: Maps| #[trigger]
        rooted(q, m, r, k as int, img.len() as int) && ok(shown(m, r, q, k)) by {
        if q == rs {
            lemma_shown(m, f, r, q, k);
            assert(rooted(q, m, r, k as int, img.len() as int) && ok(shown(m, r, q, k)));
        } else {
            lemma_shown(m1, f, r, q, k);
            assert(rooted(q, m1, r, k as int, img.len() as int) && ok(shown(m1, r, q, k)));
        }
    }
    lemma_each(img, k, ok);
}

/// What `Store::retable` started from and wrote: the device `o` as it was found, `o1` with the log emptied, the tables `was` as the device gave them (`mr`), `a0` as they should be, and
/// `a` with the blocks `r1` as they were read when they were written anew.
ghost struct Moved<D: Disk> {
    o: Duo<D>,
    o1: Duo<D>,
    was: Tree,
    mr: Pgs,
    a0: Maps,
    a: Maps,
    r1: Pgs,
    n: u64,
    rs1: Records,
    sure: bool,
}

/// The tables `tree` are on the device `duo`, but the root still names the old ones.
#[verifier::opaque]
spec fn copied<D: Disk>(x: Moved<D>, d0: DiskState, duo: Duo<D>, tree: Tree) -> bool {
    let Moved { o, o1, was, mr, a0, a, r1, n, rs1, sure } = x;
    let n0 = was.n as int;
    &&& sure == file_sure(d0.media)
    &&& begun(o, d0.media, sure || !d0.faulty)
    &&& o.faulty() == d0.faulty
    &&& sure ==> rooted(o.log()@.synced, a0, o.file().pages, o.n() as int, d0.media.may.len() as int)
    &&& retakes(o, o1, rs1, was, mr)
    &&& n == page_count(o.count() as int)
    &&& was.n <= n
    &&& encode(rs1).len() <= o.flushes().load() * (cap_of(o.n() as int) + 2)
    &&& steps(d0, duo.dev(), any())
    &&& sure ==> steps(d0, duo.dev(), tame(d0.media))
    &&& !duo.dead()
    &&& along(o1, duo, o1.dev(), writing(o, rs1, a0, sure))
    &&& calls(o1.dev(), duo.dev()) <= low_count(n0) + mid_count(n as int) + 1
    &&& tree.n == n
    &&& tree.maps().held(duo.file().pages, n as int)
    &&& tree.cache.clean() == clean_lows(tree.lows@, o1.faulty())
    &&& forall|y: int| 0 <= y < duo.count() && duo.file().pages[y] is Some ==> #[trigger] duo.file().settled[y]
    &&& but(o1.file(), duo.file(), spare(was.maps(), n0, Map::empty()))
    &&& as_read(o1.file(), r1, o1.faulty())
    &&& a.top == was.top@
    &&& a.mids == was.maps().mids
    &&& a.held(r1, n0)
    &&& widened(a, tree.maps(), n0, n as int)
}

/// `rs` are the log's records with a root that names the new tables.
spec fn new_root<D: Disk>(x: Moved<D>, tree: Tree, rs: Records) -> bool {
    &&& rs.len() > 0
    &&& rs.skip(1) == x.rs1.skip(1)
    &&& rs[0].len() == ROOT
    &&& num4(rs[0].take(4)) == next(x.o1.log().gen())
    &&& root_size(rs[0]) == x.o1.dev().blocks()
    &&& root_top(rs[0]) == tree.top@
}

proof fn lemma_copied<D: Disk>(x: Moved<D>, d0: DiskState, duo: Duo<D>, tree: Tree)
    requires
        copied(x, d0, duo, tree),
    ensures
        x.rs1.len() > 0,
        tree.top@.len() == PAGE,
{
    reveal(copied);
}

proof fn lemma_new_root<D: Disk>(x: Moved<D>, d0: DiskState, duo: Duo<D>, tree: Tree, rs: Records)
    requires
        copied(x, d0, duo, tree),
        new_root(x, tree, rs),
    ensures
        duo.inv(),
        !duo.dead(),
        duo.faulty() == d0.faulty,
        duo.n() == x.o.n(),
        x.o1.n() == x.o.n(),
        duo.count() == x.o.count(),
        duo.dev().blocks() == x.o1.dev().blocks(),
        duo.log().settled(),
        duo.log().sure(),
        duo.log().gen() == x.o1.log().gen(),
        encode(rs).len() <= duo.flushes().load() * (cap_of(duo.n() as int) + 2),
        duo.flushes() == x.o1.flushes(),
        duo.since() == x.o1.since(),
        rests(tree.maps(), duo.file(), x.n as int),
        root_pages(rs[0], x.o.n() as int) == x.n,
        tree.n == x.n == page_count(x.o.count() as int),
{
    hide(rests);
    hide(widened);
    hide(begun);
    hide(tame);
    reveal(copied);
    x.o1.lemma_quiet();
    duo.lemma_quiet();
    lemma_root_bytes(x.rs1);
    lemma_root_bytes(rs);
    lemma_rests_flushed(tree.maps(), duo.file(), x.n as int);
    lemma_root_pages(rs, duo.dev().blocks(), x.o.n(), duo.file());
}

/// What the device went through until the log had the new root, or had not.
proof fn lemma_renamed<D: Disk>(x: Moved<D>, d0: DiskState, duo: Duo<D>, tree: Tree, rs: Records, o3: Duo<D>)
    requires
        copied(x, d0, duo, tree),
        new_root(x, tree, rs),
        calls(duo.dev(), o3.dev()) <= duo.flushes().blocks(encode(rs).len()) + duo.n() / 2 / 1361 + 8,
        steps(duo.dev(), o3.dev(), any()),
        steps(duo.dev(), o3.dev(), turned(duo.n(), duo.dev().media, rs)),
    ensures
        steps(d0, o3.dev(), any()),
        calls(x.o1.dev(), o3.dev()) <= rooted_calls(x.o1.n() as int, x.o1.count() as int) - log_calls(x.o1.n() as int),
        file_sure(d0.media) ==> steps(d0, o3.dev(), tame(d0.media)),
{
    hide(rests);
    hide(widened);
    hide(begun);
    hide(tame);
    hide(reopening);
    hide(turned);
    hide(rooted_calls);
    hide(log_calls);
    lemma_new_root(x, d0, duo, tree, rs);
    reveal(copied);
    let Moved { o, o1, was, mr, a0, a, r1, n, rs1, sure } = x;
    duo.lemma_quiet();
    lemma_begun(o, d0.media, sure || !d0.faulty);
    lemma_log_calls(duo.flushes(), o.n() as int, encode(rs).len());
    lemma_rooted_calls(o.n() as int, o1.count() as int, was.n as int);
    lemma_steps_trans(d0, duo.dev(), o3.dev(), any());
    if sure {
        lemma_same_tables(o, o1, a0, a, r1, was.n as int);
        lemma_last_steps(o, d0.media, duo, rs1, a0, rs, tree.maps(), d0, o3.dev());
    }
}

/// The new tables are at rest, and show what a crash at the start would have left.
proof fn lemma_tables_moved<D: Disk>(x: Moved<D>, d0: DiskState, duo: Duo<D>, tree: Tree, o3: Duo<D>)
    requires
        copied(x, d0, duo, tree),
        rests(tree.maps(), duo.file(), x.n as int),
        o3.inv(),
        !o3.dead(),
        o3.count() == duo.count(),
        o3.file().pages == duo.file().pages,
        o3.file().gives == duo.file().gives,
        forall|p: int| 0 <= p < duo.count() && duo.file().settled[p] ==> #[trigger] o3.file().settled[p],
    ensures
        rests(tree.maps(), o3.file(), x.n as int),
        tree.maps().held(o3.file().pages, x.n as int),
        tree.cache.clean() == clean_lows(tree.lows@, d0.faulty),
        covers(through(tree.maps(), o3.file(), x.n as int), x.rs1.skip(1)),
        file_sure(d0.media) || !d0.faulty ==> forall|t: Pgs| #[trigger] picks(through(tree.maps(), o3.file(), x.n as int), t) ==> after_crash(
            d0.media,
            Some(trim(redo(t, x.rs1.skip(1)))),
        ),
{
    hide(rests);
    hide(picks);
    hide(begun);
    hide(tame);
    hide(covers);
    hide(after_crash);
    reveal(copied);
    let Moved { o, o1, was, mr, a0, a, r1, n, rs1, sure } = x;
    let b = tree.maps();
    duo.lemma_quiet();
    o3.lemma_quiet();
    o1.lemma_quiet();
    lemma_turned(b, duo.file(), o3.file(), n as int, rs1.skip(1));
    if sure || !d0.faulty {
        lemma_begun(o, d0.media, true);
        if sure {
            lemma_same_tables(o, o1, a0, a, r1, was.n as int);
        }
        lemma_same_gives(o1.file(), duo.file(), was.maps(), was.n as int);
        lemma_all_came(o, o1, d0.media, a, r1, sure, a0, b, o3.file(), n as int, was, rs1);
    }
}

/// Every page found was settled, and still is.
proof fn lemma_kept_covers(m: Maps, f1: PagesView, f2: PagesView, n: int, bs: Records)
    requires
        0 <= n <= page_count(f1.pages.len() as int),
        lens(f1, f1.pages.len()),
        lens(f2, f1.pages.len()),
        f2.pages == f1.pages,
        f2.gives == f1.gives,
        forall|p: int| 0 <= p < f1.pages.len() && f1.pages[p] is Some ==> #[trigger] f1.settled[p],
        forall|p: int| 0 <= p < f1.pages.len() && f1.settled[p] ==> #[trigger] f2.settled[p],
    ensures
        covers(through(m, f2, n), bs),
{
    lemma_flushed_covers(m, f1, n, bs);
    lemma_settled_through(m, f1, f2, n);
}

/// Tables at rest are so after the log took a new root.
proof fn lemma_turned(m: Maps, f1: PagesView, f2: PagesView, n: int, bs: Records)
    requires
        rests(m, f1, n),
        0 <= n <= page_count(f1.pages.len() as int),
        lens(f1, f1.pages.len()),
        lens(f2, f1.pages.len()),
        f2.pages == f1.pages,
        f2.gives == f1.gives,
        forall|y: int| 0 <= y < f1.pages.len() && f1.pages[y] is Some ==> #[trigger] f1.settled[y],
        forall|p: int| 0 <= p < f1.pages.len() && f1.settled[p] ==> #[trigger] f2.settled[p],
    ensures
        rests(m, f2, n),
        covers(through(m, f2, n), bs),
{
    lemma_rests(m, f1, f2, n, |b: int| false);
    lemma_flushed_covers(m, f1, n, bs);
    lemma_settled_through(m, f1, f2, n);
}

/// The file seen through the tables stays, but that more may be settled.
proof fn lemma_settled_through(m: Maps, f1: PagesView, f2: PagesView, n: int)
    requires
        0 <= n <= page_count(f1.pages.len() as int),
        lens(f1, f1.pages.len()),
        lens(f2, f1.pages.len()),
        f2.pages == f1.pages,
        f2.gives == f1.gives,
        forall|p: int| 0 <= p < f1.pages.len() && f1.settled[p] ==> #[trigger] f2.settled[p],
    ensures
        through(m, f2, n).pages == through(m, f1, n).pages,
        through(m, f2, n).gives == through(m, f1, n).gives,
        forall|bs: Records| covers(through(m, f1, n), bs) ==> #[trigger] covers(through(m, f2, n), bs),
{
    lemma_inside(f1.pages.len() as int, n);
    let (t1, t2) = (through(m, f1, n), through(m, f2, n));
    assert forall|p: int| 0 <= p < n && t1.settled[p] implies #[trigger] t2.settled[p] by {
        assert(0 <= page_block(p) < f1.pages.len());
    }
    assert forall|bs: Records| covers(t1, bs) implies #[trigger] covers(t2, bs) by {
        assert forall|b: int| 0 <= b < t2.pages.len() && #[trigger] top(bs, b) is None && t2.pages[b] is Some implies t2.settled[b] by {
            assert(t1.settled[b]);
        }
    }
}

/// Settled pages are shown whatever the other blocks hold.
proof fn lemma_shown(m: Maps, f: PagesView, r: Pgs, rs: Records, n: u64)
    requires
        r.len() == f.pages.len(),
        root_pages(rs[0], n as int) == page_count(r.len() as int),
        ({
            let t = through(m, f, page_count(r.len() as int));
            &&& covers(t, rs.skip(1))
            &&& whole(redo(t.pages, rs.skip(1)))
        }),
        forall|p: int| 0 <= p < page_count(r.len() as int) && f.settled[page_block(p)] ==> r[#[trigger] page_block(p)] == f.pages[page_block(p)],
    ensures
        shown(m, r, rs, n) == trim(redo(through(m, f, page_count(r.len() as int)).pages, rs.skip(1))),
{
    let c = page_count(r.len() as int);
    let t = through(m, f, c);
    let bs = rs.skip(1);
    lemma_inside(r.len() as int, c);
    let d = m.data(r, c, c);
    let (x, y) = (redo(t.pages, bs), redo(d, bs));
    assert forall|b: int| 0 <= b < x.len() && b < mark(x) implies #[trigger] y[b] == x[b] by {
        if top(bs, b) is None {
            assert(x[b] is Some);
            assert(t.settled[b]);
            assert(r[page_block(b)] == f.pages[page_block(b)]);
        }
    }
    lemma_trim_same(x, y);
}

} // verus!
