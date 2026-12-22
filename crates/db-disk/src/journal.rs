//! Pages updated many at a time, atomically: `dbspec::seams::PageStore` on a disk, by redo logging.
//!
//! Block 0 names the format and where the log ends; the log is blocks `1 .. end`; page `i` is block `end + i`. A commit
//! appends its pages to the log and syncs it, and then writes them home without a sync: until the log is emptied, recovery
//! writes them again, so whatever a crash leaves of them does not matter. When the log is full the home blocks are synced
//! and the log emptied. Reads go home; nothing is cached.
#[allow(unused_imports)]
use crate::crc::*;
use crate::log::*;
use crate::wal::*;
use dbspec::disk::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

// --- format ---

pub open spec fn magic() -> Seq<u8> {
    seq![0x76, 0x64, 0x62, 0x70, 0x61, 0x67, 0x65, 0x31]
}

pub open spec fn super_block(end: u32) -> Seq<u8> {
    data_block(magic() + le32(end), false)
}

/// Where the log ends, if `x` is a block 0.
pub open spec fn super_of(x: Seq<u8>) -> Option<int> {
    match data_of(x) {
        Some((p, _)) => if p.len() == 12 && p.take(8) == magic() {
            Some(un32(p, 8) as int)
        } else {
            None
        },
        None => None,
    }
}

/// The record of a page write: the page's number and content.
pub open spec fn page_rec(i: u64, x: Seq<u8>) -> Seq<u8> {
    le32(i as u32) + x
}

pub open spec fn rec_index(r: Seq<u8>) -> int {
    un32(r, 0) as int
}

/// Every record writes a page there is.
pub open spec fn recs_ok(rs: Records, n: int) -> bool {
    forall|j: int| 0 <= j < rs.len() ==> (#[trigger] rs[j]).len() == BLOCK + 4 && rec_index(rs[j]) < n
}

/// `rs` applied to the pages in order.
pub open spec fn redo(h: Seq<Page>, rs: Records) -> Seq<Page>
    decreases rs.len(),
{
    if rs.len() == 0 {
        h
    } else {
        redo(h, rs.drop_last()).update(rec_index(rs.last()), rs.last().skip(4))
    }
}

/// Some record writes page `i`.
pub open spec fn covered(rs: Records, i: int) -> bool {
    exists|j: int| 0 <= j < rs.len() && rec_index(#[trigger] rs[j]) == i
}

pub open spec fn home(img: Image, end: int) -> Seq<Page> {
    img.subrange(end, img.len() as int)
}

/// Block 0 says the log is blocks `1 .. end`, and the sizes make sense.
pub open spec fn laid_out(img: Image, end: int) -> bool {
    &&& img.len() > 0
    &&& super_of(img[0]) == Some(end)
    &&& 1 < end <= img.len()
    &&& img.len() - end <= u32::MAX
}

/// The recovery function: the pages a disk with these contents holds.
pub open spec fn recover(img: Image) -> Option<Seq<Page>> {
    if img.len() > 0 && super_of(img[0]) is Some {
        let end = super_of(img[0])->Some_0;
        if laid_out(img, end) {
            match records_in(img, 1, end) {
                Some(rs) => if recs_ok(rs, img.len() - end) {
                    Some(redo(home(img, end), rs))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }
    } else {
        None
    }
}

pub open spec fn recover_fn() -> spec_fn(Seq<Seq<u8>>) -> Option<Seq<Page>> {
    |img: Seq<Seq<u8>>| recover(img)
}

/// The records of a batch.
pub open spec fn recs_of(ws: Seq<(u64, Vec<u8>)>) -> Records {
    ws.map_values(|w: (u64, Vec<u8>)| page_rec(w.0, w.1@))
}

pub open spec fn writes_ok(ws: Seq<(u64, Vec<u8>)>, n: int) -> bool {
    forall|j: int| 0 <= j < ws.len() ==> (#[trigger] ws[j]).0 < n && ws[j].1@.len() == BLOCK
}

// --- lemmas ---

proof fn lemma_page_rec(i: u64, x: Seq<u8>)
    requires
        i <= u32::MAX,
    ensures
        rec_index(page_rec(i, x)) == i,
        page_rec(i, x).skip(4) == x,
        page_rec(i, x).len() == x.len() + 4,
{
    let r = page_rec(i, x);
    assert(r.subrange(0, 4) =~= le32(i as u32));
    lemma_un32(r, 0, i as u32);
    assert(r.skip(4) =~= x);
}

proof fn lemma_recs_ok(ws: Seq<(u64, Vec<u8>)>, n: int)
    requires
        writes_ok(ws, n),
        n <= u32::MAX,
    ensures
        recs_ok(recs_of(ws), n),
        fit(recs_of(ws)),
        forall|j: int| 0 <= j < ws.len() ==> covered(recs_of(ws), (#[trigger] ws[j]).0 as int),
{
    let rs = recs_of(ws);
    assert forall|j: int| 0 <= j < rs.len() implies (#[trigger] rs[j]).len() == BLOCK + 4 && rec_index(rs[j]) == ws[j].0 by {
        lemma_page_rec(ws[j].0, ws[j].1@);
    }
    assert forall|j: int| 0 <= j < ws.len() implies covered(rs, (#[trigger] ws[j]).0 as int) by {
        assert(rec_index(rs[j]) == ws[j].0);
    }
}

proof fn lemma_redo_len(h: Seq<Page>, rs: Records)
    ensures
        redo(h, rs).len() == h.len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_redo_len(h, rs.drop_last());
    }
}

proof fn lemma_redo_add(h: Seq<Page>, a: Records, b: Records)
    ensures
        redo(h, a + b) == redo(redo(h, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_redo_add(h, a, b.drop_last());
    }
}

/// What the pages that `rs` writes held before does not matter.
proof fn lemma_redo_agree(g: Seq<Page>, h: Seq<Page>, rs: Records)
    requires
        g.len() == h.len(),
        recs_ok(rs, h.len() as int),
        forall|i: int| 0 <= i < h.len() && !covered(rs, i) ==> #[trigger] g[i] == h[i],
    ensures
        redo(g, rs) == redo(h, rs),
{
    lemma_redo_len(g, rs);
    lemma_redo_len(h, rs);
    assert forall|i: int| 0 <= i < h.len() implies redo(g, rs)[i] == redo(h, rs)[i] by {
        lemma_redo_at(g, h, rs, i);
    }
    assert(redo(g, rs) =~= redo(h, rs));
}

proof fn lemma_redo_at(g: Seq<Page>, h: Seq<Page>, rs: Records, i: int)
    requires
        g.len() == h.len(),
        recs_ok(rs, h.len() as int),
        0 <= i < h.len(),
        !covered(rs, i) ==> g[i] == h[i],
    ensures
        redo(g, rs)[i] == redo(h, rs)[i],
    decreases rs.len(),
{
    if rs.len() > 0 {
        let r = rs.drop_last();
        lemma_redo_len(g, r);
        lemma_redo_len(h, r);
        if rec_index(rs.last()) != i {
            if covered(r, i) {
                let j = choose|j: int| 0 <= j < r.len() && rec_index(#[trigger] r[j]) == i;
                assert(rs[j] == r[j]);
            }
            if covered(rs, i) {
                let j = choose|j: int| 0 <= j < rs.len() && rec_index(#[trigger] rs[j]) == i;
                assert(r[j] == rs[j]);
            }
            assert forall|j: int| 0 <= j < r.len() implies (#[trigger] r[j]).len() == BLOCK + 4 && rec_index(r[j]) < h.len() by {
                assert(r[j] == rs[j]);
            }
            lemma_redo_at(g, h, r, i);
        }
    }
}

proof fn lemma_redo_put(h: Seq<Page>, ws: Seq<(u64, Vec<u8>)>)
    requires
        writes_ok(ws, h.len() as int),
        h.len() <= u32::MAX,
    ensures
        redo(h, recs_of(ws)) == put_pages(h, ws),
    decreases ws.len(),
{
    if ws.len() > 0 {
        assert(recs_of(ws).drop_last() =~= recs_of(ws.drop_last()));
        lemma_redo_put(h, ws.drop_last());
        lemma_page_rec(ws.last().0, ws.last().1@);
    }
}

pub proof fn lemma_put_len(h: Seq<Page>, ws: Seq<(u64, Vec<u8>)>)
    ensures
        put_pages(h, ws).len() == h.len(),
    decreases ws.len(),
{
    if ws.len() > 0 {
        lemma_put_len(h, ws.drop_last());
    }
}

/// A batch leaves the pages it does not name.
proof fn lemma_put_other(h: Seq<Page>, ws: Seq<(u64, Vec<u8>)>, i: int)
    requires
        0 <= i < h.len(),
        forall|j: int| 0 <= j < ws.len() ==> (#[trigger] ws[j]).0 != i,
    ensures
        put_pages(h, ws)[i] == h[i],
    decreases ws.len(),
{
    if ws.len() > 0 {
        lemma_put_len(h, ws.drop_last());
        assert(ws.last() == ws[ws.len() - 1]);
        assert forall|j: int| 0 <= j < ws.drop_last().len() implies (#[trigger] ws.drop_last()[j]).0 != i by {
            assert(ws.drop_last()[j] == ws[j]);
        }
        lemma_put_other(h, ws.drop_last(), i);
    }
}

/// `k` page records.
proof fn lemma_batch_len(ws: Seq<(u64, Vec<u8>)>, n: int)
    requires
        writes_ok(ws, n),
    ensures
        encode(recs_of(ws)).len() == ws.len() * REC,
    decreases ws.len(),
{
    if ws.len() > 0 {
        assert(recs_of(ws).drop_last() =~= recs_of(ws.drop_last()));
        lemma_batch_len(ws.drop_last(), n);
    }
}

proof fn lemma_super(end: u32)
    ensures
        super_block(end).len() == BLOCK,
        super_of(super_block(end)) == Some(end as int),
{
    hide(data_block);
    hide(data_of);
    let p = magic() + le32(end);
    assert(p.len() == 12);
    lemma_data_block(p, false);
    assert(p.take(8) =~= magic());
    assert(p.subrange(8, 12) =~= le32(end));
    lemma_un32(p, 8, end);
}

/// Every crash in state `s` recovers `a` or `b`.
pub open spec fn safe(s: DiskState, a: Seq<Page>, b: Seq<Page>) -> bool {
    forall|img: Image| #[trigger] crash_image(s, img) ==> recover(img) == Some(a) || recover(img) == Some(b)
}

pub open spec fn safe_fn(a: Seq<Page>, b: Seq<Page>) -> spec_fn(DiskState) -> bool {
    |s: DiskState| safe(s, a, b)
}

/// The home pages of a crash image are as in `s`, except those in flight.
pub open spec fn home_image(s: DiskState, end: int, h: Seq<Page>) -> bool {
    &&& h.len() == s.blocks.len() - end
    &&& forall|i: int| 0 <= i < h.len() && !s.dirty.contains(end + i) ==> #[trigger] h[i] == s.blocks[end + i]
}

/// From what the log and the home blocks hold to what recovery makes of them.
proof fn lemma_safe(s: DiskState, end: int, a: Records, b: Records, pa: Seq<Page>, pb: Seq<Page>)
    requires
        laid_out(s.blocks, end),
        !s.dirty.contains(0),
        wal_yields(s, 1, end, a, b),
        recs_ok(a, s.blocks.len() - end),
        recs_ok(b, s.blocks.len() - end),
        forall|h: Seq<Page>| #[trigger] home_image(s, end, h) ==> redo(h, a) == pa && redo(h, b) == pb,
    ensures
        safe(s, pa, pb),
{
    assert forall|img: Image| #[trigger] crash_image(s, img) implies recover(img) == Some(pa) || recover(img) == Some(pb) by {
        assert(img[0] == s.blocks[0]);
        let h = home(img, end);
        assert forall|i: int| 0 <= i < h.len() && !s.dirty.contains(end + i) implies #[trigger] h[i] == s.blocks[end + i] by {
            assert(img[end + i] == s.blocks[end + i]);
        }
        assert(home_image(s, end, h));
    }
}

/// Some pages written home, all of them in the log.
proof fn lemma_on_the_way(s: DiskState, end: int, rs: Records, h0: Seq<Page>, ws: Seq<(u64, Vec<u8>)>, new: Seq<Page>)
    requires
        laid_out(s.blocks, end),
        !s.dirty.contains(0),
        wal_yields(s, 1, end, rs, rs),
        recs_ok(rs, s.blocks.len() - end),
        h0.len() == s.blocks.len() - end,
        home(s.blocks, end) == put_pages(h0, ws),
        forall|j: int| 0 <= j < ws.len() ==> covered(rs, (#[trigger] ws[j]).0 as int),
        forall|i: int| #[trigger] s.dirty.contains(end + i) && 0 <= i < h0.len() ==> covered(rs, i),
        new == redo(h0, rs),
    ensures
        safe(s, new, new),
{
    assert forall|h: Seq<Page>| #[trigger] home_image(s, end, h) implies redo(h, rs) == new by {
        assert forall|i: int| 0 <= i < h.len() && !covered(rs, i) implies #[trigger] h[i] == h0[i] by {
            assert(!s.dirty.contains(end + i));
            assert(home(s.blocks, end)[i] == s.blocks[end + i]);
            assert forall|k: int| 0 <= k < ws.len() implies (#[trigger] ws[k]).0 != i by {
                assert(covered(rs, ws[k].0 as int));
            }
            lemma_put_other(h0, ws, i);
        }
        lemma_redo_agree(h, h0, rs);
    }
    lemma_safe(s, end, rs, rs, new, new);
}

proof fn lemma_atomic(t0: Seq<DiskState>, t1: Seq<DiskState>, a: Seq<Page>, b: Seq<Page>)
    requires
        grew(t0, t1, safe_fn(a, b)),
    ensures
        atomic(history(t0, recover_fn()), history(t1, recover_fn()), a, b),
{
    let (h0, h1) = (history(t0, recover_fn()), history(t1, recover_fn()));
    assert forall|k: int| 0 <= k < h0.len() implies #[trigger] h1[k] == h0[k] by {
        assert(t1[k] == t0[k]);
    }
    assert forall|k: int, r: Option<Seq<Page>>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) implies r == Some(a)
        || r == Some(b) by {
        assert(recoveries(t1[k], recover_fn()).contains(r));
        let img = choose|img: Image| #[trigger] crash_image(t1[k], img) && recover_fn()(img) == r;
        assert(safe_fn(a, b)(t1[k]));
    }
}

// --- code ---

pub struct Journal<D: Disk> {
    wal: Wal<D>,
    /// Where the log ends and the pages begin.
    end: u64,
}

/// Bytes a page takes in the log: its record and that record's length.
pub const REC: usize = 4104;

/// Bytes a batch may take in the log: far more than a transaction, and small enough for any `usize`.
pub const BATCH_BYTES: u64 = 0x4000_0000;

fn magic_exec() -> (r: Vec<u8>)
    ensures
        r@ == magic(),
{
    let r = vec![0x76, 0x64, 0x62, 0x70, 0x61, 0x67, 0x65, 0x31];
    assert(r@ =~= magic());
    r
}

fn read_super(crc: &Crc, x: &[u8]) -> (r: Option<u32>)
    requires
        crc.inv(),
        x@.len() == BLOCK,
    ensures
        r matches Some(e) ==> super_of(x@) == Some(e as int),
        r is None ==> super_of(x@) is None,
{
    assert(x@.take(BLOCK as int) =~= x@);
    if !crc.check(x, BLOCK) {
        return None;
    }
    if read_le32(x, 0) != 12 {
        return None;
    }
    let ghost p = x@.subrange(8, 20);
    let m = magic_exec();
    let mut i: usize = 0;
    while i < 8
        invariant
            i <= 8,
            x@.len() == BLOCK,
            m@ == magic(),
            p == x@.subrange(8, 20),
            data_of(x@) == Some((p, un32(x@, 4) == 1)),
            forall|j: int| 0 <= j < i ==> x@[8 + j] == m@[j],
        decreases 8 - i,
    {
        if x[8 + i] != m[i] {
            assert(p.take(8)[i as int] != magic()[i as int]);
            return None;
        }
        i += 1;
    }
    assert(p.take(8) =~= magic());
    assert(un32(p, 8) == un32(x@, 16));
    Some(read_le32(x, 16))
}

fn make_super(end: u32) -> (r: Vec<u8>)
    ensures
        r@.len() == BLOCK,
        super_of(r@) == Some(end as int),
{
    hide(data_block);
    hide(super_of);
    let crc = Crc::new();
    let mut p = magic_exec();
    push_le32(&mut p, end);
    assert(p@.subrange(0, 12) =~= magic() + le32(end));
    proof {
        lemma_super(end);
    }
    make_data(&crc, p.as_slice(), 0, 12, false)
}

impl<D: Disk> Journal<D> {
    pub closed spec fn trace(&self) -> Seq<DiskState> {
        self.wal.trace()
    }

    spec fn now(&self) -> DiskState {
        self.wal.now()
    }

    /// The home blocks hold the pages, and those in flight are all in the log.
    spec fn settled(&self, pages: Seq<Page>) -> bool {
        let (s, end, rs) = (self.now(), self.end as int, self.wal@.synced);
        &&& laid_out(s.blocks, end)
        &&& !s.dirty.contains(0)
        &&& recs_ok(rs, s.blocks.len() - end)
        &&& home(s.blocks, end) == pages
        &&& redo(pages, rs) == pages
        &&& forall|i: int| 0 <= i < pages.len() && #[trigger] s.dirty.contains(end + i) ==> covered(rs, i)
    }

    spec fn placed(&self) -> bool {
        &&& self.wal.wf()
        &&& self.wal.start() == 1
        &&& self.wal.end() == self.end
    }

    /// Between calls a crash recovers the pages.
    proof fn lemma_now(&self)
        requires
            self.placed(),
            !self.wal.dead(),
            self.settled(home(self.now().blocks, self.end as int)),
        ensures
            safe(self.now(), self.pages(), self.pages()),
            recover(self.now().blocks) == Some(self.pages()),
    {
        self.wal.lemma_wf();
        let (s, end, rs, p) = (self.now(), self.end as int, self.wal@.synced, self.pages());
        assert forall|h: Seq<Page>| #[trigger] home_image(s, end, h) implies redo(h, rs) == p by {
            assert forall|i: int| 0 <= i < p.len() && !covered(rs, i) implies #[trigger] h[i] == p[i] by {
                assert(!s.dirty.contains(end + i));
            }
            lemma_redo_agree(h, p, rs);
        }
        lemma_safe(s, end, rs, rs, p, p);
    }

    /// Writes `ws` home. The log has them, so a crash on the way recovers the pages after them.
    fn write_home(&mut self, ws: &Vec<(u64, Vec<u8>)>, Ghost(new): Ghost<Seq<Page>>) -> (r: Result<(), IoError>)
        requires
            old(self).placed(),
            !old(self).wal.dead(),
            old(self).wal@.buffered.len() == 0,
            laid_out(old(self).now().blocks, old(self).end as int),
            !old(self).now().dirty.contains(0),
            recs_ok(old(self).wal@.synced, old(self).now().blocks.len() - old(self).end),
            writes_ok(ws@, old(self).now().blocks.len() - old(self).end),
            new == put_pages(home(old(self).now().blocks, old(self).end as int), ws@),
            new == redo(home(old(self).now().blocks, old(self).end as int), old(self).wal@.synced),
            forall|j: int| 0 <= j < ws@.len() ==> covered(old(self).wal@.synced, (#[trigger] ws@[j]).0 as int),
            forall|i: int| #[trigger]
                old(self).now().dirty.contains(old(self).end + i) && 0 <= i < new.len() ==> covered(old(self).wal@.synced, i),
        ensures
            final(self).placed(),
            final(self).end == old(self).end,
            final(self).now().blocks.len() == old(self).now().blocks.len(),
            final(self).wal.dead() == (r is Err),
            r is Ok ==> final(self).settled(new) && final(self).wal@ == old(self).wal@,
            grew(old(self).trace(), final(self).trace(), safe_fn(new, new)),
    {
        let ghost h0 = home(self.now().blocks, self.end as int);
        let ghost end = self.end as int;
        let ghost rs = self.wal@.synced;
        let ghost n = h0.len() as int;
        let ghost p = safe_fn(new, new);
        let mut j: usize = 0;
        proof {
            self.wal.lemma_wf();
            assert(ws@.take(0) =~= Seq::empty());
            lemma_put_len(h0, ws@);
        }
        while j < ws.len()
            invariant
                self.placed(),
                !self.wal.dead(),
                self.end == old(self).end == end,
                self.wal@ == old(self).wal@,
                rs == self.wal@.synced,
                laid_out(self.now().blocks, end),
                self.now().blocks.len() == old(self).now().blocks.len() == end + n,
                !self.now().dirty.contains(0),
                recs_ok(rs, n),
                writes_ok(ws@, n),
                h0.len() == n,
                new.len() == n,
                new == redo(h0, rs),
                j <= ws@.len(),
                home(self.now().blocks, end) == put_pages(h0, ws@.take(j as int)),
                forall|k: int| 0 <= k < ws@.len() ==> covered(rs, (#[trigger] ws@[k]).0 as int),
                forall|i: int| #[trigger] self.now().dirty.contains(end + i) && 0 <= i < n ==> covered(rs, i),
                p == safe_fn(new, new),
                grew(old(self).trace(), self.trace(), p),
            decreases ws@.len() - j,
        {
            let w = &ws[j];
            let ghost s0 = self.now();
            let ghost t1 = self.trace();
            let r = self.wal.write_other(self.end + w.0, w.1.as_slice());
            proof {
                let s = self.now();
                let g = put_pages(h0, ws@.take(j + 1));
                assert(ws@.take(j + 1).drop_last() =~= ws@.take(j as int));
                assert(home(s.blocks, end) =~= home(s0.blocks, end).update(w.0 as int, w.1@));
                assert(s.blocks[0] == s0.blocks[0]);
                assert forall|i: int| #[trigger] s.dirty.contains(end + i) && 0 <= i < n implies covered(rs, i) by {
                    if i != w.0 {
                        assert(s0.dirty.contains(end + i));
                    }
                }
                lemma_on_the_way(s, end, rs, h0, ws@.take(j + 1), new);
                assert(p(s));
            }
            r?;
            j += 1;
        }
        proof {
            assert(ws@.take(j as int) =~= ws@);
            assert forall|i: int| 0 <= i < n && !covered(rs, i) implies #[trigger] new[i] == h0[i] by {
                assert forall|k: int| 0 <= k < ws@.len() implies (#[trigger] ws@[k]).0 != i by {
                    assert(covered(rs, ws@[k].0 as int));
                }
                lemma_put_other(h0, ws@, i);
            }
            lemma_redo_agree(new, h0, rs);
        }
        Ok(())
    }

    /// Empties the log: the pages are home for good.
    fn checkpoint(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).placed(),
            final(self).end == old(self).end,
            final(self).now().blocks.len() == old(self).now().blocks.len(),
            final(self).wal.dead() == (r is Err),
            r is Ok ==> final(self).wf() && final(self).pages() == old(self).pages() && final(self).wal.room() == final(self).end - 2,
            grew(old(self).trace(), final(self).trace(), safe_fn(old(self).pages(), old(self).pages())),
    {
        let ghost pages = self.pages();
        let ghost p = safe_fn(pages, pages);
        let ghost end = self.end as int;
        proof {
            self.wal.lemma_wf();
        }
        self.wal.sync_others()?;
        proof {
            self.lemma_now();
            assert(p(self.now()));
        }
        let ghost s1 = self.now();
        let ghost t1 = self.trace();
        let ghost rs = self.wal@.synced;
        let r = self.wal.reset();
        proof {
            let e = Seq::<Seq<u8>>::empty();
            let q = wal_step(s1, 1, end, e, rs);
            assert forall|k: int| t1.len() <= k < self.trace().len() implies p(#[trigger] self.trace()[k]) by {
                let s = self.trace()[k];
                assert(q(s));
                self.lemma_reset_state(s1, s, rs, pages, end);
            }
            lemma_grew_trans(old(self).trace(), t1, self.trace(), p);
        }
        r?;
        proof {
            assert(home(self.now().blocks, end) =~= pages);
            assert(self.wal@.synced =~= Seq::empty());
        }
        Ok(())
    }

    proof fn lemma_reset_state(&self, s1: DiskState, s: DiskState, rs: Records, pages: Seq<Page>, end: int)
        requires
            laid_out(s1.blocks, end),
            s1.dirty.is_empty(),
            same_outside(s, s1, 1, end),
            wal_yields(s, 1, end, Seq::empty(), rs),
            recs_ok(rs, s1.blocks.len() - end),
            home(s1.blocks, end) == pages,
            redo(pages, rs) == pages,
        ensures
            safe(s, pages, pages),
    {
        assert(s.blocks[0] == s1.blocks[0]);
        assert forall|h: Seq<Page>| #[trigger] home_image(s, end, h) implies redo(h, Seq::empty()) == pages && redo(h, rs)
            == pages by {
            assert forall|i: int| 0 <= i < h.len() implies h[i] == pages[i] by {
                assert(s.blocks[end + i] == s1.blocks[end + i]);
                assert(pages[i] == s1.blocks[end + i]);
            }
            assert(h =~= pages);
        }
        lemma_safe(s, end, Seq::empty(), rs, pages, pages);
    }

    /// Puts a batch in the log, whole.
    fn log_batch(&mut self, ws: &Vec<(u64, Vec<u8>)>) -> (r: Result<(), DbError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            ws@.len() > 0,
            ws@.len() * REC <= BATCH_BYTES,
            data_blocks((ws@.len() * REC) as nat) + 1 <= old(self).wal.room(),
            writes_ok(ws@, old(self).pages().len() as int),
        ensures
            final(self).placed(),
            final(self).end == old(self).end,
            final(self).now().blocks.len() == old(self).now().blocks.len(),
            r is Err ==> final(self).wal.dead(),
            r is Ok ==> {
                &&& !final(self).wal.dead()
                &&& final(self).wal@.synced == old(self).wal@.synced + recs_of(ws@)
                &&& final(self).wal@.buffered.len() == 0
                &&& same_outside(final(self).now(), old(self).now(), 1, old(self).end as int)
            },
            grew(old(self).trace(), final(self).trace(), safe_fn(old(self).pages(), put_pages(old(self).pages(), ws@))),
    {
        let ghost pages = self.pages();
        let ghost n = pages.len() as int;
        let ghost end = self.end as int;
        let ghost s0 = self.now();
        let ghost a = self.wal@.synced;
        let mut j: usize = 0;
        assert(ws@.take(0) =~= Seq::empty());
        assert(recs_of(ws@.take(0)) =~= Seq::empty());
        proof {
            self.wal.lemma_wf();
        }
        while j < ws.len()
            invariant
                self.placed(),
                !self.wal.dead(),
                self.end == old(self).end,
                self.trace() == old(self).trace(),
                self.wal.room() == old(self).wal.room(),
                self.wal@.synced == a,
                self.wal@.buffered == recs_of(ws@.take(j as int)),
                j <= ws@.len(),
                ws@.len() * REC <= BATCH_BYTES,
                data_blocks((ws@.len() * REC) as nat) + 1 <= self.wal.room(),
                writes_ok(ws@, n),
                n <= u32::MAX,
            decreases ws@.len() - j,
        {
            let w = &ws[j];
            let mut rec: Vec<u8> = Vec::with_capacity(BLOCK + 4);
            push_le32(&mut rec, w.0 as u32);
            push_range(&mut rec, w.1.as_slice(), 0, w.1.len());
            proof {
                let ws0 = ws@.take(j as int);
                assert(w.1@.subrange(0, w.1@.len() as int) =~= w.1@);
                assert(rec@ =~= page_rec(w.0, w.1@));
                assert(recs_of(ws@.take(j + 1)) =~= recs_of(ws0).push(rec@));
                assert forall|k: int| 0 <= k < ws0.len() implies (#[trigger] ws0[k]).0 < n && ws0[k].1@.len() == BLOCK by {
                    assert(ws0[k] == ws@[k]);
                }
                lemma_batch_len(ws0, n);
                let m = (ws@.len() * REC) as nat;
                assert(encode(recs_of(ws0)).len() + 4 + rec@.len() == (j + 1) * REC);
                assert((j + 1) * REC <= m);
                lemma_data_blocks_mono(((j + 1) * REC) as nat, m);
                assert(self.wal.fits(rec@.len()));
            }
            let _r = self.wal.append(rec.as_slice());
            assert(_r is Ok);
            j += 1;
        }
        assert(ws@.take(j as int) =~= ws@);
        let ghost b = a + recs_of(ws@);
        let ghost new = put_pages(pages, ws@);
        let r = self.wal.sync();
        proof {
            let q = wal_step(s0, 1, end, a, b);
            let p = safe_fn(pages, new);
            lemma_recs_ok(ws@, n);
            assert(recs_ok(b, n)) by {
                assert forall|k: int| 0 <= k < b.len() implies (#[trigger] b[k]).len() == BLOCK + 4 && rec_index(b[k]) < n by {
                    if k < a.len() {
                        assert(b[k] == a[k]);
                    } else {
                        assert(b[k] == recs_of(ws@)[k - a.len()]);
                    }
                }
            }
            assert forall|k: int| old(self).trace().len() <= k < self.trace().len() implies p(#[trigger] self.trace()[k]) by {
                let s = self.trace()[k];
                assert(q(s));
                lemma_logged(s0, s, end, a, ws@, pages);
            }
        }
        match r {
            Ok(()) => Ok(()),
            Err(_) => Err(DbError::Io),
        }
    }

    /// Opens the disk a crash left. What it holds stays what a crash recovers, throughout.
    pub fn open(dev: D) -> (r: Result<Journal<D>, DbError>)
        requires
            !dev.failed(),
        ensures
            r matches Ok(j) ==> {
                &&& j.wf()
                &&& !j.dead()
                &&& recover(dev.trace().last().blocks) == Some(j.pages())
                &&& atomic(history(dev.trace(), recover_fn()), j.hist(), j.pages(), j.pages())
            },
            r matches Err(DbError::Corrupt) ==> recover(dev.trace().last().blocks) is None,
    {
        let len = dev.len();
        let ghost img = dev.trace().last().blocks;
        if len == 0 {
            return Err(DbError::Corrupt);
        }
        let x = match dev.read(0) {
            Ok(x) => x,
            Err(_) => return Err(DbError::Io),
        };
        let crc = Crc::new();
        let end = match read_super(&crc, x.as_slice()) {
            Some(e) => e as u64,
            None => return Err(DbError::Corrupt),
        };
        if end <= 1 || end > len || len - end > u32::MAX as u64 {
            return Err(DbError::Corrupt);
        }
        let n = len - end;
        let (wal, recs) = match Wal::open(dev, 1, end) {
            Ok(v) => v,
            Err(WalError::Corrupt) => return Err(DbError::Corrupt),
            Err(_) => return Err(DbError::Io),
        };
        let ghost rs = wal@.synced;
        let mut ws: Vec<(u64, Vec<u8>)> = Vec::with_capacity(recs.len());
        while ws.len() < recs.len()
            invariant
                img == dev.trace().last().blocks,
                rs == recs@.map_values(|x: Vec<u8>| x@),
                ws@.len() <= recs@.len(),
                n <= u32::MAX,
                writes_ok(ws@, n as int),
                recs_ok(rs, n as int) || recover(img) is None,
                forall|k: int| 0 <= k < ws@.len() ==> page_rec((#[trigger] ws@[k]).0, ws@[k].1@) == rs[k],
                laid_out(img, end as int),
                n == img.len() - end,
                records_in(img, 1, end as int) == Some(rs),
            decreases recs@.len() - ws@.len(),
        {
            let k = ws.len();
            let rec = &recs[k];
            assert(rs[k as int] == rec@);
            if rec.len() != BLOCK + 4 {
                return Err(DbError::Corrupt);
            }
            let i = read_le32(rec.as_slice(), 0);
            if i as u64 >= n {
                return Err(DbError::Corrupt);
            }
            let mut pg: Vec<u8> = Vec::with_capacity(BLOCK);
            push_range(&mut pg, rec.as_slice(), 4, BLOCK + 4);
            assert(page_rec(i as u64, pg@) =~= rec@);
            ws.push((i as u64, pg));
        }
        assert(recs_of(ws@) =~= rs);
        let mut j = Journal { wal, end };
        let ghost h0 = home(img, end as int);
        let ghost new = put_pages(h0, ws@);
        let ghost t1 = j.trace();
        proof {
            lemma_recs_ok(ws@, n as int);
            lemma_redo_put(h0, ws@);
            j.wal.lemma_wf();
            assert(ws@.take(0) =~= Seq::empty());
            lemma_on_the_way(j.now(), end as int, rs, h0, ws@.take(0), new);
            assert(safe_fn(new, new)(j.now()));
        }
        let r = j.write_home(&ws, Ghost(new));
        proof {
            lemma_grew_trans(dev.trace(), t1, j.trace(), safe_fn(new, new));
            lemma_atomic(dev.trace(), j.trace(), new, new);
        }
        match r {
            Ok(()) => Ok(j),
            Err(_) => Err(DbError::Io),
        }
    }

    /// Lays the disk out: a log up to block `end`, an empty one, and pages from there on with whatever is in their
    /// blocks. Until it returns, nothing is claimed about a crash.
    pub fn format(dev: D, end: u32) -> (r: Result<Journal<D>, DbError>)
        requires
            !dev.failed(),
        ensures
            r matches Ok(j) ==> {
                &&& j.wf()
                &&& !j.dead()
                &&& 1 < end <= dev.trace().last().blocks.len()
                &&& j.pages() == home(dev.trace().last().blocks, end as int)
                &&& j.batch_max() == max_batch(end as int)
            },
            r matches Err(e) ==> e is Io || e is TooBig,
    {
        let len = dev.len();
        let ghost s0 = dev.trace().last();
        if end <= 1 || end as u64 > len || len - end as u64 > u32::MAX as u64 {
            return Err(DbError::TooBig);
        }
        let mut wal = match Wal::create(dev, 1, end as u64) {
            Ok(w) => w,
            Err(_) => return Err(DbError::Io),
        };
        let x = make_super(end);
        proof {
            wal.lemma_wf();
        }
        let ghost s1 = wal.now();
        if wal.write_other(0, x.as_slice()).is_err() {
            return Err(DbError::Io);
        }
        if wal.sync_others().is_err() {
            return Err(DbError::Io);
        }
        let j = Journal { wal, end: end as u64 };
        proof {
            let s = j.now();
            assert(s.blocks[0] == x@);
            assert(home(s.blocks, end as int) =~= home(s0.blocks, end as int)) by {
                assert forall|i: int| end <= i < s.blocks.len() implies s.blocks[i] == s0.blocks[i] by {
                    assert(s.blocks[i] == s1.blocks[i]);
                }
            }
            assert(j.wal@.synced =~= Seq::empty());
        }
        Ok(j)
    }
}

/// Most pages in a batch, with a log up to block `end`.
pub open spec fn max_batch(end: int) -> nat {
    if end <= 3 {
        0
    } else {
        let room = (end - 3) * DATA;
        (if room < BATCH_BYTES { room / REC as int } else { BATCH_BYTES as int / REC as int }) as nat
    }
}

/// The log takes a batch and the pages have not gone home.
proof fn lemma_logged(s0: DiskState, s: DiskState, end: int, a: Records, ws: Seq<(u64, Vec<u8>)>, pages: Seq<Page>)
    requires
        laid_out(s0.blocks, end),
        !s0.dirty.contains(0),
        recs_ok(a, s0.blocks.len() - end),
        home(s0.blocks, end) == pages,
        redo(pages, a) == pages,
        forall|i: int| 0 <= i < pages.len() && #[trigger] s0.dirty.contains(end + i) ==> covered(a, i),
        same_outside(s, s0, 1, end),
        wal_yields(s, 1, end, a, a + recs_of(ws)),
        writes_ok(ws, pages.len() as int),
        recs_ok(a + recs_of(ws), s0.blocks.len() - end),
    ensures
        safe(s, pages, put_pages(pages, ws)),
{
    let b = a + recs_of(ws);
    assert(s.blocks[0] == s0.blocks[0]);
    assert forall|h: Seq<Page>| #[trigger] home_image(s, end, h) implies redo(h, a) == pages && redo(h, b) == put_pages(
        pages,
        ws,
    ) by {
        assert forall|i: int| 0 <= i < h.len() && !covered(a, i) implies #[trigger] h[i] == pages[i] by {
            assert(!s0.dirty.contains(end + i));
            assert(s.blocks[end + i] == s0.blocks[end + i]);
            assert(!s.dirty.contains(end + i));
            assert(pages[i] == s0.blocks[end + i]);
        }
        lemma_redo_agree(h, pages, a);
        lemma_redo_add(h, a, recs_of(ws));
        lemma_redo_put(pages, ws);
    }
    lemma_safe(s, end, a, b, pages, put_pages(pages, ws));
}

impl<D: Disk> PageStore for Journal<D> {
    closed spec fn wf(&self) -> bool {
        &&& self.placed()
        &&& !self.wal.dead() ==> self.settled(self.pages()) && self.wal@.buffered.len() == 0
    }

    closed spec fn pages(&self) -> Seq<Page> {
        home(self.now().blocks, self.end as int)
    }

    closed spec fn hist(&self) -> History<Seq<Page>> {
        history(self.trace(), recover_fn())
    }

    closed spec fn dead(&self) -> bool {
        self.wal.dead()
    }

    proof fn lemma_wf(&self) {
        self.wal.lemma_wf();
        self.lemma_now();
        let (s, p) = (self.now(), self.pages());
        let r = recoveries(s, recover_fn());
        assert(crash_image(s, s.blocks));
        assert(recover_fn()(s.blocks) == Some(p));
        assert(r =~= iset![Some(p)]);
    }

    fn page_count(&self) -> (n: u64) {
        proof {
            self.wal.lemma_wf();
        }
        self.wal.len() - self.end
    }

    fn read(&self, i: u64) -> (r: Result<Vec<u8>, DbError>) {
        proof {
            self.wal.lemma_wf();
        }
        assert(self.now().blocks.len() - self.end <= u32::MAX);
        match self.wal.read_other(self.end + i) {
            Ok(b) => Ok(b),
            Err(_) => Err(DbError::Io),
        }
    }

    closed spec fn batch_max(&self) -> nat {
        max_batch(self.end as int)
    }

    fn commit(&mut self, ws: &Vec<(u64, Vec<u8>)>) -> (r: Result<(), DbError>) {
        let ghost t0 = self.trace();
        let ghost pages = self.pages();
        let ghost new = put_pages(pages, ws@);
        let ghost p = safe_fn(pages, new);
        proof {
            self.wal.lemma_wf();
            lemma_put_len(pages, ws@);
        }
        if ws.len() == 0 {
            proof {
                lemma_atomic(t0, t0, pages, new);
            }
            return Ok(());
        }
        proof {
            lemma_fits(ws@.len(), self.end as int);
        }
        let bytes = ws.len() as u64 * (REC as u64);
        let need = (bytes + DATA as u64 - 1) / DATA as u64;
        if self.wal.room_exec() <= need {
            let r = self.checkpoint();
            proof {
                assert forall|k: int| t0.len() <= k < self.trace().len() implies p(#[trigger] self.trace()[k]) by {
                    assert(safe_fn(pages, pages)(self.trace()[k]));
                }
                lemma_atomic(t0, self.trace(), pages, new);
            }
            if r.is_err() {
                return Err(DbError::Io);
            }
        }
        let ghost t1 = self.trace();
        let ghost s1 = self.now();
        let ghost a = self.wal@.synced;
        let r = self.log_batch(ws);
        proof {
            lemma_grew_trans(t0, t1, self.trace(), p);
            lemma_atomic(t0, self.trace(), pages, new);
        }
        if let Err(e) = r {
            return Err(e);
        }
        let ghost t2 = self.trace();
        proof {
            self.wal.lemma_wf();
            lemma_go_home(s1, self.now(), self.end as int, a, ws@, pages);
        }
        let r = self.write_home(ws, Ghost(new));
        proof {
            assert forall|k: int| t2.len() <= k < self.trace().len() implies p(#[trigger] self.trace()[k]) by {
                assert(safe_fn(new, new)(self.trace()[k]));
            }
            lemma_grew_trans(t0, t2, self.trace(), p);
            lemma_atomic(t0, self.trace(), pages, new);
        }
        match r {
            Ok(()) => Ok(()),
            Err(_) => Err(DbError::Io),
        }
    }
}

/// After a batch is logged, what `write_home` asks for.
proof fn lemma_go_home(s1: DiskState, s: DiskState, end: int, a: Records, ws: Seq<(u64, Vec<u8>)>, pages: Seq<Page>)
    requires
        laid_out(s1.blocks, end),
        !s1.dirty.contains(0),
        recs_ok(a, pages.len() as int),
        home(s1.blocks, end) == pages,
        redo(pages, a) == pages,
        forall|i: int| 0 <= i < pages.len() && #[trigger] s1.dirty.contains(end + i) ==> covered(a, i),
        same_outside(s, s1, 1, end),
        writes_ok(ws, pages.len() as int),
    ensures
        laid_out(s.blocks, end),
        !s.dirty.contains(0),
        home(s.blocks, end) == pages,
        recs_ok(a + recs_of(ws), pages.len() as int),
        redo(pages, a + recs_of(ws)) == put_pages(pages, ws),
        forall|j: int| 0 <= j < ws.len() ==> covered(a + recs_of(ws), (#[trigger] ws[j]).0 as int),
        forall|i: int| #[trigger] s.dirty.contains(end + i) && 0 <= i < pages.len() ==> covered(a + recs_of(ws), i),
{
    let all = a + recs_of(ws);
    assert(s.blocks[0] == s1.blocks[0]);
    assert forall|i: int| 0 <= i < pages.len() implies home(s.blocks, end)[i] == pages[i] by {
        assert(s.blocks[end + i] == s1.blocks[end + i]);
    }
    assert(home(s.blocks, end) =~= pages);
    lemma_recs_ok(ws, pages.len() as int);
    lemma_redo_add(pages, a, recs_of(ws));
    lemma_redo_put(pages, ws);
    lemma_covered(a, recs_of(ws));
    assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).len() == BLOCK + 4 && rec_index(all[k]) < pages.len() by {
        if k < a.len() {
            assert(all[k] == a[k]);
        } else {
            assert(all[k] == recs_of(ws)[k - a.len()]);
        }
    }
}

/// A batch no larger than the maximum fits an empty log.
proof fn lemma_fits(k: nat, end: int)
    requires
        0 < k <= max_batch(end),
    ensures
        k * REC <= BATCH_BYTES,
        data_blocks((k * REC) as nat) + 1 <= end - 2,
{
    let bytes = (k * REC) as nat;
    assert(bytes <= (end - 3) * DATA);
    lemma_data_blocks_le(bytes, (end - 3) as nat);
}

proof fn lemma_covered(a: Records, b: Records)
    ensures
        forall|i: int| #[trigger] covered(a, i) ==> covered(a + b, i),
        forall|i: int| #[trigger] covered(b, i) ==> covered(a + b, i),
{
    assert forall|i: int| #[trigger] covered(b, i) implies covered(a + b, i) by {
        let j = choose|j: int| 0 <= j < b.len() && rec_index(#[trigger] b[j]) == i;
        assert((a + b)[a.len() + j] == b[j]);
    }
    assert forall|i: int| #[trigger] covered(a, i) implies covered(a + b, i) by {
        let j = choose|j: int| 0 <= j < a.len() && rec_index(#[trigger] a[j]) == i;
        assert((a + b)[j] == a[j]);
    }
}

} // verus!
