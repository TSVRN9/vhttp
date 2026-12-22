//! The database file: block 0 a header, then the log, then the pages. This module alone touches the device. What each call
//! does is said of the whole device (`db_disk::disk::steps`), so what a crash finds is read off the device's own `trace`.
use crate::fmt::{fill, push_le64};
#[cfg(verus_only)]
use crate::fmt::{le64, lemma_le64_inj, zeros};
#[allow(unused_imports)]
use crate::redo::Pgs;
use db_disk::crc::*;
use db_disk::disk::*;
#[cfg(verus_only)]
use db_disk::log::{chunks_len, DATA};
use db_disk::page::*;
use db_disk::part::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use vstd::prelude::*;

verus! {

// --- the header ---

pub open spec fn magic() -> Seq<u8> {
    seq![0x76, 0x64, 0x62, 0x66, 0x69, 0x6c, 0x65, 0x31]
}

/// The page in block 0 of a database whose log has `n` blocks.
pub open spec fn head(n: u64) -> Seq<u8> {
    magic() + le64(n) + zeros((PAGE - 16) as nat)
}

/// `img` is laid out with a log of `n` blocks.
pub open spec fn laid(img: Image, n: u64) -> bool {
    &&& 1 <= n
    &&& 1 + n <= img.len()
    &&& page_of(img[0]) == Some(head(n))
}

/// The log's blocks.
pub open spec fn log_part(n: u64) -> Part {
    Part { lo: 1, n }
}

/// The pages, on a device of `len` blocks: the rest.
pub open spec fn file_part(n: u64, len: nat) -> Part {
    Part { lo: (1 + n) as u64, n: (len - 1 - n) as u64 }
}

pub open spec fn log_of(n: u64, img: Image) -> Image {
    log_part(n).cut(img)
}

pub open spec fn file_of(n: u64, img: Image) -> Image {
    file_part(n, img.len()).cut(img)
}

proof fn lemma_head(n: u64)
    ensures
        head(n).len() == PAGE,
        head(n).subrange(8, 16) == le64(n),
{
    assert(head(n).subrange(8, 16) =~= le64(n));
}

/// An image is laid out in one way at most.
pub proof fn lemma_laid(img: Image, n: u64, m: u64)
    requires
        laid(img, n),
        laid(img, m),
    ensures
        n == m,
{
    lemma_head(n);
    lemma_head(m);
    lemma_le64_inj(n, m);
}

fn head_of(n: u64) -> (d: Vec<u8>)
    ensures
        d@ == head(n),
{
    let mut d: Vec<u8> = vec![0x76, 0x64, 0x62, 0x66, 0x69, 0x6c, 0x65, 0x31];
    assert(d@ =~= magic());
    push_le64(&mut d, n);
    fill(&mut d);
    d
}

/// Writes the header and flushes. A crash meanwhile leaves of the header any mix of the old block and the new.
fn put_head<D: Disk>(dev: &mut D, n: u64) -> (r: Result<(), IoError>)
    requires
        old(dev)@.ready(),
        1 <= n < old(dev)@.blocks(),
    ensures
        final(dev)@.dead == (r is Err),
        r is Err ==> old(dev)@.faulty,
        r is Ok ==> final(dev)@.media == old(dev)@.media.write(0, seal(head(n))).flushed(),
        r is Ok ==> final(dev)@.ready() && headed(final(dev)@.media, n),
        final(dev)@.trace.len() > old(dev)@.trace.len(),
        steps(old(dev)@, final(dev)@, |img: Image| old(dev)@.media.write(0, seal(head(n))).crash_image(img)),
{
    let ghost d0 = dev@;
    let ghost w = d0.media.write(0, seal(head(n)));
    let ghost q = |img: Image| w.crash_image(img);
    let mut x = head_of(n);
    Crc::new().seal(&mut x);
    proof {
        lemma_head(n);
        lemma_seal_is_sealed(head(n));
        lemma_write_wf(d0.media, 0, x@);
    }
    let r = dev.write(0, x.as_slice());
    let ghost d1 = dev@;
    proof {
        lemma_image_write(d0.media, 0, x@, d1.media);
        lemma_steps_one(d0, d1, q);
    }
    r?;
    let r = dev.flush();
    proof {
        lemma_flushed(w);
        assert forall|img: Image| #[trigger] dev@.media.crash_image(img) implies q(img) by {
            if r is Ok {
                lemma_flushed_image(w, img);
                lemma_cur_image(w);
            }
        }
        lemma_image_flush(d1.media, dev@.media);
        lemma_steps_one(d1, dev@, q);
        lemma_steps_trans(d0, d1, dev@, q);
        assert(w.cur[0] == seal(head(n)));
    }
    r
}

/// The log's size, if `d` is a header.
fn read_head(d: &Vec<u8>) -> (r: Option<u64>)
    requires
        d@.len() == PAGE,
    ensures
        r matches Some(n) ==> d@ == head(n),
        r is None ==> forall|n: u64| d@ != #[trigger] head(n),
{
    let (lo, hi) = (read_le32(d.as_slice(), 8), read_le32(d.as_slice(), 12));
    let n = lo as u64 + 0x1_0000_0000 * hi as u64;
    let h = head_of(n);
    proof {
        assert forall|m: u64| d@ == #[trigger] head(m) implies m == n by {
            lemma_head(m);
            let s = d@.subrange(8, 16);
            assert(s.subrange(0, 4) =~= d@.subrange(8, 12));
            assert(s.subrange(4, 8) =~= d@.subrange(12, 16));
            assert(s.subrange(0, 4) =~= le32((m % 0x1_0000_0000) as u32));
            assert(s.subrange(4, 8) =~= le32((m / 0x1_0000_0000) as u32));
            lemma_le32_inj(lo, (m % 0x1_0000_0000) as u32);
            lemma_le32_inj(hi, (m / 0x1_0000_0000) as u32);
        }
    }
    let mut i: usize = 0;
    while i < PAGE
        invariant
            i <= PAGE,
            d@.len() == PAGE,
            h@ == head(n),
            h@.len() == PAGE,
            forall|j: int| 0 <= j < i ==> d@[j] == h@[j],
            forall|m: u64| d@ == #[trigger] head(m) ==> m == n,
        decreases PAGE - i,
    {
        if d[i] != h[i] {
            return None;
        }
        i += 1;
    }
    assert(d@ =~= h@);
    Some(n)
}

/// The log's size from the header, which is durable afterwards, as everything else is.
fn find_head<D: Disk>(dev: &mut D) -> (r: Result<u64, WalError>)
    requires
        old(dev)@.ready(),
    ensures
        steps(old(dev)@, final(dev)@, any()),
        r matches Ok(n) ==> {
            let (a, b) = (old(dev)@, final(dev)@);
            &&& b.ready()
            &&& b.blocks() == a.blocks() <= u64::MAX
            &&& b.faulty == a.faulty
            &&& b.media.may.len() == a.media.may.len()
            &&& b.trace.len() > 0
            &&& b.trace.last() == b.media
            &&& headed(b.media, n)
            &&& !a.faulty ==> laid(a.media.cur, n)
            &&& 1 + n <= a.blocks()
            &&& forall|x: int| 0 <= x < a.blocks() ==> #[trigger] b.media.solid(x)
            &&& forall|x: int| 1 <= x < a.blocks() ==> #[trigger] b.media.cur[x] == a.media.cur[x]
            &&& forall|m: u64| #[trigger]
                laid(a.media.cur, m) ==> m == n && b.media.cur == a.media.cur && steps(a, b, opens(a.media, n))
        },
        r matches Err(e) ==> {
            &&& !(e is Full)
            &&& e is Io ==> old(dev)@.faulty
            &&& forall|n: u64| #[trigger]
                laid(old(dev)@.media.cur, n) ==> steps(old(dev)@, final(dev)@, opens(old(dev)@.media, n)) && (e is Corrupt
                    ==> old(dev)@.faulty)
        },
{
    let blocks = dev.blocks();
    let ghost d0 = dev@;
    let ghost cur = d0.media.cur;
    proof {
        assert forall|n: u64| #[trigger] laid(cur, n) implies steps(d0, d0, opens(d0.media, n)) by {
            lemma_steps_refl(d0, opens(d0.media, n));
        }
        lemma_steps_refl(d0, any());
    }
    if blocks == 0 {
        return Err(WalError::Corrupt);
    }
    // what is read from here on is durable
    let r = dev.flush();
    proof {
        lemma_image_flush(d0.media, dev@.media);
        assert forall|n: u64| #[trigger] laid(cur, n) implies steps(d0, dev@, opens(d0.media, n)) by {
            assert forall|img: Image| #[trigger] dev@.media.crash_image(img) implies opens(d0.media, n)(img) by {
                if r is Ok {
                    lemma_flushed_image(d0.media, img);
                    lemma_cur_image(d0.media);
                }
            }
            lemma_steps_one(d0, dev@, opens(d0.media, n));
        }
        lemma_steps_one(d0, dev@, any());
        lemma_flushed(d0.media);
    }
    if r.is_err() {
        return Err(WalError::Io);
    }
    let ghost d1 = dev@;
    let top = PageStore::new(Part { lo: 0, n: 1 });
    assert(top.on(d1).pages[0] == page_of(cur[0]));
    let h = match top.read(dev, 0) {
        Ok(h) => h,
        Err(PageError::Io) => return Err(WalError::Io),
        Err(PageError::Corrupt) => return Err(WalError::Corrupt),
    };
    let n = match read_head(&h) {
        Some(n) => n,
        None => return Err(WalError::Corrupt),
    };
    proof {
        assert forall|m: u64| #[trigger] laid(cur, m) implies m == n by {
            lemma_head(m);
            lemma_head(n);
            lemma_le64_inj(m, n);
        }
    }
    if n == 0 || n >= blocks {
        return Err(WalError::Corrupt);
    }
    // written back: the read may have mended what the medium has lost
    let r = put_head(dev, n);
    let ghost d2 = dev@;
    let ghost q = opens(d0.media, n);
    let ghost b = seal(head(n));
    proof {
        lemma_steps_weaken(d1, d2, |img: Image| d1.media.write(0, b).crash_image(img), any());
        lemma_steps_trans(d0, d1, d2, any());
        lemma_head(n);
        lemma_seal_is_sealed(head(n));
        if laid(cur, n) {
            assert(cur[0] == b);
            assert(d1.media.solid(0));
            lemma_same_write(d1.media, b);
            assert forall|img: Image| #[trigger] d1.media.write(0, b).crash_image(img) implies q(img) by {
                lemma_flushed_image(d0.media, img);
                lemma_cur_image(d0.media);
            }
            lemma_steps_weaken(d1, d2, |img: Image| d1.media.write(0, b).crash_image(img), q);
            lemma_steps_trans(d0, d1, d2, q);
        }
    }
    if r.is_err() {
        return Err(WalError::Io);
    }
    proof {
        let w = d1.media.write(0, b);
        lemma_write_wf(d1.media, 0, b);
        lemma_flushed(w);
        if laid(cur, n) {
            assert(d2.media.cur =~= cur);
        }
    }
    Ok(n)
}

// --- what a crash leaves ---

/// The pages a device's part holds.
pub open spec fn pages_of(img: Image) -> Pgs {
    Seq::new(img.len(), |b: int| page_of(img[b]))
}

/// The header is there, recovery of the log yields `a` or `b`, and the settled pages of `v` are kept, but perhaps page `skip`.
pub open spec fn both(n: u64, a: Records, b: Records, v: PagesView, skip: int) -> spec_fn(Image) -> bool {
    |img: Image| laid(img, n) && wal_yields(log_of(n, img), a, b) && keeps(v, skip, file_of(n, img))
}

/// What a crash while opening a device in state `m` leaves: what a crash before could have left, or the same pages under a
/// log that says nothing new.
pub open spec fn opens(m: Media, n: u64) -> spec_fn(Image) -> bool {
    |img: Image|
        {
            ||| m.crash_image(img)
            ||| {
                &&& laid(img, n)
                &&& file_of(n, img) == file_of(n, m.cur)
                &&& wal_good(log_of(n, img))
                &&& forall|rs: Records| #[trigger] recovers(log_of(n, img), rs) ==> recovers(log_of(n, m.cur), rs)
            }
        }
}

/// The header is durable.
pub open spec fn headed(m: Media, n: u64) -> bool {
    m.solid(0) && laid(m.cur, n)
}

/// A step elsewhere leaves the header.
proof fn lemma_headed(p: Part, a: DiskState, b: DiskState, n: u64)
    requires
        headed(a.media, n),
        a.ready(),
        b.ready(),
        !p.has(0),
        p.spares(a, b),
        b.blocks() == a.blocks(),
        b.media.may.len() == a.media.may.len(),
    ensures
        headed(b.media, n),
{
    let h = Part { lo: 0, n: 1 };
    assert(h.apart(p));
    p.lemma_apart(h, a, b);
    h.lemma_calm(a, b);
    assert(h.on(a).solid(0)) by {
        assert forall|i: int| 0 <= i < BLOCK implies #[trigger] h.on(a).may[0][i] == set![h.on(a).cur[0][i]] by {
            assert(a.media.may[0][i] == set![a.media.cur[0][i]]);
        }
    }
    assert(h.on(b).solid(0));
    assert forall|i: int| 0 <= i < BLOCK implies #[trigger] b.media.may[0][i] == set![b.media.cur[0][i]] by {
        assert(h.on(b).may[0][i] == set![h.on(b).cur[0][i]]);
    }
}

/// An image beside a part that is not the header has the header.
proof fn lemma_head_kept(p: Part, a: DiskState, n: u64, img: Image)
    requires
        headed(a.media, n),
        a.ready(),
        !p.has(0),
        p.beside(a.media, img),
    ensures
        laid(img, n),
        img.len() == a.blocks(),
{
    assert(block_image(a.media.may[0], img[0]));
    assert forall|i: int| 0 <= i < BLOCK implies img[0][i] == a.media.cur[0][i] by {
        assert(a.media.may[0][i].contains(img[0][i]));
    }
    assert(img[0] =~= a.media.cur[0]);
}

/// An image beside `p` has on `o` what a crash leaves there.
proof fn lemma_other(p: Part, o: Part, a: DiskState, img: Image)
    requires
        p.apart(o),
        o.ready(a),
        p.beside(a.media, img),
    ensures
        o.on(a).crash_image(o.cut(img)),
{
    let x = o.cut(img);
    assert forall|b: int| 0 <= b < x.len() implies block_image(o.on(a).may[b], #[trigger] x[b]) by {
        assert(x[b] == img[o.lo + b]);
    }
}

pub struct Duo<D: Disk> {
    dev: D,
    log: Wal,
    file: PageStore,
}

impl<D: Disk> Duo<D> {
    /// The device.
    pub closed spec fn dev(&self) -> DiskState {
        self.dev@
    }

    pub closed spec fn log(&self) -> Wal {
        self.log
    }

    /// Blocks of the log's part.
    pub closed spec fn n(&self) -> u64 {
        self.log.part().n
    }

    pub closed spec fn file(&self) -> PagesView {
        self.file.on(self.dev@)
    }

    pub open spec fn dead(&self) -> bool {
        self.dev().dead
    }

    /// The device may fail. The same over its whole life.
    pub open spec fn faulty(&self) -> bool {
        self.dev().faulty
    }

    /// Pages in the file.
    pub closed spec fn count(&self) -> nat {
        self.file.part().n as nat
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.log.inv(self.dev@)
        &&& self.file.inv(self.dev@)
        &&& self.log.part() == log_part(self.n())
        &&& self.file.part() == file_part(self.n(), self.dev@.blocks())
        &&& 1 + self.n() <= self.dev@.blocks() <= u64::MAX
        &&& self.dev@.trace.len() > 0
        &&& self.dev@.trace.last() == self.dev@.media
        &&& !self.dead() ==> self.dev@.ready() && headed(self.dev@.media, self.n())
    }

    /// Between two calls: the present is the last state of the trace, and a crash loses the buffered records and nothing else.
    pub proof fn lemma_quiet(&self)
        requires
            self.inv(),
        ensures
            self.dev().trace.len() > 0,
            self.dev().trace.last() == self.dev().media,
            self.file().pages.len() == self.count(),
            self.file().settled.len() == self.count(),
            !self.dead() ==> {
                &&& self.dev().media.some_image()
                &&& forall|img: Image| #[trigger]
                    self.dev().media.crash_image(img) ==> both(self.n(), self.log()@.synced, self.log()@.synced, self.file(), -1)(img)
            },
    {
        if !self.dead() {
            let d = self.dev@;
            self.file.lemma_quiet(d);
            self.log.lemma_quiet(d);
            lemma_cur_image(d.media);
            assert forall|img: Image| #[trigger] d.media.crash_image(img) implies both(
                self.n(),
                self.log@.synced,
                self.log@.synced,
                self.file(),
                -1,
            )(img) by {
                self.log.part().lemma_cut(d.media, img);
                self.file.part().lemma_cut(d.media, img);
                lemma_head_kept(self.log.part(), d, self.n(), img);
                assert(self.log.part().on(d).crash_image(log_of(self.n(), img)));
                assert(self.file.part().on(d).crash_image(file_of(self.n(), img)));
            }
        }
    }

    /// The records in the log fit in its blocks.
    pub proof fn lemma_size(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            encode(self.log()@.synced + self.log()@.buffered).len() == encode(self.log()@.synced).len() + encode(self.log()@.buffered).len(),
            encode(self.log()@.synced + self.log()@.buffered).len() <= DATA * (self.n() - 1),
            0 <= self.log().room() < self.n(),
            encode(self.log()@.buffered).len() == 0 <==> self.log()@.buffered.len() == 0,
            self.log()@.buffered.len() > 0 ==> chunks_len(encode(self.log()@.buffered).len()) <= self.log().room(),
    {
        self.log.lemma_size(self.dev@);
    }

    /// After a step of the log.
    proof fn lemma_log_step(o: &Self, s: &Self, a: Records, b: Records)
        requires
            o.inv(),
            !o.dead(),
            s.file == o.file,
            s.log.inv(s.dev@),
            s.log.part() == o.log.part(),
            o.log.part().steps(o.dev@, s.dev@, |img: Image| wal_yields(img, a, b)),
        ensures
            s.inv(),
            steps(o.dev(), s.dev(), both(o.n(), a, b, o.file(), -1)),
            !s.dead() ==> s.file().pages == o.file().pages,
            !s.dead() ==> forall|p: int| 0 <= p < o.count() && o.file().settled[p] ==> #[trigger] s.file().settled[p],
    {
        let (d0, d1) = (o.dev@, s.dev@);
        let (l, f) = (o.log.part(), o.file.part());
        let y = |img: Image| wal_yields(img, a, b);
        let q = |img: Image| y(l.cut(img)) && l.beside(d0.media, img);
        let r = both(o.n(), a, b, o.file(), -1);
        o.file.lemma_quiet(d0);
        assert forall|img: Image| #[trigger] q(img) implies r(img) by {
            lemma_head_kept(l, d0, o.n(), img);
            lemma_other(l, f, d0, img);
        }
        lemma_steps_weaken(d0, d1, q, r);
        if !s.dead() {
            l.lemma_apart(f, d0, d1);
            lemma_headed(l, d0, d1, o.n());
        }
        o.file.lemma_calm(d0, d1);
        lemma_last(d0, d1, r);
    }

    /// After a step of the page file.
    proof fn lemma_file_step(o: &Self, s: &Self, skip: int)
        requires
            o.inv(),
            !o.dead(),
            s.file == o.file,
            s.log == o.log,
            s.file.inv(s.dev@),
            o.file.part().steps(o.dev@, s.dev@, |img: Image| keeps(o.file.on(o.dev@), skip, img)),
        ensures
            s.inv(),
            steps(o.dev(), s.dev(), both(o.n(), o.log()@.synced, o.log()@.synced, o.file(), skip)),
    {
        let (d0, d1) = (o.dev@, s.dev@);
        let (l, f) = (o.log.part(), o.file.part());
        let rs = o.log@.synced;
        let y = |img: Image| keeps(o.file.on(o.dev@), skip, img);
        let q = |img: Image| y(f.cut(img)) && f.beside(d0.media, img);
        let r = both(o.n(), rs, rs, o.file(), skip);
        o.log.lemma_quiet(d0);
        assert forall|img: Image| #[trigger] q(img) implies r(img) by {
            lemma_head_kept(f, d0, o.n(), img);
            lemma_other(f, l, d0, img);
        }
        lemma_steps_weaken(d0, d1, q, r);
        if !s.dead() {
            f.lemma_apart(l, d0, d1);
            lemma_headed(f, d0, d1, o.n());
        }
        o.log.lemma_calm(d0, d1);
        lemma_last(d0, d1, r);
    }

    /// Makes the device a database file with an empty log of `n` blocks. A crash before it returns can leave anything; the
    /// header is written last. Create a database where nothing looks for it yet.
    pub fn create(dev: D, n: u64) -> (r: Result<Self, WalError>)
        requires
            dev@.ready(),
            1 <= n < dev@.blocks(),
        ensures
            r matches Ok(d) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.n() == n
                &&& d.faulty() == dev@.faulty
                &&& d.log()@.synced.len() == 0
                &&& d.log()@.buffered.len() == 0
                &&& d.log().room() == n - 1
                &&& d.count() == dev@.blocks() - 1 - n
                &&& forall|p: int| 0 <= p < d.count() ==> #[trigger] d.file().settled[p]
                &&& steps(dev@, d.dev(), any())
            },
            r is Err ==> dev@.faulty,
    {
        let mut dev = dev;
        let blocks = dev.blocks();
        let part = Part { lo: 1, n };
        let ghost d0 = dev@;
        let log = match Wal::create(part, &mut dev) {
            Ok(w) => w,
            Err(_) => return Err(WalError::Io),
        };
        let ghost d1 = dev@;
        let ghost top = Part { lo: 0, n: 1 };
        proof {
            log.lemma_quiet(d1);
        }
        if put_head(&mut dev, n).is_err() {
            return Err(WalError::Io);
        }
        let file = PageStore::new(Part { lo: 1 + n, n: blocks - 1 - n });
        proof {
            lemma_beyond_head(d1, dev@, seal(head(n)));
            lemma_steps_weaken(d0, d1, |img: Image| any()(part.cut(img)) && part.beside(d0.media, img), any());
            lemma_steps_trans(d0, d1, dev@, any());
            top.lemma_apart(part, d1, dev@);
            log.lemma_calm(d1, dev@);
            lemma_all_settled(file, dev@);
        }
        Ok(Duo { dev, log, file })
    }

    /// Opens a database file; also the records found in its log. Whatever the device holds, `Ok` gives a usable file; that it
    /// is the one there was is said for a device that held one.
    pub fn open(dev: D) -> (r: Result<(Self, Vec<Vec<u8>>), (WalError, D)>)
        requires
            dev@.ready(),
        ensures
            r matches Ok((d, recs)) ==> {
                &&& steps(dev@, d.dev(), any())
                &&& d.inv()
                &&& !d.dead()
                &&& d.log()@.synced == recs@.map_values(|x: Vec<u8>| x@)
                &&& d.log()@.buffered.len() == 0
                &&& d.faulty() == dev@.faulty
                &&& 1 <= d.n()
                &&& !dev@.faulty ==> laid(dev@.media.cur, d.n()) && recovers(log_of(d.n(), dev@.media.cur), d.log()@.synced)
                &&& d.count() == dev@.blocks() - 1 - d.n()
                &&& d.file().pages == pages_of(file_of(d.n(), dev@.media.cur))
                &&& forall|p: int| 0 <= p < d.count() ==> #[trigger] d.file().settled[p]
                &&& forall|n: u64| #[trigger]
                    laid(dev@.media.cur, n) ==> d.n() == n && (wal_good(log_of(n, dev@.media.cur)) ==> recovers(
                        log_of(n, dev@.media.cur),
                        d.log()@.synced,
                    ) && steps(dev@, d.dev(), opens(dev@.media, n)))
            },
            r matches Err((e, d)) ==> {
                &&& steps(dev@, d@, any())
                &&& !(e is Full)
                &&& e is Io ==> dev@.faulty
                &&& forall|n: u64| #[trigger]
                    laid(dev@.media.cur, n) && wal_good(log_of(n, dev@.media.cur)) ==> steps(dev@, d@, opens(dev@.media, n)) && (
                    e is Corrupt ==> dev@.faulty)
            },
    {
        let mut dev = dev;
        let blocks = dev.blocks();
        let ghost d0 = dev@;
        let ghost cur = d0.media.cur;
        let n = match find_head(&mut dev) {
            Ok(n) => n,
            Err(e) => return Err((e, dev)),
        };
        let ghost d2 = dev@;
        let part = Part { lo: 1, n };
        let r = Wal::open(part, &mut dev);
        let ghost d3 = dev@;
        let file = PageStore::new(Part { lo: 1 + n, n: blocks - 1 - n });
        proof {
            lemma_steps_weaken(d2, d3, |img: Image| any()(part.cut(img)) && part.beside(d2.media, img), any());
            lemma_steps_trans(d0, d2, d3, any());
            if laid(cur, n) {
                assert(log_of(n, d2.media.cur) == log_of(n, cur));
                if wal_good(log_of(n, cur)) {
                    lemma_cur_image(d0.media);
                    lemma_opening(d0.media, d2, d3, n);
                    lemma_steps_trans(d0, d2, d3, opens(d0.media, n));
                }
            }
            if !d3.dead {
                part.lemma_apart(file.part(), d2, d3);
            }
        }
        match r {
            Ok((log, recs)) => {
                proof {
                    lemma_all_settled(file, d2);
                    file.lemma_calm(d2, d3);
                    lemma_headed(part, d2, d3, n);
                    file.lemma_quiet(d3);
                    assert(file.on(d2).pages =~= pages_of(file_of(n, cur)));
                    lemma_last(d2, d3, |img: Image| any()(part.cut(img)) && part.beside(d2.media, img));
                }
                Ok((Duo { dev, log, file }, recs))
            },
            Err(e) => Err((e, dev)),
        }
    }

    /// The device, given back.
    pub fn into_dev(self) -> (r: D)
        ensures
            r@ == self.dev(),
    {
        self.dev
    }

    // --- calls ---

    /// Pages in the file.
    pub fn len(&self) -> (n: u64)
        requires
            self.inv(),
        ensures
            n == self.count(),
    {
        self.file.len()
    }

    /// Blocks of the log.
    pub fn log_len(&self) -> (n: u64)
        requires
            self.inv(),
        ensures
            n == self.n(),
    {
        self.log.part_exec().n
    }

    pub fn read(&self, p: u64) -> (r: Result<Vec<u8>, PageError>)
        requires
            self.inv(),
            !self.dead(),
            p < self.count(),
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.file().pages[p as int] matches Some(x) ==> d@ == x),
            r is Err ==> self.faulty() || self.file().pages[p as int] is None,
            r is Ok ==> self.faulty() || self.file().pages[p as int] is Some,
    {
        self.file.read(&self.dev, p)
    }

    /// No record waits.
    pub fn idle(&self) -> (r: bool)
        requires
            self.inv(),
        ensures
            r == (self.log()@.buffered.len() == 0),
    {
        assert(self.log.inv(self.dev@));
        self.log.idle()
    }

    /// Adds a record to the next batch. Nothing reaches the device.
    pub fn append(&mut self, rec: &[u8]) -> (r: Result<(), WalError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            final(self).dev() == old(self).dev(),
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            final(self).file() == old(self).file(),
            final(self).log().room() == old(self).log().room(),
            final(self).log()@.synced == old(self).log()@.synced,
            r is Ok ==> final(self).log()@.buffered == old(self).log()@.buffered.push(rec@),
            r is Ok ==> chunks_len(encode(final(self).log()@.buffered).len()) <= old(self).log().room(),
            r is Ok ==> encode(final(self).log()@.buffered).len() + DATA <= usize::MAX,
            r is Err ==> final(self).log()@.buffered == old(self).log()@.buffered,
            r matches Err(e) ==> e is Full && !old(self).log().fits(rec@.len()),
    {
        let ghost d = self.dev@;
        assert(self.log.inv(d) && !d.dead);
        self.log.append(rec)
    }

    /// Makes the buffered records durable, all at once. The flushes settle the pages too.
    pub fn sync(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            final(self).dead() == (r is Err),
            calls(old(self).dev(), final(self).dev()) <= chunks_len(encode(old(self).log()@.buffered).len()) + 3,
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            r is Ok ==> final(self).log()@.synced == old(self).log()@.synced + old(self).log()@.buffered,
            r is Ok ==> final(self).log()@.buffered.len() == 0,
            r is Ok && old(self).log()@.buffered.len() > 0 ==> final(self).log().room() == old(self).log().room() - chunks_len(
                encode(old(self).log()@.buffered).len(),
            ),
            r is Ok ==> final(self).file().pages == old(self).file().pages,
            r is Ok ==> forall|p: int| 0 <= p < old(self).count() && old(self).file().settled[p] ==> #[trigger] final(self).file().settled[p],
            steps(
                old(self).dev(),
                final(self).dev(),
                both(
                    old(self).n(),
                    old(self).log()@.synced,
                    old(self).log()@.synced + old(self).log()@.buffered,
                    old(self).file(),
                    -1,
                ),
            ),
    {
        let r = self.log.sync(&mut self.dev);
        proof {
            Self::lemma_log_step(old(self), self, old(self).log@.synced, old(self).log@.synced + old(self).log@.buffered);
        }
        r
    }

    /// Empties the log.
    pub fn reset(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            final(self).dead() == (r is Err),
            calls(old(self).dev(), final(self).dev()) <= 2,
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            final(self).log()@.buffered == old(self).log()@.buffered,
            r is Ok ==> final(self).log()@.synced.len() == 0,
            r is Ok ==> final(self).log().room() == old(self).n() - 1,
            r is Ok ==> final(self).file().pages == old(self).file().pages,
            r is Ok ==> forall|p: int| 0 <= p < old(self).count() && old(self).file().settled[p] ==> #[trigger] final(self).file().settled[p],
            steps(
                old(self).dev(),
                final(self).dev(),
                both(old(self).n(), Seq::empty(), old(self).log()@.synced, old(self).file(), -1),
            ),
    {
        let r = self.log.reset(&mut self.dev);
        proof {
            Self::lemma_log_step(old(self), self, Seq::empty(), old(self).log@.synced);
        }
        r
    }

    /// Replaces page `p`; until a flush a crash may leave anything there.
    pub fn write(&mut self, p: u64, d: Vec<u8>) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            p < old(self).count(),
            d@.len() == PAGE,
        ensures
            final(self).inv(),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            final(self).dead() == (r is Err),
            calls(old(self).dev(), final(self).dev()) == 1,
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            final(self).log() == old(self).log(),
            r is Ok ==> final(self).file().pages == old(self).file().pages.update(p as int, Some(d@)),
            r is Ok ==> forall|c: int| 0 <= c < old(self).count() && c != p && old(self).file().settled[c] ==> #[trigger] final(self).file().settled[c],
            steps(
                old(self).dev(),
                final(self).dev(),
                both(old(self).n(), old(self).log()@.synced, old(self).log()@.synced, old(self).file(), p as int),
            ),
    {
        let r = self.file.write(&mut self.dev, p, d);
        proof {
            Self::lemma_file_step(old(self), self, p as int);
        }
        r
    }

    /// Settles every page.
    pub fn flush(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            final(self).dead() == (r is Err),
            calls(old(self).dev(), final(self).dev()) == 1,
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            final(self).log() == old(self).log(),
            r is Ok ==> final(self).file().pages == old(self).file().pages,
            r is Ok ==> forall|c: int| 0 <= c < old(self).count() ==> #[trigger] final(self).file().settled[c],
            steps(
                old(self).dev(),
                final(self).dev(),
                both(old(self).n(), old(self).log()@.synced, old(self).log()@.synced, old(self).file(), -1),
            ),
    {
        let r = self.file.flush(&mut self.dev);
        proof {
            Self::lemma_file_step(old(self), self, -1);
        }
        r
    }
}

/// Opening the log leaves the header and the pages, which are durable.
proof fn lemma_opening(m: Media, a: DiskState, b: DiskState, n: u64)
    requires
        a.ready(),
        a.blocks() <= u64::MAX,
        a.media.cur == m.cur,
        headed(a.media, n),
        forall|x: int| 0 <= x < a.blocks() ==> #[trigger] a.media.solid(x),
        m.crash_image(m.cur),
        wal_good(log_of(n, m.cur)),
        log_part(n).steps(a, b, wal_reopens(log_part(n).on(a))),
    ensures
        steps(a, b, opens(m, n)),
{
    let p = log_part(n);
    let f = file_part(n, a.blocks());
    let y = wal_reopens(p.on(a));
    let q = |img: Image| y(p.cut(img)) && p.beside(a.media, img);
    let r = opens(m, n);
    assert forall|img: Image| #[trigger] q(img) implies r(img) by {
        lemma_head_kept(p, a, n, img);
        assert forall|x: int| 0 <= x < img.len() && !p.has(x) implies img[x] == m.cur[x] by {
            assert(a.media.solid(x));
            assert(block_image(a.media.may[x], img[x]));
            assert forall|i: int| 0 <= i < BLOCK implies img[x][i] == a.media.cur[x][i] by {
                assert(a.media.may[x][i].contains(img[x][i]));
            }
            assert(img[x] =~= a.media.cur[x]);
        }
        assert(file_of(n, img) =~= file_of(n, m.cur));
        if p.on(a).crash_image(p.cut(img)) {
            assert forall|x: int| 0 <= x < n implies p.cut(img)[x] == p.cut(m.cur)[x] by {
                assert(a.media.solid(1 + x));
                assert(block_image(p.on(a).may[x], p.cut(img)[x]));
                assert forall|i: int| 0 <= i < BLOCK implies p.cut(img)[x][i] == a.media.cur[1 + x][i] by {
                    assert(a.media.may[1 + x][i].contains(p.cut(img)[x][i]));
                }
                assert(p.cut(img)[x] =~= a.media.cur[1 + x]);
            }
            assert(p.cut(img) =~= p.cut(m.cur));
        }
    }
    lemma_steps_weaken(a, b, q, r);
}

/// Rewriting the header and flushing leaves the rest as it was, now durable.
proof fn lemma_beyond_head(a: DiskState, b: DiskState, x: Seq<u8>)
    requires
        a.ready(),
        a.blocks() > 0,
        x.len() == BLOCK,
        b.media == a.media.write(0, x).flushed(),
    ensures
        (Part { lo: 0, n: 1 }).spares(a, b),
        b.media.may.len() == a.media.may.len(),
        b.blocks() == a.blocks(),
{
    let top = Part { lo: 0, n: 1 };
    assert forall|y: int| 0 <= y < a.media.may.len() && !top.has(y) implies #[trigger] tamer(a.media, b.media, y) by {
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] b.media.may[y][i]).subset_of(a.media.may[y][i]) by {
            assert(a.media.may[y][i].contains(a.media.cur[y][i]));
        }
    }
}

/// After a flush of the whole device every page is settled.
proof fn lemma_all_settled(f: PageStore, d: DiskState)
    requires
        f.inv(d),
        f.part().ready(d),
        d.ready(),
        forall|b: int| 0 <= b < d.blocks() ==> #[trigger] d.media.solid(b),
    ensures
        forall|p: int| 0 <= p < f.part().n ==> #[trigger] f.on(d).settled[p],
{
    let part = f.part();
    assert forall|p: int| 0 <= p < part.n implies #[trigger] f.on(d).settled[p] by {
        assert(d.media.solid(part.lo + p));
        assert forall|i: int| 0 <= i < BLOCK implies #[trigger] part.on(d).may[p][i] == set![part.on(d).cur[p][i]] by {
            assert(d.media.may[part.lo + p][i] == set![d.media.cur[part.lo + p][i]]);
        }
    }
}

/// Rewriting a durable block as it is changes nothing.
proof fn lemma_same_write(m: Media, x: Seq<u8>)
    requires
        m.wf(),
        m.cur.len() > 0,
        m.solid(0),
        m.cur[0] == x,
    ensures
        m.write(0, x) == m,
{
    let w = m.write(0, x);
    assert(w.may[0] =~= m.may[0]) by {
        assert forall|i: int| 0 <= i < BLOCK implies w.may[0][i] == m.may[0][i] by {
            assert(m.may[0][i] == set![m.cur[0][i]]);
            assert(w.may[0][i] =~= m.may[0][i]);
        }
    }
    assert(w.may =~= m.may);
    assert(w.cur =~= m.cur);
}

/// The present is the last state of the trace, also after more steps.
proof fn lemma_last(a: DiskState, b: DiskState, p: spec_fn(Image) -> bool)
    requires
        a.trace.len() > 0,
        a.trace.last() == a.media,
        steps(a, b, p),
    ensures
        b.trace.len() > 0,
        b.trace.last() == b.media,
{
    if b.trace.len() == a.trace.len() {
        assert(b.trace.take(a.trace.len() as int)[a.trace.len() - 1] == b.trace[a.trace.len() - 1]);
    }
}

} // verus!
