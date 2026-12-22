//! Checksummed pages on a part of a device. A page read back is the page that was written, or an error.
#[allow(unused_imports)]
use crate::crc::*;
#[allow(unused_imports)]
use crate::disk::*;
use crate::part::*;
use vstd::prelude::*;

verus! {

/// Usable bytes in a page.
pub const PAGE: usize = 4092;

/// The page in a block, if its checksum is right.
pub open spec fn page_of(x: Seq<u8>) -> Option<Seq<u8>> {
    if is_sealed(x) {
        Some(x.take(PAGE as int))
    } else {
        None
    }
}

pub ghost struct PagesView {
    /// What each page holds; `None` if nothing valid.
    pub pages: Seq<Option<Seq<u8>>>,
    /// Whether the page is durable.
    pub settled: Seq<bool>,
}

pub open spec fn pages_view(m: Media) -> PagesView {
    PagesView {
        pages: Seq::new(m.cur.len(), |b: int| page_of(m.cur[b])),
        settled: Seq::new(m.cur.len(), |b: int| m.solid(b)),
    }
}

/// `img` has every settled page of `v`, except perhaps page `skip`.
pub open spec fn keeps(v: PagesView, skip: int, img: Image) -> bool {
    &&& img.len() == v.pages.len()
    &&& forall|b: int| 0 <= b < img.len() && b != skip && v.settled[b] ==> page_of(#[trigger] img[b]) == v.pages[b]
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PageError {
    /// The device failed, now or earlier.
    Io,
    /// The checksum is wrong.
    Corrupt,
}

/// Pages on part `part` of a device, which is passed to every call.
pub struct PageStore {
    part: Part,
    crc: Crc,
}

pub proof fn lemma_keeps(m: Media, img: Image)
    requires
        m.wf(),
        m.crash_image(img),
    ensures
        keeps(pages_view(m), -1, img),
{
    assert forall|b: int| 0 <= b < img.len() && m.solid(b) implies page_of(#[trigger] img[b]) == page_of(m.cur[b]) by {
        lemma_solid(m, b, img);
    }
}

/// The page in what a read of block `x` returned, `None` if it is damaged.
fn check_page(crc: &Crc, d: Vec<u8>, Ghost(x): Ghost<Seq<u8>>) -> (r: Option<Vec<u8>>)
    requires
        crc.inv(),
        x.len() == BLOCK,
        near(x, d@),
    ensures
        r matches Some(p) ==> p@.len() == PAGE && (page_of(x) matches Some(y) ==> p@ == y),
        r is None ==> d@ != x || page_of(x) is None,
        r is Some ==> d@ != x || page_of(x) is Some,
{
    let mut d = d;
    assert(d@.take(BLOCK as int) =~= d@);
    if !crc.check(d.as_slice(), BLOCK) {
        return None;
    }
    proof {
        if is_sealed(x) {
            let k = choose|k: int| #[trigger] near_at(x, d@, k);
            lemma_burst(x, d@, k);
        }
    }
    d.truncate(PAGE);
    Some(d)
}

impl PageStore {
    /// The pages are what `part` of a device in state `d` holds.
    pub closed spec fn inv(&self, d: DiskState) -> bool {
        &&& self.crc.inv()
        &&& !d.dead ==> self.part.ready(d)
    }

    pub closed spec fn part(&self) -> Part {
        self.part
    }

    pub open spec fn on(&self, d: DiskState) -> PagesView {
        pages_view(self.part().on(d))
    }

    /// Between operations a crash keeps every settled page.
    pub proof fn lemma_quiet(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
        ensures
            self.part().ready(d),
            self.on(d).pages.len() == self.part().n,
            self.on(d).settled.len() == self.part().n,
            forall|img: Image| #[trigger] self.part().on(d).crash_image(img) ==> keeps(self.on(d), -1, img),
    {
        self.part.lemma_wf(d);
        assert forall|img: Image| #[trigger] self.part().on(d).crash_image(img) implies keeps(self.on(d), -1, img) by {
            lemma_keeps(self.part().on(d), img);
        }
    }

    /// What is done elsewhere on the device does not touch the pages; settled ones stay so.
    pub proof fn lemma_calm(&self, a: DiskState, b: DiskState)
        requires
            self.inv(a),
            !a.dead,
            b.dead || self.part().calm(a, b),
        ensures
            self.inv(b),
            !b.dead ==> self.on(b).pages == self.on(a).pages,
            !b.dead ==> forall|p: int| 0 <= p < self.on(a).settled.len() && self.on(a).settled[p] ==> #[trigger] self.on(b).settled[p],
    {
        if b.dead {
            return;
        }
        self.part.lemma_wf(a);
        self.part.lemma_calm(a, b);
        assert(self.on(b).pages =~= self.on(a).pages);
        assert forall|p: int| 0 <= p < self.on(a).settled.len() && self.on(a).settled[p] implies #[trigger] self.on(b).settled[p] by {
            assert(self.part().on(a).solid(p));
            assert(self.part().on(b).solid(p));
        }
    }

    /// The pages on `part`, as they are. Only those a crash cannot change are settled: flush first.
    pub fn new(part: Part) -> (r: PageStore)
        ensures
            forall|d: DiskState| part.ready(d) ==> #[trigger] r.inv(d),
            r.part() == part,
    {
        PageStore { part, crc: Crc::new() }
    }

    pub fn len(&self) -> (n: u64)
        ensures
            n == self.part().n,
    {
        self.part.n
    }

    pub fn read<D: Disk>(&self, dev: &D, p: u64) -> (r: Result<Vec<u8>, PageError>)
        requires
            self.inv(dev@),
            !dev@.dead,
            p < self.part().n,
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.on(dev@).pages[p as int] matches Some(x) ==> d@ == x),
            r is Ok ==> dev@.faulty || self.on(dev@).pages[p as int] is Some,
            r matches Err(PageError::Io) ==> dev@.faulty,
            r matches Err(PageError::Corrupt) ==> dev@.faulty || self.on(dev@).pages[p as int] is None,
    {
        proof {
            self.part.lemma_wf(dev@);
        }
        let ghost x = self.part.on(dev@).cur[p as int];
        let d = match self.part.read(dev, p) {
            Ok(d) => d,
            Err(_) => return Err(PageError::Io),
        };
        assert(x.len() == BLOCK);
        match check_page(&self.crc, d, Ghost(x)) {
            Some(d) => Ok(d),
            None => Err(PageError::Corrupt),
        }
    }

    /// Replaces page `p`. Until the next flush a crash may leave anything there.
    pub fn write<D: Disk>(&self, dev: &mut D, p: u64, d: Vec<u8>) -> (r: Result<(), IoError>)
        requires
            self.inv(old(dev)@),
            !old(dev)@.dead,
            p < self.part().n,
            d@.len() == PAGE,
        ensures
            self.inv(final(dev)@),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) == 1,
            r is Ok ==> self.on(final(dev)@).pages == self.on(old(dev)@).pages.update(p as int, Some(d@)),
            r is Ok ==> forall|c: int| 0 <= c < self.part().n && c != p && self.on(old(dev)@).settled[c]
                ==> #[trigger] self.on(final(dev)@).settled[c],
            r is Err ==> old(dev)@.faulty,
            self.part().steps(old(dev)@, final(dev)@, |img: Image| keeps(self.on(old(dev)@), p as int, img)),
    {
        let ghost part = self.part;
        let ghost d0 = dev@;
        let ghost m0 = part.on(d0);
        let ghost v0 = self.on(d0);
        let ghost q = |img: Image| keeps(v0, p as int, img);
        let ghost data = d@;
        let mut x = d;
        self.crc.seal(&mut x);
        proof {
            part.lemma_wf(d0);
        }
        let r = self.part.write(dev, p, x.as_slice());
        proof {
            let w = m0.write(p as int, x@);
            lemma_write_wf(m0, p as int, x@);
            lemma_seal_is_sealed(data);
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                assert(w.crash_image(img));
                assert forall|b: int| 0 <= b < img.len() && b != p && v0.settled[b] implies page_of(#[trigger] img[b])
                    == v0.pages[b] by {
                    assert(w.solid(b));
                    lemma_solid(w, b, img);
                }
            }
            part.lemma_steps_one(d0, dev@, q);
            if r is Ok {
                assert(self.on(dev@).pages =~= v0.pages.update(p as int, Some(data)));
            }
        }
        r
    }

    /// Settles every page.
    pub fn flush<D: Disk>(&self, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            self.inv(old(dev)@),
            !old(dev)@.dead,
        ensures
            self.inv(final(dev)@),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) == 1,
            r is Ok ==> self.on(final(dev)@).pages == self.on(old(dev)@).pages && forall|c: int|
                0 <= c < self.part().n ==> #[trigger] self.on(final(dev)@).settled[c],
            r is Err ==> old(dev)@.faulty,
            self.part().steps(old(dev)@, final(dev)@, |img: Image| keeps(self.on(old(dev)@), -1, img)),
    {
        let ghost part = self.part;
        let ghost d0 = dev@;
        let ghost m0 = part.on(d0);
        let ghost v0 = self.on(d0);
        let ghost q = |img: Image| keeps(v0, -1, img);
        let r = self.part.flush(dev);
        proof {
            part.lemma_wf(d0);
            lemma_flushed(m0);
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                if r is Ok {
                    lemma_flushed_image(m0, img);
                } else {
                    assert(m0.crash_image(img));
                    lemma_keeps(m0, img);
                }
            }
            part.lemma_steps_one(d0, dev@, q);
        }
        r
    }
}

} // verus!
