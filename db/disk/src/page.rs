//! Checksummed pages. A page read back is the page that was written, or an error.
#[allow(unused_imports)]
use crate::crc::*;
#[allow(unused_imports)]
use crate::disk::*;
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

pub struct PageStore<D: Disk> {
    dev: D,
    crc: Crc,
    failed: bool,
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

impl<D: Disk> PageStore<D> {
    pub closed spec fn inv(&self) -> bool {
        &&& self.crc.inv()
        &&& self.failed == self.disk().dead
        &&& !self.failed ==> self.disk().media.wf()
        &&& self.failed ==> self.disk().faulty
    }

    pub closed spec fn disk(&self) -> DiskState {
        self.dev@
    }

    pub open spec fn view(&self) -> PagesView {
        pages_view(self.disk().media)
    }

    /// Between operations a crash keeps every settled page.
    pub proof fn lemma_quiet(&self)
        requires
            self.inv(),
            !self.disk().dead,
        ensures
            self.disk().media.some_image(),
            forall|img: Image| #[trigger] self.disk().media.crash_image(img) ==> keeps(self@, -1, img),
    {
        lemma_cur_image(self.disk().media);
        assert forall|img: Image| #[trigger] self.disk().media.crash_image(img) implies keeps(self@, -1, img) by {
            lemma_keeps(self.disk().media, img);
        }
    }

    /// Opens the page file as a crash left it. It flushes first, so that what is read from here on is durable.
    pub fn open(dev: D) -> (r: Result<PageStore<D>, (IoError, D)>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(s) ==> {
                &&& s.inv()
                &&& !s.disk().dead
                &&& s.disk().media.cur == dev@.media.cur
                &&& s@.pages == pages_view(dev@.media).pages
                &&& forall|p: int| 0 <= p < s@.settled.len() ==> #[trigger] s@.settled[p]
                &&& steps(dev@, s.disk(), |img: Image| dev@.media.crash_image(img))
            },
            r matches Err(e) ==> dev@.faulty && steps(dev@, e.1@, |img: Image| dev@.media.crash_image(img)),
    {
        let mut dev = dev;
        let ghost d0 = dev@;
        let ghost p = |img: Image| d0.media.crash_image(img);
        let r = dev.flush();
        proof {
            assert forall|img: Image| #[trigger] dev@.media.crash_image(img) implies p(img) by {
                if r is Ok {
                    lemma_flushed_image(d0.media, img);
                    lemma_cur_image(d0.media);
                }
            }
            lemma_image_flush(d0.media, dev@.media);
            lemma_steps_one(d0, dev@, p);
            lemma_flushed(d0.media);
        }
        match r {
            Ok(()) => Ok(PageStore { dev, crc: Crc::new(), failed: false }),
            Err(e) => Err((e, dev)),
        }
    }

    pub fn len(&self) -> (n: u64)
        requires
            self.inv(),
        ensures
            n == self@.pages.len(),
    {
        self.dev.blocks()
    }

    pub fn read(&self, p: u64) -> (r: Result<Vec<u8>, PageError>)
        requires
            self.inv(),
            p < self@.pages.len(),
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self@.pages[p as int] matches Some(x) ==> d@ == x),
            r matches Err(PageError::Io) ==> self.disk().faulty,
            r matches Err(PageError::Corrupt) ==> self.disk().faulty || self@.pages[p as int] is None,
    {
        if self.failed {
            return Err(PageError::Io);
        }
        let ghost x = self.dev@.media.cur[p as int];
        let mut d = match self.dev.read(p) {
            Ok(d) => d,
            Err(_) => return Err(PageError::Io),
        };
        assert(x.len() == BLOCK);
        assert(d@.take(BLOCK as int) =~= d@);
        if !self.crc.check(d.as_slice(), BLOCK) {
            return Err(PageError::Corrupt);
        }
        proof {
            if is_sealed(x) {
                let k = choose|k: int| #[trigger] near_at(x, d@, k);
                lemma_burst(x, d@, k);
            }
        }
        d.truncate(PAGE);
        Ok(d)
    }

    /// Replaces page `p`. Until the next flush a crash may leave anything there.
    pub fn write(&mut self, p: u64, d: Vec<u8>) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            p < old(self)@.pages.len(),
            d@.len() == PAGE,
        ensures
            final(self).inv(),
            final(self).disk().dead == (r is Err),
            r is Ok ==> final(self)@.pages == old(self)@.pages.update(p as int, Some(d@)),
            r is Ok ==> forall|c: int| 0 <= c < old(self)@.pages.len() && c != p && old(self)@.settled[c]
                ==> #[trigger] final(self)@.settled[c],
            r is Err ==> old(self).disk().faulty,
            steps(old(self).disk(), final(self).disk(), |img: Image| keeps(old(self)@, p as int, img)),
    {
        let ghost d0 = self.dev@;
        let ghost v0 = self@;
        let ghost q = |img: Image| keeps(v0, p as int, img);
        if self.failed {
            proof {
                lemma_steps_refl(d0, q);
            }
            return Err(IoError);
        }
        let ghost data = d@;
        let mut x = d;
        self.crc.seal(&mut x);
        let r = self.dev.write(p, x.as_slice());
        self.failed = r.is_err();
        proof {
            let w = d0.media.write(p as int, x@);
            lemma_write_wf(d0.media, p as int, x@);
            lemma_seal_is_sealed(data);
            assert forall|img: Image| #[trigger] self.dev@.media.crash_image(img) implies q(img) by {
                assert(w.crash_image(img));
                assert forall|b: int| 0 <= b < img.len() && b != p && v0.settled[b] implies page_of(#[trigger] img[b])
                    == v0.pages[b] by {
                    assert(w.solid(b));
                    lemma_solid(w, b, img);
                }
            }
            lemma_image_write(d0.media, p as int, x@, self.dev@.media);
            lemma_steps_one(d0, self.dev@, q);
            if r is Ok {
                assert(self@.pages =~= v0.pages.update(p as int, Some(data)));
            }
        }
        r
    }

    /// Settles every page.
    pub fn flush(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).disk().dead == (r is Err),
            r is Ok ==> final(self)@.pages == old(self)@.pages && forall|c: int|
                0 <= c < old(self)@.pages.len() ==> #[trigger] final(self)@.settled[c],
            r is Err ==> old(self).disk().faulty,
            steps(old(self).disk(), final(self).disk(), |img: Image| keeps(old(self)@, -1, img)),
    {
        let ghost d0 = self.dev@;
        let ghost v0 = self@;
        let ghost q = |img: Image| keeps(v0, -1, img);
        if self.failed {
            proof {
                lemma_steps_refl(d0, q);
            }
            return Err(IoError);
        }
        let r = self.dev.flush();
        self.failed = r.is_err();
        proof {
            lemma_flushed(d0.media);
            assert forall|img: Image| #[trigger] self.dev@.media.crash_image(img) implies q(img) by {
                if r is Ok {
                    lemma_flushed_image(d0.media, img);
                } else {
                    assert(d0.media.crash_image(img));
                    lemma_keeps(d0.media, img);
                }
            }
            lemma_image_flush(d0.media, self.dev@.media);
            lemma_steps_one(d0, self.dev@, q);
        }
        r
    }

    /// Gives the device back, to be opened again after a failure.
    pub fn close(self) -> (d: D)
        ensures
            d@ == self.disk(),
    {
        self.dev
    }
}

} // verus!
