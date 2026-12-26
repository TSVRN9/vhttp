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

/// The page in block `b`, if its checksum is right for that place (`stamp`). So a page written to another block is none here
/// (`lemma_misplaced`).
pub open spec fn page_of(b: int, x: Seq<u8>) -> Option<Seq<u8>> {
    if is_stamped(b, x) {
        Some(x.take(PAGE as int))
    } else {
        None
    }
}

pub ghost struct PagesView {
    /// What each page holds; `None` if nothing valid, or if it was in flight at a crash and is not settled.
    pub pages: Seq<Option<Seq<u8>>>,
    /// Whether the page is durable.
    pub settled: Seq<bool>,
    /// What a read can find there, each time anew. Of a page that holds something, only that.
    pub gives: Seq<ISet<Option<Seq<u8>>>>,
}

/// What a read of block `b` can find.
pub open spec fn given(m: Media, b: int) -> ISet<Option<Seq<u8>>> {
    ISet::new(|v: Option<Seq<u8>>| exists|x: Seq<u8>| #[trigger] m.shows(b, x) && page_of(b, x) == v)
}

pub open spec fn pages_view(m: Media) -> PagesView {
    PagesView {
        pages: Seq::new(
            m.cur.len(),
            |b: int|
                if m.firm(b) {
                    page_of(b, m.cur[b])
                } else {
                    None
                },
        ),
        settled: Seq::new(m.cur.len(), |b: int| m.solid(b)),
        gives: Seq::new(m.cur.len(), |b: int| given(m, b)),
    }
}

/// `img` has every settled page of `v`, except perhaps page `skip`.
pub open spec fn keeps(v: PagesView, skip: int, img: Image) -> bool {
    &&& img.len() == v.pages.len()
    &&& forall|b: int| 0 <= b < img.len() && b != skip && v.settled[b] ==> page_of(b, #[trigger] img[b]) == v.pages[b]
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
    assert forall|b: int| 0 <= b < img.len() && m.solid(b) implies page_of(b, #[trigger] img[b]) == page_of(b, m.cur[b]) by {
        lemma_solid(m, b, img);
    }
}

/// A block that can only be read as some page is one page. So a file on which recovery succeeds whatever the crash left has no
/// loose page that matters.
pub proof fn lemma_sure(m: Media, b: int)
    requires
        m.wf(),
        0 <= b < m.cur.len(),
        !given(m, b).contains(None),
    ensures
        pages_view(m).pages[b] is Some,
{
    let x = m.cur[b];
    lemma_cur_image(m);
    assert(m.shows(b, x));
    assert(page_of(b, x) is Some);
    if !m.firm(b) {
        let i = choose|i: int| 0 <= i < BLOCK && #[trigger] m.may[b][i] != set![x[i]];
        assert(m.may[b][i].contains(x[i]));
        if forall|v: u8| m.may[b][i].contains(v) ==> v == x[i] {
            assert(m.may[b][i] =~= set![x[i]]);
        }
        let v = choose|v: u8| m.may[b][i].contains(v) && v != x[i];
        let y = x.update(i, v);
        assert(block_image(m.may[b], x));
        assert(block_image(m.may[b], y)) by {
            assert forall|k: int| 0 <= k < BLOCK implies (#[trigger] m.may[b][k]).contains(y[k]) by {}
        }
        assert(m.shows(b, y));
        assert(page_of(b, y) is Some);
        lemma_stamp_burst(b, x, y, i);
        assert(y[i] == v);
    }
}

/// A read finds something, and of a page that holds something only that.
pub proof fn lemma_given(m: Media, b: int)
    requires
        m.wf(),
        0 <= b < m.cur.len(),
    ensures
        given(m, b).contains(page_of(b, m.cur[b])),
        pages_view(m).pages[b] is Some ==> forall|v: Option<Seq<u8>>| #[trigger] given(m, b).contains(v) ==> v
            == pages_view(m).pages[b],
{
    lemma_cur_image(m);
    assert(m.shows(b, m.cur[b]));
    assert forall|v: Option<Seq<u8>>| pages_view(m).pages[b] is Some && #[trigger] given(m, b).contains(v) implies v
        == pages_view(m).pages[b] by {
        let x = choose|x: Seq<u8>| #[trigger] m.shows(b, x) && page_of(b, x) == v;
        lemma_shows(m, b, x);
    }
}

/// A block that is right in one place is refused in every other.
pub proof fn lemma_misplaced(b: int, c: int, x: Seq<u8>)
    requires
        page_of(b, x) is Some,
        b != c,
        0 <= b <= u32::MAX,
        0 <= c <= u32::MAX,
    ensures
        page_of(c, x) is None,
{
    if is_stamped(c, x) {
        lemma_place(b, c, x);
    }
}

/// Block `b` reads the same on two media that hold the same there.
proof fn lemma_same_given(m: Media, n: Media, b: int)
    requires
        n.cur[b] == m.cur[b],
        n.loose[b] == m.loose[b],
        m.loose[b] ==> n.may[b] == m.may[b],
    ensures
        given(n, b) == given(m, b),
        pages_view(m).pages.len() > b >= 0 && pages_view(n).pages.len() > b ==> pages_view(n).pages[b] == pages_view(m).pages[b],
{
    assert forall|x: Seq<u8>| m.shows(b, x) == #[trigger] n.shows(b, x) by {}
    assert(given(n, b) =~= given(m, b)) by {
        assert forall|v: Option<Seq<u8>>| given(n, b).contains(v) == given(m, b).contains(v) by {
            if given(n, b).contains(v) {
                let x = choose|x: Seq<u8>| #[trigger] n.shows(b, x) && page_of(b, x) == v;
                assert(m.shows(b, x));
            }
            if given(m, b).contains(v) {
                let x = choose|x: Seq<u8>| #[trigger] m.shows(b, x) && page_of(b, x) == v;
                assert(n.shows(b, x));
            }
        }
    }
    if m.loose[b] {
        assert(n.solid(b) == m.solid(b)) by {
            if m.solid(b) {
                assert forall|i: int| 0 <= i < BLOCK implies #[trigger] n.may[b][i] == set![n.cur[b][i]] by {
                    assert(m.may[b][i] == set![m.cur[b][i]]);
                }
            }
            if n.solid(b) {
                assert forall|i: int| 0 <= i < BLOCK implies #[trigger] m.may[b][i] == set![m.cur[b][i]] by {
                    assert(n.may[b][i] == set![n.cur[b][i]]);
                }
            }
        }
    }
}

/// The page in what a read of block `x` returned, `None` if it is damaged.
fn check_page(crc: &Crc, b: u64, d: Vec<u8>, Ghost(x): Ghost<Seq<u8>>) -> (r: Option<Vec<u8>>)
    requires
        crc.inv(),
        x.len() == BLOCK,
        near(x, d@),
    ensures
        r matches Some(p) ==> p@.len() == PAGE && (page_of(b as int, x) matches Some(y) ==> p@ == y),
        r is None ==> d@ != x || page_of(b as int, x) is None,
        r is Some ==> d@ != x || page_of(b as int, x) is Some,
{
    let mut d = d;
    assert(d@.take(BLOCK as int) =~= d@);
    if !crc.check_at(b, d.as_slice(), BLOCK) {
        return None;
    }
    proof {
        if is_stamped(b as int, x) {
            let k = choose|k: int| #[trigger] near_at(x, d@, k);
            lemma_stamp_burst(b as int, x, d@, k);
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
            self.on(d).gives.len() == self.part().n,
            forall|p: int| 0 <= p < self.part().n ==> #[trigger] self.on(d).gives[p].contains(self.on(d).pages[p]),
            forall|p: int| 0 <= p < self.part().n && self.on(d).pages[p] is Some ==> forall|v: Option<Seq<u8>>| #[trigger]
                self.on(d).gives[p].contains(v) ==> v == self.on(d).pages[p],
            forall|img: Image| #[trigger] self.part().on(d).crash_image(img) ==> keeps(self.on(d), -1, img),
    {
        self.part.lemma_wf(d);
        assert forall|p: int| 0 <= p < self.part().n implies #[trigger] self.on(d).gives[p].contains(self.on(d).pages[p]) by {
            lemma_given(self.part().on(d), p);
            if self.on(d).pages[p] is None && !given(self.part().on(d), p).contains(None) {
                lemma_sure(self.part().on(d), p);
            }
        }
        assert forall|p: int, v: Option<Seq<u8>>| 0 <= p < self.part().n && self.on(d).pages[p] is Some && #[trigger]
            self.on(d).gives[p].contains(v) implies v == self.on(d).pages[p] by {
            lemma_given(self.part().on(d), p);
        }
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
            !b.dead ==> self.on(b).pages == self.on(a).pages && self.on(b).gives == self.on(a).gives,
            !b.dead ==> forall|p: int| 0 <= p < self.on(a).settled.len() && self.on(a).settled[p] ==> #[trigger] self.on(b).settled[p],
    {
        if b.dead {
            return;
        }
        self.part.lemma_wf(a);
        self.part.lemma_calm(a, b);
        assert forall|p: int| 0 <= p < self.part().n implies self.on(b).pages[p] == self.on(a).pages[p] && self.on(b).gives[p]
            == self.on(a).gives[p] by {
            lemma_same_given(self.part().on(a), self.part().on(b), p);
        }
        assert(self.on(b).pages =~= self.on(a).pages);
        assert(self.on(b).gives =~= self.on(a).gives);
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
            r matches Ok(d) ==> dev@.faulty || self.on(dev@).gives[p as int].contains(Some(d@)),
            r matches Err(PageError::Io) ==> dev@.faulty,
            r matches Err(PageError::Corrupt) ==> dev@.faulty || self.on(dev@).gives[p as int].contains(None),
            r matches Err(PageError::Corrupt) ==> dev@.faulty || self.on(dev@).pages[p as int] is None,
    {
        proof {
            self.part.lemma_wf(dev@);
        }
        let d = match self.part.read(dev, p) {
            Ok(d) => d,
            Err(_) => return Err(PageError::Io),
        };
        let ghost m = self.part.on(dev@);
        let ghost x = lemma_read(m, p as int, dev@.faulty, d@);
        proof {
            lemma_given(m, p as int);
            assert(given(m, p as int).contains(page_of(p as int, x)));
        }
        match check_page(&self.crc, p, d, Ghost(x)) {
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
            r is Ok ==> forall|c: int| 0 <= c < self.part().n && c != p ==> #[trigger] self.on(final(dev)@).gives[c]
                == self.on(old(dev)@).gives[c],
            r is Ok ==> forall|c: int| 0 <= c < self.part().n && c != p && self.on(old(dev)@).settled[c]
                ==> #[trigger] self.on(final(dev)@).settled[c],
            r is Err ==> old(dev)@.faulty,
            self.part().steps(old(dev)@, final(dev)@, |img: Image| keeps(self.on(old(dev)@), p as int, img)),
            self.part().moved(old(dev)@, final(dev)@),
            forall|c: int| 0 <= c < self.part().n && c != p ==> #[trigger] self.part().on(final(dev)@).may[c] == self.part().on(old(dev)@).may[c],
    {
        let ghost part = self.part;
        let ghost d0 = dev@;
        let ghost m0 = part.on(d0);
        let ghost v0 = self.on(d0);
        let ghost q = |img: Image| keeps(v0, p as int, img);
        let ghost data = d@;
        let mut x = d;
        self.crc.stamp(p, &mut x);
        proof {
            part.lemma_wf(d0);
        }
        let r = self.part.write(dev, p, x.as_slice());
        proof {
            let w = m0.write(p as int, x@);
            lemma_write_wf(m0, p as int, x@);
            lemma_stamp(p as int, data);
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                assert(w.crash_image(img));
                assert forall|b: int| 0 <= b < img.len() && b != p && v0.settled[b] implies page_of(b, #[trigger] img[b])
                    == v0.pages[b] by {
                    assert(w.solid(b));
                    lemma_solid(w, b, img);
                }
            }
            part.lemma_steps_one(d0, dev@, q);
            if r is Ok {
                assert(w.firm(p as int) && w.cur[p as int] == x@);
                assert(page_of(p as int, x@) == Some(data));
                assert forall|c: int| 0 <= c < self.part().n && c != p implies #[trigger] self.on(dev@).gives[c] == v0.gives[c]
                    && self.on(dev@).pages[c] == v0.pages[c] by {
                    lemma_same_given(m0, w, c);
                }
                assert(self.on(dev@).pages[p as int] == Some(data));
                assert forall|c: int| 0 <= c < self.part().n && c != p implies #[trigger] self.on(dev@).pages[c] == v0.pages[c] by {
                    assert(self.on(dev@).gives[c] == v0.gives[c]);
                }
                assert(self.on(dev@).pages =~= v0.pages.update(p as int, Some(data)));
            }
        }
        r
    }

    /// Settles every page that holds something.
    pub fn flush<D: Disk>(&self, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            self.inv(old(dev)@),
            !old(dev)@.dead,
        ensures
            self.inv(final(dev)@),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) == 1,
            r is Ok ==> self.on(final(dev)@).pages == self.on(old(dev)@).pages && self.on(final(dev)@).gives == self.on(
                old(dev)@,
            ).gives,
            r is Ok ==> forall|c: int| 0 <= c < self.part().n && self.on(old(dev)@).pages[c] is Some ==> #[trigger] self.on(
                final(dev)@,
            ).settled[c],
            r is Err ==> old(dev)@.faulty,
            self.part().steps(old(dev)@, final(dev)@, |img: Image| keeps(self.on(old(dev)@), -1, img)),
            self.part().moved(old(dev)@, final(dev)@),
            forall|img: Image| #[trigger] self.part().on(final(dev)@).crash_image(img) ==> self.part().on(old(dev)@).crash_image(img),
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
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies m0.crash_image(img) && q(img) by {
                if r is Ok {
                    lemma_flushed_image(m0, img);
                }
                assert(m0.crash_image(img));
                lemma_keeps(m0, img);
            }
            if r is Ok {
                assert forall|c: int| 0 <= c < part.n implies self.on(dev@).pages[c] == v0.pages[c] && self.on(dev@).gives[c]
                    == v0.gives[c] by {
                    lemma_same_given(m0, m0.flushed(), c);
                }
                assert(self.on(dev@).pages =~= v0.pages);
                assert(self.on(dev@).gives =~= v0.gives);
            }
            part.lemma_steps_one(d0, dev@, q);
        }
        r
    }
}

} // verus!
