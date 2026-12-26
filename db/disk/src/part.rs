//! A range of a device's blocks, so that a log and a page file can share one device. `Part` is only the two numbers; the
//! device is passed to each call. What a call does is said of the whole device: the part's own blocks satisfy the
//! operation's property, and every other block is left alone, or made durable by a flush.
use crate::disk::*;
use vstd::prelude::*;

verus! {

/// Blocks `lo .. lo + n`.
#[derive(Clone, Copy)]
pub struct Part {
    pub lo: u64,
    pub n: u64,
}

impl Part {
    /// The part's blocks of `img`.
    pub open spec fn cut(self, img: Image) -> Image {
        img.subrange(self.lo as int, self.lo + self.n)
    }

    /// What the device holds there.
    pub open spec fn on(self, d: DiskState) -> Media {
        self.of(d.media)
    }

    pub open spec fn of(self, m: Media) -> Media {
        Media {
            cur: self.cut(m.cur),
            may: m.may.subrange(self.lo as int, self.lo + self.n),
            loose: m.loose.subrange(self.lo as int, self.lo + self.n),
        }
    }

    pub open spec fn has(self, b: int) -> bool {
        self.lo <= b < self.lo + self.n
    }

    /// The part is on the device, and the device can be used.
    pub open spec fn ready(self, d: DiskState) -> bool {
        d.ready() && self.lo + self.n <= d.blocks()
    }

    /// Outside the part `img` is what a crash at `m` can leave.
    pub open spec fn beside(self, m: Media, img: Image) -> bool {
        &&& img.len() == m.may.len()
        &&& forall|b: int| 0 <= b < img.len() && !self.has(b) ==> block_image(m.may[b], #[trigger] img[b])
    }

    /// Outside the part nothing was written: a crash leaves no more than before, and unless the device died the contents
    /// are the same.
    pub open spec fn spares(self, a: DiskState, b: DiskState) -> bool {
        &&& forall|x: int| 0 <= x < a.media.may.len() && !self.has(x) ==> #[trigger] tamer(a.media, b.media, x)
        &&& !b.dead ==> forall|x: int|
            0 <= x < a.blocks() && !self.has(x) ==> #[trigger] b.media.cur[x] == a.media.cur[x] && b.media.loose[x] == a.media.loose[x]
    }

    /// `disk::steps` for an operation on the part: a crash inside it leaves an image whose blocks there satisfy `p`, and
    /// whose other blocks a crash before it could have left.
    pub open spec fn steps(self, a: DiskState, b: DiskState, p: spec_fn(Image) -> bool) -> bool {
        &&& steps(a, b, |img: Image| p(self.cut(img)) && self.beside(a.media, img))
        &&& self.within(a, b, p)
        &&& self.spares(a, b)
        &&& b.media.may.len() == a.media.may.len()
        &&& !b.dead ==> self.ready(b)
    }

    /// The same of the part alone: a crash leaves of it an image that satisfies `p`.
    pub open spec fn within(self, a: DiskState, b: DiskState, p: spec_fn(Image) -> bool) -> bool {
        forall|t: int, img: Image|
            a.trace.len() <= t < b.trace.len() && #[trigger] self.of(b.trace[t]).crash_image(img) ==> #[trigger] p(img)
    }

    /// Every block of this part is as in `a`, or durable.
    pub open spec fn calm(self, a: DiskState, b: DiskState) -> bool {
        &&& self.on(b).cur == self.on(a).cur
        &&& self.on(b).loose == self.on(a).loose
        &&& self.ready(b)
        &&& b.media.may.len() == a.media.may.len()
        &&& forall|x: int| self.has(x) ==> #[trigger] tamer(a.media, b.media, x)
    }

    pub open spec fn apart(self, o: Part) -> bool {
        self.lo + self.n <= o.lo || o.lo + o.n <= self.lo
    }

    pub fn read<D: Disk>(&self, dev: &D, b: u64) -> (r: Result<Vec<u8>, IoError>)
        requires
            self.ready(dev@),
            b < self.n,
        ensures
            r matches Ok(d) ==> exists|x: Seq<u8>| #[trigger] self.on(dev@).shows(b as int, x) && near(x, d@),
            r matches Ok(d) ==> !dev@.faulty ==> self.on(dev@).shows(b as int, d@),
            r is Err ==> dev@.faulty,
    {
        let _n = dev.blocks();
        let r = dev.read(self.lo + b);
        proof {
            assert forall|x: Seq<u8>| #[trigger] dev@.media.shows(self.lo + b, x) implies self.on(dev@).shows(b as int, x) by {}
        }
        r
    }

    pub fn write<D: Disk>(&self, dev: &mut D, b: u64, data: &[u8]) -> (r: Result<(), IoError>)
        requires
            self.ready(old(dev)@),
            b < self.n,
            data@.len() == BLOCK,
        ensures
            self.moved(old(dev)@, final(dev)@),
            self.on(final(dev)@).may == self.on(old(dev)@).write(b as int, data@).may,
            final(dev)@.dead == (r is Err),
            r is Ok ==> self.on(final(dev)@) == self.on(old(dev)@).write(b as int, data@),
            r is Ok ==> self.ready(final(dev)@),
            r is Err ==> old(dev)@.faulty,
    {
        let ghost a = dev@;
        let _n = dev.blocks();
        let x = self.lo + b;
        proof {
            lemma_write_wf(a.media, x as int, data@);
        }
        let r = dev.write(x, data);
        proof {
            lemma_image_write(a.media, x as int, data@, dev@.media);
            let (w, b) = (a.media.write(x as int, data@), dev@);
            lemma_image_write(a.media, x as int, data@, b.media);
            assert(b.media.may.len() == a.media.may.len());
            assert forall|y: int| 0 <= y < a.media.may.len() && !self.has(y) implies #[trigger] tamer(a.media, b.media, y) by {
                assert(b.media.may[y] == a.media.may[y]);
            }
            assert(self.on(b).may =~= self.on(a).write(x - self.lo, data@).may);
            if r is Ok {
                assert(self.on(b).cur =~= self.on(a).write(x - self.lo, data@).cur);
                assert(self.on(b).loose =~= self.on(a).write(x - self.lo, data@).loose);
            }
        }
        r
    }

    pub fn flush<D: Disk>(&self, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            self.ready(old(dev)@),
        ensures
            self.moved(old(dev)@, final(dev)@),
            final(dev)@.dead == (r is Err),
            r is Ok ==> final(dev)@.media == old(dev)@.media.flushed(),
            r is Ok ==> self.on(final(dev)@) == self.on(old(dev)@).flushed(),
            r is Ok ==> self.ready(final(dev)@),
            r is Err ==> self.on(final(dev)@).may == self.on(old(dev)@).may && old(dev)@.faulty,
    {
        let ghost a = dev@;
        let r = dev.flush();
        proof {
            let b = dev@;
            lemma_image_flush(a.media, b.media);
            if r is Ok {
                lemma_flushed(a.media);
                assert(self.on(b).may =~= self.on(a).flushed().may);
                assert(self.on(b) == self.on(a).flushed());
                assert forall|y: int| 0 <= y < a.media.may.len() && !self.has(y) implies #[trigger] tamer(a.media, b.media, y) by {
                    assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] b.media.may[y][i]).subset_of(a.media.may[y][i]) by {
                        assert(a.media.may[y][i].contains(a.media.cur[y][i]));
                    }
                }
            } else {
                assert forall|y: int| 0 <= y < a.media.may.len() && !self.has(y) implies #[trigger] tamer(a.media, b.media, y) by {
                }
            }
        }
        r
    }

    /// One call to the device, on this part.
    pub open spec fn moved(self, a: DiskState, b: DiskState) -> bool {
        &&& b.trace == a.trace.push(b.media)
        &&& b.blocks() == a.blocks()
        &&& b.media.may.len() == a.media.may.len()
        &&& b.faulty == a.faulty
        &&& b.media.some_image()
        &&& self.spares(a, b)
    }

    // --- lemmas ---

    pub proof fn lemma_wf(self, d: DiskState)
        requires
            self.ready(d),
        ensures
            self.on(d).wf(),
            self.on(d).cur.len() == self.n,
    {
        let m = self.on(d);
        assert forall|b: int, i: int| 0 <= b < m.cur.len() && 0 <= i < BLOCK implies (#[trigger] m.may[b][i]).contains(
            m.cur[b][i],
        ) by {
            assert(d.media.may[self.lo + b][i].contains(d.media.cur[self.lo + b][i]));
        }
    }

    /// A weaker property of the same steps.
    pub proof fn lemma_steps_weaken(self, a: DiskState, b: DiskState, p: spec_fn(Image) -> bool, q: spec_fn(Image) -> bool)
        requires
            self.steps(a, b, p),
            forall|img: Image| #[trigger] p(img) ==> q(img),
        ensures
            self.steps(a, b, q),
    {
        let r = |img: Image| p(self.cut(img)) && self.beside(a.media, img);
        assert forall|t: int, img: Image|
            a.trace.len() <= t < b.trace.len() && #[trigger] b.trace[t].crash_image(img) implies q(self.cut(img)) && self.beside(
            a.media,
            img,
        ) by {
            assert(r(img));
        }
        assert forall|t: int, img: Image|
            a.trace.len() <= t < b.trace.len() && #[trigger] self.of(b.trace[t]).crash_image(img) implies #[trigger] q(img) by {
            assert(p(img));
        }
        lemma_steps_weaken(a, b, r, |img: Image| q(self.cut(img)) && self.beside(a.media, img));
    }

    /// What was durable stays so, and what a read can show stays the same.
    pub proof fn lemma_calm(self, a: DiskState, b: DiskState)
        requires
            self.ready(a),
            self.calm(a, b),
        ensures
            self.on(b).wf(),
            forall|x: int| 0 <= x < self.n && self.on(a).solid(x) ==> #[trigger] self.on(b).solid(x),
            forall|x: int| 0 <= x < self.n && self.on(a).loose[x] ==> #[trigger] self.on(b).may[x] == self.on(a).may[x],
    {
        self.lemma_wf(b);
        assert forall|x: int| 0 <= x < self.n && self.on(a).loose[x] implies #[trigger] self.on(b).may[x] == self.on(a).may[x] by {
            assert(tamer(a.media, b.media, self.lo + x));
        }
        assert forall|x: int| 0 <= x < self.n && self.on(a).solid(x) implies #[trigger] self.on(b).solid(x) by {
            assert(tamer(a.media, b.media, self.lo + x));
            assert forall|i: int| 0 <= i < BLOCK implies #[trigger] self.on(b).may[x][i] == set![self.on(b).cur[x][i]] by {
                assert(b.media.may[self.lo + x][i].subset_of(a.media.may[self.lo + x][i]));
                assert(self.on(a).may[x][i] == set![self.on(a).cur[x][i]]);
                assert(self.on(b).may[x][i].contains(self.on(b).cur[x][i]));
                assert(self.on(b).may[x][i] =~= set![self.on(b).cur[x][i]]);
            }
        }
    }

    /// So a crash later leaves nothing one before could not.
    pub proof fn lemma_calm_image(self, a: DiskState, b: DiskState)
        requires
            self.ready(a),
            self.calm(a, b),
        ensures
            forall|x: Image| #[trigger] self.on(b).crash_image(x) ==> self.on(a).crash_image(x),
    {
        assert forall|x: Image| #[trigger] self.on(b).crash_image(x) implies self.on(a).crash_image(x) by {
            assert forall|y: int| 0 <= y < x.len() implies block_image(self.on(a).may[y], #[trigger] x[y]) by {
                assert(block_image(self.on(b).may[y], x[y]));
                assert(tamer(a.media, b.media, self.lo + y));
                assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] self.on(a).may[y][i]).contains(x[y][i]) by {
                    assert(b.media.may[self.lo + y][i].subset_of(a.media.may[self.lo + y][i]));
                    assert(self.on(b).may[y][i].contains(x[y][i]));
                }
            }
        }
    }

    /// Work on `self` leaves a part beside it calm.
    pub proof fn lemma_apart(self, o: Part, a: DiskState, b: DiskState)
        requires
            self.apart(o),
            self.spares(a, b),
            b.blocks() == a.blocks(),
            b.media.may.len() == a.media.may.len(),
            b.ready(),
            o.ready(a),
        ensures
            o.calm(a, b),
    {
        assert forall|x: int| 0 <= x < o.n implies o.on(b).cur[x] == o.on(a).cur[x] && o.on(b).loose[x] == o.on(a).loose[x] by {
            assert(b.media.cur[o.lo + x] == a.media.cur[o.lo + x]);
        }
        assert(o.on(b).cur =~= o.on(a).cur);
        assert(o.on(b).loose =~= o.on(a).loose);
    }

    /// The part of what a crash leaves is what a crash leaves of the part.
    pub proof fn lemma_cut(self, m: Media, img: Image)
        requires
            m.crash_image(img),
            self.lo + self.n <= m.may.len(),
        ensures
            self.of(m).crash_image(self.cut(img)),
            self.beside(m, img),
    {
        let (o, x) = (self.of(m), self.cut(img));
        assert forall|b: int| 0 <= b < x.len() implies block_image(o.may[b], #[trigger] x[b]) by {
            assert(x[b] == img[self.lo + b]);
        }
    }

    /// This part, numbered from the start of `o`.
    pub open spec fn within_part(self, o: Part) -> Part {
        Part { lo: (self.lo - o.lo) as u64, n: self.n }
    }

    /// What was done on a part of `o` was done on `o`.
    pub proof fn lemma_widen(self, o: Part, a: DiskState, b: DiskState, p: spec_fn(Image) -> bool, q: spec_fn(Image) -> bool)
        requires
            o.lo <= self.lo,
            self.lo + self.n <= o.lo + o.n,
            o.ready(a),
            self.steps(a, b, p),
            forall|x: Image| #[trigger] p(self.within_part(o).cut(x)) && self.within_part(o).beside(o.on(a), x) ==> q(x),
        ensures
            o.steps(a, b, q),
    {
        let r = self.within_part(o);
        let w = |img: Image| p(self.cut(img)) && self.beside(a.media, img);
        let v = |img: Image| q(o.cut(img)) && o.beside(a.media, img);
        assert forall|img: Image| #[trigger] w(img) implies v(img) by {
            assert(r.cut(o.cut(img)) =~= self.cut(img));
            assert(r.beside(o.on(a), o.cut(img))) by {
                assert forall|x: int| 0 <= x < o.n && !r.has(x) implies block_image(o.on(a).may[x], #[trigger] o.cut(img)[x]) by {
                    assert(block_image(a.media.may[o.lo + x], img[o.lo + x]));
                }
            }
        }
        lemma_steps_weaken(a, b, w, v);
        assert forall|t: int, img: Image|
            a.trace.len() <= t < b.trace.len() && #[trigger] o.of(b.trace[t]).crash_image(img) implies #[trigger] q(img) by {
            let m = b.trace[t];
            assert(m.some_image());
            let z = choose|z: Image| #[trigger] m.crash_image(z);
            assert(w(z));
            let y = Seq::new(z.len(), |x: int| if o.has(x) { img[x - o.lo] } else { z[x] });
            assert(m.crash_image(y)) by {
                assert forall|x: int| 0 <= x < y.len() implies block_image(m.may[x], #[trigger] y[x]) by {
                    if o.has(x) {
                        assert(block_image(o.of(m).may[x - o.lo], img[x - o.lo]));
                    } else {
                        assert(block_image(m.may[x], z[x]));
                    }
                }
            }
            assert(w(y));
            assert(o.cut(y) =~= img);
        }
    }

    pub proof fn lemma_steps_refl(self, a: DiskState, p: spec_fn(Image) -> bool)
        requires
            !a.dead ==> self.ready(a),
        ensures
            self.steps(a, a, p),
    {
        lemma_steps_refl(a, |img: Image| p(self.cut(img)) && self.beside(a.media, img));
    }

    pub proof fn lemma_steps_one(self, a: DiskState, b: DiskState, p: spec_fn(Image) -> bool)
        requires
            self.ready(a),
            self.moved(a, b),
            !b.dead ==> b.media.wf(),
            forall|img: Image| #[trigger] self.on(b).crash_image(img) ==> p(img),
        ensures
            self.steps(a, b, p),
    {
        let q = |img: Image| p(self.cut(img)) && self.beside(a.media, img);
        assert forall|img: Image| #[trigger] b.media.crash_image(img) implies q(img) by {
            self.lemma_cut(b.media, img);
            assert(self.on(b).crash_image(self.cut(img)));
            assert(p(self.cut(img)));
            self.lemma_beside(a, b, img);
        }
        lemma_steps_one(a, b, q);
    }

    proof fn lemma_beside(self, a: DiskState, b: DiskState, img: Image)
        requires
            self.spares(a, b),
            b.media.may.len() == a.media.may.len(),
            self.beside(b.media, img),
        ensures
            self.beside(a.media, img),
    {
        assert forall|x: int| 0 <= x < img.len() && !self.has(x) implies block_image(a.media.may[x], #[trigger] img[x]) by {
            assert(tamer(a.media, b.media, x));
            assert(block_image(b.media.may[x], img[x]));
            assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] a.media.may[x][i]).contains(img[x][i]) by {
                assert(b.media.may[x][i].subset_of(a.media.may[x][i]));
                assert(b.media.may[x][i].contains(img[x][i]));
            }
        }
    }

    pub proof fn lemma_steps_trans(self, a: DiskState, b: DiskState, c: DiskState, p: spec_fn(Image) -> bool)
        requires
            self.steps(a, b, p),
            self.steps(b, c, p),
            !b.dead,
        ensures
            self.steps(a, c, p),
    {
        let q = |img: Image| p(self.cut(img)) && self.beside(a.media, img);
        let r = |img: Image| p(self.cut(img)) && self.beside(b.media, img);
        assert forall|t: int, img: Image|
            a.trace.len() <= t < c.trace.len() && #[trigger] self.of(c.trace[t]).crash_image(img) implies #[trigger] p(img) by {
            if t < b.trace.len() {
                assert(c.trace.take(b.trace.len() as int)[t] == c.trace[t]);
            }
        }
        assert forall|t: int, img: Image|
            b.trace.len() <= t < c.trace.len() && #[trigger] c.trace[t].crash_image(img) implies #[trigger] q(img) by {
            assert(r(img));
            self.lemma_beside(a, b, img);
        }
        lemma_steps_trans(a, b, c, q);
        assert forall|x: int| 0 <= x < a.media.may.len() && !self.has(x) implies #[trigger] tamer(a.media, c.media, x) by {
            assert(tamer(a.media, b.media, x) && tamer(b.media, c.media, x));
            assert(b.media.cur[x] == a.media.cur[x]);
            lemma_tamer(a.media, b.media, c.media, x);
        }
        if !c.dead {
            assert forall|x: int| 0 <= x < a.blocks() && !self.has(x) implies #[trigger] c.media.cur[x] == a.media.cur[x]
                && c.media.loose[x] == a.media.loose[x] by {
                assert(b.media.cur[x] == a.media.cur[x]);
            }
        }
    }
}

/// `steps` with this says only that the other blocks were left alone.
pub open spec fn any() -> spec_fn(Image) -> bool {
    |img: Image| true
}

/// A crash at `b` leaves of block `x` no more than one at `a`, and the same if the block is loose.
pub open spec fn tamer(a: Media, b: Media, x: int) -> bool {
    &&& forall|i: int| 0 <= i < BLOCK ==> (#[trigger] b.may[x][i]).subset_of(a.may[x][i])
    &&& a.loose[x] ==> b.may[x] == a.may[x]
}

pub proof fn lemma_tamer(a: Media, b: Media, c: Media, x: int)
    requires
        tamer(a, b, x),
        tamer(b, c, x),
        b.loose[x] == a.loose[x],
    ensures
        tamer(a, c, x),
{
    assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] c.may[x][i]).subset_of(a.may[x][i]) by {
        assert(b.may[x][i].subset_of(a.may[x][i]));
    }
}

} // verus!
