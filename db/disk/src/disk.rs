//! The block device. Everything assumed of the hardware and the OS is the contract of `Disk`; docs/db/TRUSTED.md says it
//! in words.
use vstd::prelude::*;

verus! {

/// Bytes in a block.
pub const BLOCK: usize = 4096;

/// The contents of a whole device, block by block.
pub type Image = Seq<Seq<u8>>;

/// The bytes a device holds: `cur` is what a read returns now, and `may[b][i]` every value byte `i` of block `b` can
/// have after a crash at this moment. Each byte falls on its own, so a write can be torn anywhere and writes can reach
/// the medium in any order.
///
/// `loose` blocks were not written since a crash. What was in flight then may lie on the medium half programmed: each read
/// of such a byte gives any of the values the crash could leave, not always the same, and a flush settles nothing. `cur` is
/// then only one of them.
pub ghost struct Media {
    pub cur: Image,
    pub may: Seq<Seq<Set<u8>>>,
    pub loose: Seq<bool>,
}

impl Media {
    pub open spec fn wf(self) -> bool {
        &&& self.may.len() == self.cur.len()
        &&& self.loose.len() == self.cur.len()
        &&& forall|b: int| 0 <= b < self.cur.len() ==> (#[trigger] self.cur[b]).len() == BLOCK
        &&& forall|b: int| 0 <= b < self.may.len() ==> (#[trigger] self.may[b]).len() == BLOCK
        &&& forall|b: int, i: int|
            0 <= b < self.cur.len() && 0 <= i < BLOCK ==> (#[trigger] self.may[b][i]).contains(self.cur[b][i])
    }

    /// `img` can be the contents after a crash at this moment.
    pub open spec fn crash_image(self, img: Image) -> bool {
        &&& img.len() == self.may.len()
        &&& forall|b: int| 0 <= b < img.len() ==> block_image(self.may[b], #[trigger] img[b])
    }

    /// A crash at this moment leaves something. True of every state a device enters; said, so that what is promised of all
    /// images is not a promise about none.
    pub open spec fn some_image(self) -> bool {
        exists|img: Image| #[trigger] self.crash_image(img)
    }

    /// Block `b` is durable: a crash leaves it as it is.
    pub open spec fn solid(self, b: int) -> bool {
        forall|i: int| 0 <= i < BLOCK ==> #[trigger] self.may[b][i] == set![self.cur[b][i]]
    }

    /// The medium may show `x` when block `b` is read.
    pub open spec fn shows(self, b: int, x: Seq<u8>) -> bool {
        if self.loose[b] {
            block_image(self.may[b], x)
        } else {
            x == self.cur[b]
        }
    }

    /// Every read of block `b` finds the same.
    pub open spec fn firm(self, b: int) -> bool {
        !self.loose[b] || self.solid(b)
    }

    /// After writing `data` to block `b`, with nothing made durable.
    pub open spec fn write(self, b: int, data: Seq<u8>) -> Media {
        Media {
            cur: self.cur.update(b, data),
            may: self.may.update(b, Seq::new(BLOCK as nat, |i: int| self.may[b][i].insert(data[i]))),
            loose: self.loose.update(b, false),
        }
    }

    /// After a flush: what was written is durable.
    pub open spec fn flushed(self) -> Media {
        Media {
            cur: self.cur,
            may: Seq::new(
                self.cur.len(),
                |b: int|
                    if self.loose[b] {
                        self.may[b]
                    } else {
                        Seq::new(BLOCK as nat, |i: int| set![self.cur[b][i]])
                    },
            ),
            loose: self.loose,
        }
    }

    /// `post` can be the device found after a crash at this moment. It need not be durable yet: after a crash of the
    /// process alone the OS still holds writes that a later power failure can lose. Any block of it may be `loose`.
    pub open spec fn crashes_to(self, post: Media) -> bool {
        &&& post.wf()
        &&& post.may.len() == self.may.len()
        &&& forall|b: int, i: int|
            0 <= b < self.may.len() && 0 <= i < BLOCK ==> (#[trigger] post.may[b][i]).subset_of(self.may[b][i])
    }
}

/// Each byte of `x` is one the crash can leave there.
pub open spec fn block_image(may: Seq<Set<u8>>, x: Seq<u8>) -> bool {
    &&& x.len() == BLOCK
    &&& forall|i: int| 0 <= i < BLOCK ==> (#[trigger] may[i]).contains(x[i])
}

/// `got` is `x` except in at most 4 consecutive bytes.
pub open spec fn near(x: Seq<u8>, got: Seq<u8>) -> bool {
    &&& got.len() == x.len()
    &&& exists|k: int| #[trigger] near_at(x, got, k)
}

/// `got` is `x` outside bytes `k .. k + 4`.
pub open spec fn near_at(x: Seq<u8>, got: Seq<u8>, k: int) -> bool {
    0 <= k && forall|i: int| 0 <= i < x.len() && !(k <= i < k + 4) ==> #[trigger] got[i] == x[i]
}

/// The ghost state of a device.
pub ghost struct DiskState {
    pub media: Media,
    /// An earlier write or flush failed. What a later flush would mean is then unknown (Linux drops the failed pages'
    /// dirty bits), so a dead device takes no more calls and must be opened afresh.
    pub dead: bool,
    /// The device may report errors or return damaged reads. Constant over a device's life.
    pub faulty: bool,
    /// Every state the device entered, oldest first: one per write or flush, failed ones included.
    pub trace: Seq<Media>,
}

impl DiskState {
    /// Usable: well formed and not dead.
    pub open spec fn ready(self) -> bool {
        self.media.wf() && !self.dead
    }

    pub open spec fn blocks(self) -> nat {
        self.media.cur.len()
    }
}

/// Going from `pre` to `post` on one device, a crash after any step leaves an image that satisfies `p`, and `post` is the
/// state after the last step. This is how every operation of this crate states what a crash in the middle of it does.
pub open spec fn steps(pre: DiskState, post: DiskState, p: spec_fn(Image) -> bool) -> bool {
    &&& post.blocks() == pre.blocks()
    &&& post.faulty == pre.faulty
    &&& pre.trace.len() <= post.trace.len()
    &&& post.trace.take(pre.trace.len() as int) == pre.trace
    &&& post.media == (if post.trace.len() == pre.trace.len() {
        pre.media
    } else {
        post.trace.last()
    })
    &&& forall|t: int| pre.trace.len() <= t < post.trace.len() ==> (#[trigger] post.trace[t]).some_image()
    &&& forall|t: int, img: Image|
        pre.trace.len() <= t < post.trace.len() && #[trigger] post.trace[t].crash_image(img) ==> #[trigger] p(img)
}

/// Writes and flushes between `a` and `b`.
pub open spec fn calls(a: DiskState, b: DiskState) -> int {
    b.trace.len() - a.trace.len()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IoError;

/// A device of fixed size.
pub trait Disk: Sized {
    spec fn view(&self) -> DiskState;

    fn blocks(&self) -> (n: u64)
        ensures
            n == self@.blocks(),
    ;

    /// Reads block `b`. The device reports what it knows it cannot read; damage it does not notice stays within 4
    /// consecutive bytes of the block.
    fn read(&self, b: u64) -> (r: Result<Vec<u8>, IoError>)
        requires
            self@.ready(),
            b < self@.blocks(),
        ensures
            r matches Ok(d) ==> exists|x: Seq<u8>| #[trigger] self@.media.shows(b as int, x) && near(x, d@),
            r matches Ok(d) ==> !self@.faulty ==> self@.media.shows(b as int, d@),
            r is Err ==> self@.faulty,
    ;

    /// Writes block `b`; nothing is durable before a flush.
    fn write(&mut self, b: u64, data: &[u8]) -> (r: Result<(), IoError>)
        requires
            old(self)@.ready(),
            b < old(self)@.blocks(),
            data@.len() == BLOCK,
        ensures
            final(self)@.media.may == old(self)@.media.write(b as int, data@).may,
            final(self)@.trace == old(self)@.trace.push(final(self)@.media),
            final(self)@.faulty == old(self)@.faulty,
            final(self)@.blocks() == old(self)@.blocks(),
            final(self)@.dead == (r is Err),
            r is Ok ==> final(self)@.media == old(self)@.media.write(b as int, data@),
            r is Err ==> old(self)@.faulty,
    ;

    /// Makes every write so far durable. What a crash left in flight and nobody has written since stays as it is.
    fn flush(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self)@.ready(),
        ensures
            final(self)@.trace == old(self)@.trace.push(final(self)@.media),
            final(self)@.faulty == old(self)@.faulty,
            final(self)@.blocks() == old(self)@.blocks(),
            final(self)@.dead == (r is Err),
            r is Ok ==> final(self)@.media == old(self)@.media.flushed(),
            r is Err ==> final(self)@.media.may == old(self)@.media.may && old(self)@.faulty,
    ;
}

pub proof fn lemma_write_wf(m: Media, b: int, data: Seq<u8>)
    requires
        m.wf(),
        0 <= b < m.cur.len(),
        data.len() == BLOCK,
    ensures
        m.write(b, data).wf(),
        forall|c: int| 0 <= c < m.cur.len() && c != b && m.solid(c) ==> #[trigger] m.write(b, data).solid(c),
{
    let w = m.write(b, data);
    assert forall|c: int, i: int| 0 <= c < w.cur.len() && 0 <= i < BLOCK implies (#[trigger] w.may[c][i]).contains(
        w.cur[c][i],
    ) by {
        if c != b {
            assert(m.may[c][i].contains(m.cur[c][i]));
        }
    }
    assert forall|c: int| 0 <= c < m.cur.len() && c != b && m.solid(c) implies #[trigger] w.solid(c) by {
        assert forall|i: int| 0 <= i < BLOCK implies #[trigger] w.may[c][i] == set![w.cur[c][i]] by {
            assert(m.may[c][i] == set![m.cur[c][i]]);
        }
    }
}

pub proof fn lemma_flushed(m: Media)
    requires
        m.wf(),
    ensures
        m.flushed().wf(),
        forall|b: int| 0 <= b < m.cur.len() && m.firm(b) ==> #[trigger] m.flushed().solid(b),
{
    let f = m.flushed();
    assert forall|b: int, i: int| 0 <= b < f.cur.len() && 0 <= i < BLOCK implies (#[trigger] f.may[b][i]).contains(f.cur[b][i]) by {
        assert(m.may[b][i].contains(m.cur[b][i]));
    }
    assert forall|b: int| 0 <= b < f.may.len() implies (#[trigger] f.may[b]).len() == BLOCK by {
        assert(m.may[b].len() == BLOCK);
    }
    assert forall|b: int| 0 <= b < m.cur.len() && m.firm(b) implies #[trigger] f.solid(b) by {
        assert forall|i: int| 0 <= i < BLOCK implies #[trigger] f.may[b][i] == set![f.cur[b][i]] by {
            if m.loose[b] {
                assert(m.may[b][i] == set![m.cur[b][i]]);
            }
        }
    }
}

/// What a read finds, a crash can leave.
pub proof fn lemma_shows(m: Media, b: int, x: Seq<u8>)
    requires
        m.wf(),
        0 <= b < m.cur.len(),
        m.shows(b, x),
    ensures
        block_image(m.may[b], x),
        m.firm(b) ==> x == m.cur[b],
{
    if !m.loose[b] {
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m.may[b][i]).contains(x[i]) by {}
    } else if m.solid(b) {
        assert forall|i: int| 0 <= i < BLOCK implies x[i] == m.cur[b][i] by {
            assert(m.may[b][i].contains(x[i]));
        }
        assert(x =~= m.cur[b]);
    }
}

/// What a read returned is what the medium showed, but for damage.
pub proof fn lemma_read(m: Media, b: int, faulty: bool, got: Seq<u8>) -> (x: Seq<u8>)
    requires
        m.wf(),
        0 <= b < m.cur.len(),
        exists|x: Seq<u8>| #[trigger] m.shows(b, x) && near(x, got),
        !faulty ==> m.shows(b, got),
    ensures
        m.shows(b, x),
        block_image(m.may[b], x),
        m.firm(b) ==> x == m.cur[b],
        near(x, got),
        !faulty ==> got == x,
        x.len() == BLOCK,
{
    let x = if faulty {
        choose|x: Seq<u8>| #[trigger] m.shows(b, x) && near(x, got)
    } else {
        assert(near_at(got, got, 0));
        got
    };
    lemma_shows(m, b, x);
    x
}

/// A crash leaves a solid block as it is.
pub proof fn lemma_solid(m: Media, b: int, img: Image)
    requires
        m.wf(),
        0 <= b < m.cur.len(),
        m.solid(b),
        m.crash_image(img),
    ensures
        img[b] == m.cur[b],
{
    assert(block_image(m.may[b], img[b]));
    assert forall|i: int| 0 <= i < BLOCK implies img[b][i] == m.cur[b][i] by {
        assert(m.may[b][i].contains(img[b][i]));
    }
    assert(img[b] =~= m.cur[b]);
}

/// After a flush a crash leaves nothing it could not leave before.
pub proof fn lemma_flushed_image(m: Media, img: Image)
    requires
        m.wf(),
        m.flushed().crash_image(img),
    ensures
        m.crash_image(img),
{
    let f = m.flushed();
    assert forall|b: int| 0 <= b < img.len() implies block_image(m.may[b], #[trigger] img[b]) by {
        assert(block_image(f.may[b], img[b]));
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m.may[b][i]).contains(img[b][i]) by {
            assert(f.may[b][i].contains(img[b][i]));
            assert(m.may[b][i].contains(m.cur[b][i]));
        }
    }
}

/// The contents now are one possible crash image.
pub proof fn lemma_cur_image(m: Media)
    requires
        m.wf(),
    ensures
        m.crash_image(m.cur),
{
    assert forall|b: int| 0 <= b < m.cur.len() implies block_image(m.may[b], #[trigger] m.cur[b]) by {
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m.may[b][i]).contains(m.cur[b][i]) by {}
    }
}

/// A write, done or failed, leaves a state a crash can strike in.
pub proof fn lemma_image_write(m: Media, b: int, data: Seq<u8>, post: Media)
    requires
        m.wf(),
        0 <= b < m.cur.len(),
        data.len() == BLOCK,
        post.may == m.write(b, data).may,
    ensures
        post.some_image(),
{
    lemma_write_wf(m, b, data);
    lemma_cur_image(m.write(b, data));
    assert(post.crash_image(m.write(b, data).cur));
}

/// So does a flush.
pub proof fn lemma_image_flush(m: Media, post: Media)
    requires
        m.wf(),
        post.may == m.may || post == m.flushed(),
    ensures
        post.some_image(),
{
    lemma_cur_image(m);
    if post.may == m.may {
        assert(post.crash_image(m.cur));
    } else {
        lemma_flushed(m);
        lemma_cur_image(m.flushed());
    }
}

/// What a second crash can leave, the first could: a proof about the images of `m` covers any number of crashes before
/// the next write.
pub proof fn lemma_crash_again(m: Media, post: Media, img: Image)
    requires
        m.crashes_to(post),
        post.crash_image(img),
    ensures
        m.crash_image(img),
{
    assert forall|b: int| 0 <= b < img.len() implies block_image(m.may[b], #[trigger] img[b]) by {
        assert(block_image(post.may[b], img[b]));
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m.may[b][i]).contains(img[b][i]) by {
            assert(post.may[b][i].subset_of(m.may[b][i]));
            assert(post.may[b][i].contains(img[b][i]));
        }
    }
}

pub proof fn lemma_steps_refl(s: DiskState, p: spec_fn(Image) -> bool)
    ensures
        steps(s, s, p),
{
    assert(s.trace.take(s.trace.len() as int) =~= s.trace);
}

pub proof fn lemma_steps_trans(a: DiskState, b: DiskState, c: DiskState, p: spec_fn(Image) -> bool)
    requires
        steps(a, b, p),
        steps(b, c, p),
    ensures
        steps(a, c, p),
{
    assert(c.trace.take(a.trace.len() as int) =~= b.trace.take(a.trace.len() as int));
    assert forall|t: int| a.trace.len() <= t < c.trace.len() implies (#[trigger] c.trace[t]).some_image() by {
        if t < b.trace.len() {
            assert(c.trace.take(b.trace.len() as int)[t] == c.trace[t]);
            assert(b.trace[t].some_image());
        }
    }
    assert forall|t: int, img: Image|
        a.trace.len() <= t < c.trace.len() && #[trigger] c.trace[t].crash_image(img) implies #[trigger] p(img) by {
        if t < b.trace.len() {
            assert(c.trace.take(b.trace.len() as int)[t] == c.trace[t]);
            assert(b.trace[t].crash_image(img));
        }
    }
}

/// One device call.
pub proof fn lemma_steps_one(a: DiskState, b: DiskState, p: spec_fn(Image) -> bool)
    requires
        b.trace == a.trace.push(b.media),
        b.blocks() == a.blocks(),
        b.faulty == a.faulty,
        b.media.some_image(),
        forall|img: Image| #[trigger] b.media.crash_image(img) ==> p(img),
    ensures
        steps(a, b, p),
{
    assert(b.trace.take(a.trace.len() as int) =~= a.trace);
}

/// One more device call at the end: the write of `data` to block `b`, done or failed.
pub proof fn lemma_steps_write(a: DiskState, b: DiskState, c: DiskState, at: int, data: Seq<u8>, p: spec_fn(Image) -> bool)
    requires
        steps(a, b, p),
        b.media.wf(),
        0 <= at < b.blocks(),
        data.len() == BLOCK,
        c.media.may == b.media.write(at, data).may,
        c.trace == b.trace.push(c.media),
        c.blocks() == b.blocks(),
        c.faulty == b.faulty,
        forall|img: Image| #[trigger] c.media.crash_image(img) ==> p(img),
    ensures
        steps(a, c, p),
{
    lemma_image_write(b.media, at, data, c.media);
    lemma_steps_one(b, c, p);
    lemma_steps_trans(a, b, c, p);
}

/// The same for a flush. `p` need only hold of what a crash before it could leave.
pub proof fn lemma_steps_flush(a: DiskState, b: DiskState, c: DiskState, p: spec_fn(Image) -> bool)
    requires
        steps(a, b, p),
        b.media.wf(),
        c.media.may == b.media.may || c.media == b.media.flushed(),
        c.trace == b.trace.push(c.media),
        c.blocks() == b.blocks(),
        c.faulty == b.faulty,
        forall|img: Image| #[trigger] b.media.crash_image(img) ==> p(img),
    ensures
        steps(a, c, p),
{
    lemma_image_flush(b.media, c.media);
    assert forall|img: Image| #[trigger] c.media.crash_image(img) implies p(img) by {
        if c.media.may == b.media.may {
            assert(b.media.crash_image(img));
        } else {
            lemma_flushed_image(b.media, img);
        }
    }
    lemma_steps_one(b, c, p);
    lemma_steps_trans(a, b, c, p);
}

/// A weaker property of the same steps.
pub proof fn lemma_steps_weaken(a: DiskState, b: DiskState, p: spec_fn(Image) -> bool, q: spec_fn(Image) -> bool)
    requires
        steps(a, b, p),
        forall|img: Image| #[trigger] p(img) ==> q(img),
    ensures
        steps(a, b, q),
{
    assert forall|t: int, img: Image|
        a.trace.len() <= t < b.trace.len() && #[trigger] b.trace[t].crash_image(img) implies #[trigger] q(img) by {
        assert(p(img));
    }
}

} // verus!
