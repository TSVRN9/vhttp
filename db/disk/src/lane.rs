//! What a device holds of a ring log (`ring`), and how it can be read: the format and the proofs about images.
//!
//! Block 0 says which of blocks 1 and 2 counts; that one says where in the ring the log starts, in which phase, and its generation. The rest is
//! the ring. A block of the log is a `mark` block with its place and its generation in it. The log goes on while blocks are whole and of its
//! generation; it holds what lies up to the last one that ends a commit.
use crate::crc::*;
#[allow(unused_imports)]
use crate::disk::*;
#[cfg(verus_only)]
use crate::journal::next;
#[allow(unused_imports)]
use crate::mark::*;
use crate::wal::*;
use vstd::prelude::*;

verus! {

/// Bytes of records in a block.
pub const LOAD: usize = 3509;

// --- format ---

/// What a block of the log says beside its place and generation: bytes of records, and whether a commit ends with it.
pub ghost struct Blk {
    pub data: Seq<u8>,
    pub last: bool,
}

/// The content of the block at place `p` of the ring.
pub open spec fn text(p: int, g: u32, b: Blk) -> Seq<u8> {
    le32(p as u32) + le32(g) + le32(size_of(b)) + b.data + Seq::new((LOAD - b.data.len()) as nat, |i: int| 0u8)
}

pub open spec fn size_of(b: Blk) -> u32 {
    (2 * b.data.len() + if b.last {
        1int
    } else {
        0
    }) as u32
}

/// A place in the ring and the phase it has there.
#[derive(Clone, Copy)]
pub struct Spot {
    pub p: u64,
    pub t: bool,
}

impl Spot {
    /// `j` blocks further on a ring of `n`; the phase changes where the ring starts again.
    pub open spec fn go(self, j: int, n: int) -> Spot {
        if self.p + j < n {
            Spot { p: (self.p + j) as u64, t: self.t }
        } else {
            Spot { p: (self.p + j - n) as u64, t: !self.t }
        }
    }
}

/// Where a log starts, and its generation.
#[derive(Clone, Copy)]
pub struct Head {
    pub q: Spot,
    pub g: u32,
}

/// Blocks before the ring.
pub const FRONT: u64 = 3;

/// The ring on a part of `n` blocks.
pub open spec fn ring_of(n: int) -> int {
    n - FRONT
}

/// The most blocks a log may have: two of them and one block more fit in the ring. It is what a log of `Journal` has for records on a part as long, so that a
/// file's sizes do not depend on the log it has; a ring could give one block in 1361 more, and one.
pub open spec fn cap_of(n: int) -> int {
    n / 2 - n / 2 / 1361 - 3
}

pub open spec fn sign(t: bool) -> Seq<u8> {
    seq![118u8, 100, 98, 114, 105, 110, 103, 49, if t { 1u8 } else { 0 }]
}

/// The block that says where a log starts.
pub open spec fn slot(h: Head) -> Seq<u8> {
    enc(slot_text(h), false)
}

pub open spec fn slot_text(h: Head) -> Seq<u8> {
    text(h.q.p as int, h.g, Blk { data: sign(h.q.t), last: true })
}

/// Which of the two such blocks counts, in block 0 three times.
pub open spec fn code(v: bool) -> u8 {
    if v {
        0xaa
    } else {
        0x55
    }
}

/// The three copies.
pub open spec fn copy(k: int) -> int {
    8 * k
}

pub open spec fn choice(v: bool) -> Seq<u8> {
    Seq::new(BLOCK as nat, |i: int| if i == 0 || i == 8 || i == 16 { code(v) } else { 0 })
}

/// `x` may be read as `v`: in a crash the copies may have come apart, and then either is right.
pub open spec fn names(x: Seq<u8>, v: bool) -> bool {
    x[0] == code(v) || x[8] == code(v) || x[16] == code(v)
}

pub open spec fn elects(x: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < 3 ==> x[#[trigger] copy(k)] == code(false) || x[copy(k)] == code(true)
}

// --- the log in an image ---

pub open spec fn spot(img: Image, h: Head, j: int) -> Spot {
    h.q.go(j, ring_of(img.len() as int))
}

/// Block `j` of the log.
pub open spec fn block_at(img: Image, h: Head, j: int) -> Seq<u8> {
    img[FRONT + spot(img, h, j).p]
}

/// Block `j` was written as `b` of generation `g`, or is to be, whether it landed or not.
#[verifier::opaque]
pub open spec fn meant(img: Image, h: Head, j: int, g: u32, b: Blk) -> bool {
    &&& b.data.len() <= LOAD
    &&& over(block_at(img, h, j), text(spot(img, h, j).p as int, g, b), spot(img, h, j).t)
}

/// Block `j` may be read as `b` of generation `g`.
#[verifier::opaque]
pub open spec fn seen(img: Image, h: Head, j: int, g: u32, b: Blk) -> bool {
    &&& b.data.len() <= LOAD
    &&& shown(block_at(img, h, j), text(spot(img, h, j).p as int, g, b), spot(img, h, j).t)
}

/// The log may be read as ending before block `j`: that did not land whole, or it begins a later log.
pub open spec fn ends(img: Image, h: Head, j: int) -> bool {
    torn(block_at(img, h, j), spot(img, h, j).t) || exists|b: Blk| seen(img, h, j, next(h.g), b)
}

/// The log is `cs`, as far as it landed.
pub open spec fn aims(img: Image, h: Head, cs: Seq<Blk>) -> bool {
    &&& cs.len() <= cap_of(img.len() as int)
    &&& forall|j: int| 0 <= j < cs.len() ==> meant(img, h, j, h.g, #[trigger] cs[j])
    &&& exists|b: Blk| meant(img, h, cs.len() as int, next(h.g), b)
}

/// The log may be read as `bs`.
pub open spec fn runs(img: Image, h: Head, bs: Seq<Blk>) -> bool {
    &&& bs.len() <= cap_of(img.len() as int)
    &&& forall|j: int| 0 <= j < bs.len() ==> seen(img, h, j, h.g, #[trigger] bs[j])
    &&& ends(img, h, bs.len() as int)
}

/// Up to the last block that ends a commit.
pub open spec fn kept(bs: Seq<Blk>) -> Seq<Blk>
    decreases bs.len(),
{
    if bs.len() == 0 || bs.last().last {
        bs
    } else {
        kept(bs.drop_last())
    }
}

pub open spec fn loads(bs: Seq<Blk>) -> Seq<Seq<u8>> {
    bs.map_values(|b: Blk| b.data)
}

/// The log that starts at `h` can be read, whichever way each block is.
pub open spec fn sound(img: Image, h: Head) -> bool {
    &&& exists|cs: Seq<Blk>| aims(img, h, cs)
    &&& forall|bs: Seq<Blk>| #[trigger] runs(img, h, bs) ==> tells(loads(kept(bs)))
}

/// It may be read as `rs`.
pub open spec fn finds(img: Image, h: Head, rs: Records) -> bool {
    exists|bs: Seq<Blk>| #[trigger] runs(img, h, bs) && stores(loads(kept(bs)), rs) && rs.len() > 0
}

/// Slot `v` says that the log starts at `h`.
pub open spec fn starts_at(img: Image, v: bool, h: Head) -> bool {
    h.q.p < ring_of(img.len() as int) && img[slot_at(v)] == slot(h)
}

pub open spec fn slot_at(v: bool) -> int {
    if v {
        2
    } else {
        1
    }
}

/// Recovery of `img` succeeds.
pub open spec fn ring_good(img: Image) -> bool {
    &&& elects(img[0])
    &&& forall|v: bool| #[trigger] names(img[0], v) ==> exists|h: Head| #[trigger] starts_at(img, v, h) && sound(img, h)
}

/// Recovery of `img` may yield `rs`.
pub open spec fn ring_reads(img: Image, rs: Records) -> bool {
    exists|v: bool, h: Head| #[trigger] names(img[0], v) && #[trigger] starts_at(img, v, h) && finds(img, h, rs)
}

/// Recovery succeeds and yields `a` or `b`.
pub open spec fn ring_yields(img: Image, a: Records, b: Records) -> bool {
    &&& ring_good(img)
    &&& forall|rs: Records| #[trigger] ring_reads(img, rs) ==> rs == a || rs == b
}

/// Whatever a crash at `m` leaves, recovery succeeds.
pub open spec fn ring_sure(m: Media) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> ring_good(img)
}

/// After a crash at `m` recovery may yield `rs`.
pub open spec fn ring_could(m: Media, rs: Records) -> bool {
    exists|base: Image| #[trigger] m.crash_image(base) && ring_reads(base, rs)
}

/// Recovery succeeds and yields `new`, or what it could after a crash at `m`.
pub open spec fn ring_turns(m: Media, new: Records) -> spec_fn(Image) -> bool {
    |img: Image| ring_good(img) && forall|rs: Records| #[trigger] ring_reads(img, rs) ==> rs == new || ring_could(m, rs)
}

/// Recovery succeeds and yields what it could after a crash at `m`.
pub open spec fn ring_reopens(m: Media) -> spec_fn(Image) -> bool {
    |img: Image| ring_good(img) && forall|rs: Records| #[trigger] ring_reads(img, rs) ==> ring_could(m, rs)
}

/// A part of `n` blocks can hold a ring.
pub open spec fn wide(n: int) -> bool {
    8 <= n <= u32::MAX
}

// --- lemmas about the format ---

proof fn lemma_text_front(p: int, g: u32, b: Blk)
    requires
        b.data.len() <= LOAD,
    ensures
        text(p, g, b).len() == TEXT,
        text(p, g, b).subrange(0, 4) == le32(p as u32),
        text(p, g, b).subrange(4, 8) == le32(g),
        text(p, g, b).subrange(8, 12) == le32(size_of(b)),
        text(p, g, b).subrange(12, 12 + b.data.len() as int) == b.data,
{
    let x = text(p, g, b);
    assert(x.subrange(0, 4) =~= le32(p as u32));
    assert(x.subrange(4, 8) =~= le32(g));
    assert(x.subrange(8, 12) =~= le32(size_of(b)));
    assert(x.subrange(12, 12 + b.data.len() as int) =~= b.data);
}

pub proof fn lemma_text(p: int, g: u32, b: Blk)
    requires
        b.data.len() <= LOAD,
    ensures
        text(p, g, b).len() == TEXT,
{
    lemma_text_front(p, g, b);
}

/// A block written for another place, for another generation or with other bytes has another content: what an old block, or one that went elsewhere, says is
/// not mistaken for what belongs there.
pub proof fn lemma_text_inj(p: int, g: u32, b: Blk, q: int, h: u32, c: Blk)
    requires
        b.data.len() <= LOAD,
        c.data.len() <= LOAD,
        0 <= p <= u32::MAX,
        0 <= q <= u32::MAX,
        text(p, g, b) == text(q, h, c),
    ensures
        p == q,
        g == h,
        b == c,
{
    lemma_text_front(p, g, b);
    lemma_text_front(q, h, c);
    lemma_le32_inj(p as u32, q as u32);
    lemma_le32_inj(g, h);
    lemma_le32_inj(size_of(b), size_of(c));
    assert(b.data.len() == c.data.len() && b.last == c.last);
    assert(b.data == c.data);
}

pub proof fn lemma_slot_inj(h: Head, k: Head)
    requires
        h.q.p <= u32::MAX,
        k.q.p <= u32::MAX,
        slot(h) == slot(k),
    ensures
        h == k,
{
    let (b, c) = (Blk { data: sign(h.q.t), last: true }, Blk { data: sign(k.q.t), last: true });
    lemma_text(h.q.p as int, h.g, b);
    lemma_text(k.q.p as int, k.g, c);
    lemma_enc_inj(slot_text(h), slot_text(k), false);
    lemma_text_inj(h.q.p as int, h.g, b, k.q.p as int, k.g, c);
    assert(sign(h.q.t)[8] == sign(k.q.t)[8]);
}

pub proof fn lemma_next(g: u32)
    ensures
        next(g) != g,
{
}

// --- lemmas about spots ---

pub proof fn lemma_spot(q: Spot, j: int, n: int)
    requires
        q.p < n,
        0 <= j < n,
        3 <= n <= u32::MAX,
    ensures
        q.go(j, n).p < n,
        forall|k: int| 0 <= k < n && k != j ==> (#[trigger] q.go(k, n)).p != q.go(j, n).p,
{
}

/// Further on from a block of the ring.
pub proof fn lemma_go(q: Spot, e: int, j: int, n: int)
    requires
        q.p < n,
        0 <= e < n,
        0 <= j < n,
        3 <= n <= u32::MAX,
    ensures
        e + j < n ==> q.go(e, n).go(j, n) == q.go(e + j, n),
        e + j >= n ==> q.go(e, n).go(j, n) == (Spot { p: q.go(e + j - n, n).p, t: !q.go(e + j - n, n).t }),
{
}

// --- lemmas about reading ---

/// What is read of `u` is what was meant by `x`, if they agree where `u` has the right phase, but for 4 bytes.
pub proof fn lemma_agree(u: Image, x: Image, h: Head, j: int, g: u32, b: Blk, f: u32, c: Blk, l: int)
    requires
        wide(u.len() as int),
        x.len() == u.len(),
        h.q.p < ring_of(u.len() as int),
        0 <= j < ring_of(u.len() as int),
        seen(u, h, j, g, b),
        meant(x, h, j, f, c),
        forall|i: int|
            0 <= i < BLOCK && !(l <= i < l + 4) && marked(#[trigger] block_at(u, h, j)[i], spot(u, h, j).t) ==> block_at(x, h, j)[i] == block_at(
                u,
                h,
                j,
            )[i],
    ensures
        g == f,
        b == c,
{
    reveal(seen);
    reveal(meant);
    let q = spot(u, h, j);
    lemma_text(q.p as int, g, b);
    lemma_text(q.p as int, f, c);
    lemma_shown(block_at(u, h, j), block_at(x, h, j), text(q.p as int, g, b), text(q.p as int, f, c), q.t, l);
    lemma_text_inj(q.p as int, g, b, q.p as int, f, c);
}

/// `u` and `x` agree so in blocks `0 .. n` of the log, but for 4 bytes of block `at`.
pub open spec fn like(u: Image, x: Image, h: Head, n: int, at: int, l: int) -> bool {
    &&& x.len() == u.len()
    &&& forall|k: int, i: int|
        0 <= k < n && 0 <= i < BLOCK && !(k == at && l <= i < l + 4) && marked(#[trigger] block_at(u, h, k)[i], spot(u, h, k).t) ==> block_at(x, h, k)[i]
            == block_at(u, h, k)[i]
}

/// So the blocks read of `u` are the first of those meant by `x`.
pub proof fn lemma_reach(u: Image, x: Image, h: Head, bs: Seq<Blk>, cs: Seq<Blk>, n: int, at: int, l: int)
    requires
        wide(u.len() as int),
        h.q.p < ring_of(u.len() as int),
        like(u, x, h, n, at, l),
        0 <= n <= bs.len(),
        bs.len() <= cap_of(u.len() as int),
        forall|j: int| 0 <= j < n ==> seen(u, h, j, h.g, #[trigger] bs[j]),
        aims(x, h, cs),
    ensures
        n <= cs.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] cs[j] == bs[j],
{
    if n > cs.len() {
        let j = cs.len() as int;
        let b = choose|b: Blk| meant(x, h, j, next(h.g), b);
        assert(seen(u, h, j, h.g, bs[j]));
        lemma_agree(u, x, h, j, h.g, bs[j], next(h.g), b, if j == at { l } else { -4 });
        lemma_next(h.g);
    }
    assert forall|j: int| 0 <= j < n implies #[trigger] cs[j] == bs[j] by {
        assert(seen(u, h, j, h.g, bs[j]));
        assert(meant(x, h, j, h.g, cs[j]));
        lemma_agree(u, x, h, j, h.g, bs[j], h.g, cs[j], if j == at { l } else { -4 });
    }
}

/// What is read of an image is the beginning of what was meant.
pub proof fn lemma_prefix(img: Image, h: Head, bs: Seq<Blk>, cs: Seq<Blk>)
    requires
        wide(img.len() as int),
        h.q.p < ring_of(img.len() as int),
        runs(img, h, bs),
        aims(img, h, cs),
    ensures
        bs.len() <= cs.len(),
        bs == cs.take(bs.len() as int),
{
    lemma_reach(img, img, h, bs, cs, bs.len() as int, -1, 0);
    assert(bs =~= cs.take(bs.len() as int));
}

/// A block that landed is not where the log ends.
pub proof fn lemma_no_end(img: Image, h: Head, j: int, b: Blk)
    requires
        wide(img.len() as int),
        h.q.p < ring_of(img.len() as int),
        0 <= j < ring_of(img.len() as int),
        meant(img, h, j, h.g, b),
        !torn(block_at(img, h, j), spot(img, h, j).t),
    ensures
        !ends(img, h, j),
        seen(img, h, j, h.g, b),
{
    lemma_whole_seen(img, h, j, h.g, b);
    if ends(img, h, j) {
        let c = choose|c: Blk| seen(img, h, j, next(h.g), c);
        lemma_agree(img, img, h, j, next(h.g), c, h.g, b, -4);
        lemma_next(h.g);
    }
}

/// A block that landed can be read.
pub proof fn lemma_whole_seen(img: Image, h: Head, j: int, g: u32, b: Blk)
    requires
        meant(img, h, j, g, b),
        !torn(block_at(img, h, j), spot(img, h, j).t),
    ensures
        seen(img, h, j, g, b),
{
    reveal(meant);
    reveal(seen);
    let q = spot(img, h, j);
    lemma_text(q.p as int, g, b);
    lemma_landed(block_at(img, h, j), text(q.p as int, g, b), q.t);
    lemma_clear(text(q.p as int, g, b), q.t);
}

/// A log that is meant can be read.
pub proof fn lemma_some_run(img: Image, h: Head, cs: Seq<Blk>, n: int) -> (bs: Seq<Blk>)
    requires
        wide(img.len() as int),
        h.q.p < ring_of(img.len() as int),
        aims(img, h, cs),
        0 <= n <= cs.len(),
        forall|j: int| 0 <= j < n ==> seen(img, h, j, h.g, #[trigger] cs[j]),
    ensures
        runs(img, h, bs),
    decreases cs.len() - n,
{
    if torn(block_at(img, h, n), spot(img, h, n).t) {
        let bs = cs.take(n);
        assert forall|j: int| 0 <= j < bs.len() implies seen(img, h, j, h.g, #[trigger] bs[j]) by {
            assert(bs[j] == cs[j]);
        }
        bs
    } else if n == cs.len() {
        let b = choose|b: Blk| meant(img, h, n, next(h.g), b);
        lemma_whole_seen(img, h, n, next(h.g), b);
        cs
    } else {
        assert(meant(img, h, n, h.g, cs[n]));
        lemma_whole_seen(img, h, n, h.g, cs[n]);
        lemma_some_run(img, h, cs, n + 1)
    }
}

/// Recovery that succeeds yields something.
pub proof fn lemma_ring_reads(img: Image) -> (rs: Records)
    requires
        wide(img.len() as int),
        ring_good(img),
    ensures
        ring_reads(img, rs),
        rs.len() > 0,
{
    let v = img[0][copy(0)] == code(true);
    assert(copy(0) == 0);
    assert(names(img[0], v));
    let h = choose|h: Head| #[trigger] starts_at(img, v, h) && sound(img, h);
    let cs = choose|cs: Seq<Blk>| aims(img, h, cs);
    let bs = lemma_some_run(img, h, cs, 0);
    assert(tells(loads(kept(bs))));
    let rs = choose|rs: Records| #[trigger] stores(loads(kept(bs)), rs) && rs.len() > 0;
    assert(finds(img, h, rs));
    rs
}

// --- what of a log is kept ---

/// Blocks after which a commit ends with the last or not at all.
pub open spec fn one_batch(cs: Seq<Blk>, e: int) -> bool {
    forall|j: int| e <= j < cs.len() - 1 ==> !(#[trigger] cs[j]).last
}

pub proof fn lemma_kept(cs: Seq<Blk>, e: int, n: int)
    requires
        0 <= e <= n <= cs.len(),
        one_batch(cs, e),
        e == 0 || cs[e - 1].last,
        n < cs.len() || n == e || cs[n - 1].last,
    ensures
        kept(cs.take(n)) == cs.take(if n == cs.len() { n } else { e }),
    decreases n,
{
    let t = cs.take(n);
    if n > e {
        assert(t.last() == cs[n - 1]);
        if n < cs.len() {
            assert(t.drop_last() =~= cs.take(n - 1));
            lemma_kept(cs, e, n - 1);
        }
    } else if n > 0 {
        assert(t.last() == cs[n - 1]);
    }
}

/// What is kept is the beginning, and ends a commit.
pub proof fn lemma_kept_len(bs: Seq<Blk>)
    ensures
        kept(bs).len() <= bs.len(),
        kept(bs) == bs.take(kept(bs).len() as int),
        kept(bs).len() > 0 ==> kept(bs).last().last,
        kept(kept(bs)) == kept(bs),
        forall|j: int| kept(bs).len() <= j < bs.len() ==> !(#[trigger] bs[j]).last,
    decreases bs.len(),
{
    if bs.len() == 0 || bs.last().last {
        assert(bs.take(bs.len() as int) =~= bs);
    } else {
        let t = bs.drop_last();
        lemma_kept_len(t);
        assert(t.take(kept(t).len() as int) =~= bs.take(kept(t).len() as int));
        assert forall|j: int| kept(bs).len() <= j < bs.len() implies !(#[trigger] bs[j]).last by {
            if j < t.len() {
                assert(t[j] == bs[j]);
            }
        }
    }
}

// --- cutting the records into blocks ---

/// Blocks that `n` bytes of records take.
pub open spec fn blocks_for(n: nat) -> nat {
    if n == 0 {
        1
    } else {
        ((n + LOAD - 1) / LOAD as int) as nat
    }
}

/// Block `i` of the bytes `d`.
pub open spec fn piece(d: Seq<u8>, i: int) -> Blk {
    let n = blocks_for(d.len());
    Blk { data: d.subrange(i * LOAD, if i == n - 1 { d.len() as int } else { (i + 1) * LOAD }), last: i == n - 1 }
}

pub open spec fn pieces(d: Seq<u8>) -> Seq<Blk> {
    Seq::new(blocks_for(d.len()), |i: int| piece(d, i))
}

pub proof fn lemma_piece(d: Seq<u8>, i: int)
    requires
        0 <= i < blocks_for(d.len()),
    ensures
        0 <= i * LOAD <= d.len(),
        i < blocks_for(d.len()) - 1 ==> (i + 1) * LOAD <= d.len(),
        i == blocks_for(d.len()) - 1 ==> d.len() - i * LOAD <= LOAD,
        piece(d, i).data.len() <= LOAD,
{
}

proof fn lemma_pieces_to(d: Seq<u8>, n: int)
    requires
        0 <= n < blocks_for(d.len()),
    ensures
        flat(loads(pieces(d).take(n))) == d.take(n * LOAD),
    decreases n,
{
    if n == 0 {
        assert(loads(pieces(d).take(0)) =~= Seq::empty());
        assert(d.take(0) =~= Seq::empty());
    } else {
        lemma_pieces_to(d, n - 1);
        lemma_piece(d, n - 1);
        let ps = loads(pieces(d).take(n));
        assert(ps.drop_last() =~= loads(pieces(d).take(n - 1)));
        assert(ps.last() == piece(d, n - 1).data);
        assert(d.take((n - 1) * LOAD) + d.subrange((n - 1) * LOAD, n * LOAD) =~= d.take(n * LOAD));
    }
}

/// The blocks hold the bytes.
pub proof fn lemma_pieces(d: Seq<u8>)
    ensures
        flat(loads(pieces(d))) == d,
        pieces(d).len() == blocks_for(d.len()),
        pieces(d).len() > 0,
        one_batch(pieces(d), 0),
        pieces(d).last().last,
{
    let n = pieces(d).len() as int;
    assert(n > 0);
    lemma_piece(d, n - 1);
    lemma_pieces_to(d, n - 1);
    let ps = loads(pieces(d));
    assert(ps.drop_last() =~= loads(pieces(d).take(n - 1)));
    assert(ps.last() == piece(d, n - 1).data);
    assert(d.take((n - 1) * LOAD) + d.subrange((n - 1) * LOAD, d.len() as int) =~= d);
}

/// More bytes fill no fewer blocks.
pub proof fn lemma_more(a: nat, b: nat)
    requires
        a <= b,
    ensures
        blocks_for(a) <= blocks_for(b),
        blocks_for(a) >= 1,
        a <= blocks_for(a) * LOAD,
{
}

/// One batch behind another.
pub proof fn lemma_joined(a: Seq<Blk>, b: Seq<Blk>, ra: Records, rb: Records)
    requires
        stores(loads(a), ra),
        flat(loads(b)) == encode(rb),
        fit(rb),
    ensures
        stores(loads(a + b), ra + rb),
{
    assert(loads(a + b) =~= loads(a) + loads(b));
    lemma_flat_add(loads(a), loads(b));
    lemma_encode_add(ra, rb);
    assert forall|i: int| 0 <= i < (ra + rb).len() implies (#[trigger] (ra + rb)[i]).len() <= u32::MAX by {
        if i < ra.len() {
            assert((ra + rb)[i] == ra[i]);
        } else {
            assert((ra + rb)[i] == rb[i - ra.len()]);
        }
    }
}

// --- the log on a device ---

/// Every value a crash can leave in the block is that of `y`.
#[verifier::opaque]
pub open spec fn fixed(may: Seq<Set<u8>>, y: Seq<u8>) -> bool {
    y.len() == BLOCK && forall|i: int, b: u8| 0 <= i < BLOCK && #[trigger] may[i].contains(b) ==> b == y[i]
}

/// Every one that has phase `t` is that of the block with content `c`.
#[verifier::opaque]
pub open spec fn tame(may: Seq<Set<u8>>, c: Seq<u8>, t: bool) -> bool {
    forall|i: int, b: u8| 0 <= i < BLOCK && #[trigger] may[i].contains(b) ==> b == enc(c, t)[i] || !marked(b, t)
}

/// None has phase `t`: the block can be written in it.
#[verifier::opaque]
pub open spec fn stale(may: Seq<Set<u8>>, t: bool) -> bool {
    forall|i: int, b: u8| 0 <= i < BLOCK && #[trigger] may[i].contains(b) ==> !marked(b, t)
}

pub proof fn lemma_fixed(may: Seq<Set<u8>>, y: Seq<u8>, x: Seq<u8>)
    requires
        fixed(may, y),
        block_image(may, x),
    ensures
        x == y,
{
    reveal(fixed);
    assert forall|i: int| 0 <= i < BLOCK implies x[i] == y[i] by {
        assert(may[i].contains(x[i]));
    }
    assert(x =~= y);
}

pub proof fn lemma_tame(may: Seq<Set<u8>>, c: Seq<u8>, t: bool, x: Seq<u8>)
    requires
        tame(may, c, t),
        block_image(may, x),
    ensures
        over(x, c, t),
{
    reveal(tame);
    assert forall|i: int| 0 <= i < BLOCK implies #[trigger] x[i] == enc(c, t)[i] || !marked(x[i], t) by {
        assert(may[i].contains(x[i]));
    }
}

pub proof fn lemma_stale(may: Seq<Set<u8>>, t: bool, x: Seq<u8>)
    requires
        stale(may, t),
        block_image(may, x),
    ensures
        aged(x, t),
{
    reveal(stale);
    assert forall|i: int| 0 <= i < BLOCK implies !marked(#[trigger] x[i], t) by {
        assert(may[i].contains(x[i]));
    }
}

/// How the three follow from each other.
pub proof fn lemma_kinds(may: Seq<Set<u8>>, c: Seq<u8>, t: bool)
    ensures
        fixed(may, enc(c, t)) ==> tame(may, c, t),
        fixed(may, enc(c, t)) ==> stale(may, !t),
        stale(may, t) ==> tame(may, c, t),
{
    reveal(fixed);
    reveal(tame);
    reveal(stale);
    lemma_enc(c, t);
}

/// Fewer values: they stay what they were.
pub proof fn lemma_fewer(may: Seq<Set<u8>>, now: Seq<Set<u8>>)
    requires
        forall|i: int, b: u8| 0 <= i < BLOCK && #[trigger] now[i].contains(b) ==> may[i].contains(b),
    ensures
        forall|y: Seq<u8>| #[trigger] fixed(may, y) ==> fixed(now, y),
        forall|c: Seq<u8>, t: bool| #[trigger] tame(may, c, t) ==> tame(now, c, t),
        forall|t: bool| #[trigger] stale(may, t) ==> stale(now, t),
{
    reveal(fixed);
    reveal(tame);
    reveal(stale);
}

/// The values of block `j` of the log at `h`.
pub open spec fn may_at(m: Media, h: Head, j: int) -> Seq<Set<u8>> {
    m.may[FRONT + h.q.go(j, ring_of(m.may.len() as int)).p]
}

pub open spec fn place(m: Media, h: Head, j: int) -> Spot {
    h.q.go(j, ring_of(m.may.len() as int))
}

/// Block `j` of the log as it was written.
pub open spec fn made(m: Media, h: Head, j: int, b: Blk) -> Seq<u8> {
    enc(text(place(m, h, j).p as int, h.g, b), place(m, h, j).t)
}

/// The first `e` blocks of the log `cs` are durable, the others may land.
pub open spec fn lies(m: Media, h: Head, cs: Seq<Blk>, e: int) -> bool {
    &&& cs.len() <= cap_of(m.may.len() as int)
    &&& forall|j: int| 0 <= j < cs.len() ==> (#[trigger] cs[j]).data.len() <= LOAD
    &&& forall|j: int| 0 <= j < e ==> fixed(may_at(m, h, j), made(m, h, j, #[trigger] cs[j]))
    &&& forall|j: int| e <= j < cs.len() ==> tame(may_at(m, h, j), text(place(m, h, j).p as int, h.g, #[trigger] cs[j]), place(m, h, j).t)
}

/// Every block from `e` on can be written.
pub open spec fn fresh(m: Media, h: Head, e: int) -> bool {
    forall|j: int| e <= j < ring_of(m.may.len() as int) ==> stale(#[trigger] may_at(m, h, j), place(m, h, j).t)
}

/// A crash leaves the log as far as it landed, and at least what was durable.
pub proof fn lemma_lies(m: Media, h: Head, cs: Seq<Blk>, e: int, img: Image)
    requires
        wide(m.may.len() as int),
        h.q.p < ring_of(m.may.len() as int),
        0 <= e <= cs.len(),
        lies(m, h, cs, e),
        m.crash_image(img),
        exists|b: Blk|
            b.data.len() <= LOAD && #[trigger] tame(may_at(m, h, cs.len() as int), text(place(m, h, cs.len() as int).p as int, next(h.g), b), place(m, h, cs.len() as int).t),
    ensures
        aims(img, h, cs),
        forall|bs: Seq<Blk>| #[trigger] runs(img, h, bs) ==> e <= bs.len() <= cs.len() && bs == cs.take(bs.len() as int),
{
    let k = cs.len() as int;
    assert forall|j: int| 0 <= j <= k implies block_image(may_at(m, h, j), #[trigger] block_at(img, h, j)) by {
        assert(0 <= FRONT + place(m, h, j).p < img.len());
    }
    assert forall|j: int| 0 <= j < k implies meant(img, h, j, h.g, #[trigger] cs[j]) by {
        reveal(meant);
        let q = place(m, h, j);
        assert(block_image(may_at(m, h, j), block_at(img, h, j)));
        lemma_kinds(may_at(m, h, j), text(q.p as int, h.g, cs[j]), q.t);
        lemma_tame(may_at(m, h, j), text(q.p as int, h.g, cs[j]), q.t, block_at(img, h, j));
    }
    let q = place(m, h, k);
    let b = choose|b: Blk| b.data.len() <= LOAD && #[trigger] tame(may_at(m, h, k), text(q.p as int, next(h.g), b), q.t);
    assert(meant(img, h, k, next(h.g), b)) by {
        reveal(meant);
        assert(block_image(may_at(m, h, k), block_at(img, h, k)));
        lemma_tame(may_at(m, h, k), text(q.p as int, next(h.g), b), q.t, block_at(img, h, k));
    }
    assert forall|bs: Seq<Blk>| #[trigger] runs(img, h, bs) implies e <= bs.len() <= cs.len() && bs == cs.take(bs.len() as int) by {
        lemma_prefix(img, h, bs, cs);
        let j = bs.len() as int;
        if j < e {
            assert(block_image(may_at(m, h, j), block_at(img, h, j)));
            lemma_fixed(may_at(m, h, j), made(m, h, j, cs[j]), block_at(img, h, j));
            let c = text(place(m, h, j).p as int, h.g, cs[j]);
            lemma_text(place(m, h, j).p as int, h.g, cs[j]);
            lemma_clear(c, place(m, h, j).t);
            assert(meant(img, h, j, h.g, cs[j]));
            lemma_no_end(img, h, j, cs[j]);
        }
    }
}

/// The blocks `cs` hold `b`, and if the last batch, from `e` on, does not land, `a`.
pub open spec fn batch(cs: Seq<Blk>, e: int, a: Records, b: Records) -> bool {
    &&& 0 <= e <= cs.len()
    &&& one_batch(cs, e)
    &&& e == 0 || cs[e - 1].last
    &&& cs.len() == e || cs.last().last
    &&& e < cs.len() ==> stores(loads(cs.take(e)), a) && a.len() > 0
    &&& stores(loads(cs), b) && b.len() > 0
}

/// So a crash leaves a log that is read as `a` or as `b`.
pub proof fn lemma_batch(m: Media, h: Head, cs: Seq<Blk>, e: int, a: Records, b: Records, img: Image)
    requires
        wide(m.may.len() as int),
        h.q.p < ring_of(m.may.len() as int),
        lies(m, h, cs, e),
        batch(cs, e, a, b),
        m.crash_image(img),
        exists|b: Blk|
            b.data.len() <= LOAD && #[trigger] tame(may_at(m, h, cs.len() as int), text(place(m, h, cs.len() as int).p as int, next(h.g), b), place(m, h, cs.len() as int).t),
    ensures
        sound(img, h),
        forall|rs: Records| #[trigger] finds(img, h, rs) ==> rs == a && e < cs.len() || rs == b,
{
    lemma_lies(m, h, cs, e, img);
    assert(cs.take(cs.len() as int) =~= cs);
    assert forall|bs: Seq<Blk>| #[trigger] runs(img, h, bs) implies (if bs.len() == cs.len() {
        stores(loads(kept(bs)), b)
    } else {
        e < cs.len() && stores(loads(kept(bs)), a)
    }) by {
        lemma_kept(cs, e, bs.len() as int);
    }
    assert forall|rs: Records| #[trigger] finds(img, h, rs) implies rs == a && e < cs.len() || rs == b by {
        let bs = choose|bs: Seq<Blk>| #[trigger] runs(img, h, bs) && stores(loads(kept(bs)), rs) && rs.len() > 0;
        lemma_one_reading(loads(kept(bs)), rs, if bs.len() == cs.len() { b } else { a });
    }
}

/// A block that can be written has nothing of a later log.
pub proof fn lemma_open_end(m: Media, h: Head, j: int)
    requires
        stale(may_at(m, h, j), place(m, h, j).t),
    ensures
        exists|b: Blk| b.data.len() <= LOAD && #[trigger] tame(may_at(m, h, j), text(place(m, h, j).p as int, next(h.g), b), place(m, h, j).t),
{
    let b = Blk { data: Seq::empty(), last: false };
    let q = place(m, h, j);
    lemma_kinds(may_at(m, h, j), text(q.p as int, next(h.g), b), q.t);
    assert(tame(may_at(m, h, j), text(q.p as int, next(h.g), b), q.t));
}

/// Every place of the ring is some block of the log.
pub proof fn lemma_onto(q: Spot, n: int, p: int) -> (j: int)
    requires
        q.p < n,
        0 <= p < n,
        3 <= n <= u32::MAX,
    ensures
        0 <= j < n,
        q.go(j, n).p == p,
{
    if p >= q.p {
        p - q.p
    } else {
        p + n - q.p
    }
}

/// What is said of block `j` of the log is said of that block alone.
pub proof fn lemma_block_only(a: Image, b: Image, h: Head, j: int)
    requires
        a.len() == b.len(),
        block_at(a, h, j) == block_at(b, h, j),
    ensures
        forall|g: u32, x: Blk| #[trigger] seen(a, h, j, g, x) == seen(b, h, j, g, x),
        forall|g: u32, x: Blk| #[trigger] meant(a, h, j, g, x) == meant(b, h, j, g, x),
        ends(a, h, j) == ends(b, h, j),
{
    reveal(seen);
    reveal(meant);
    assert forall|g: u32, x: Blk| #[trigger] seen(a, h, j, g, x) == seen(b, h, j, g, x) by {}
    if ends(a, h, j) && !torn(block_at(a, h, j), spot(a, h, j).t) {
        let x = choose|x: Blk| seen(a, h, j, next(h.g), x);
        assert(seen(b, h, j, next(h.g), x));
    }
    if ends(b, h, j) && !torn(block_at(b, h, j), spot(b, h, j).t) {
        let x = choose|x: Blk| seen(b, h, j, next(h.g), x);
        assert(seen(a, h, j, next(h.g), x));
    }
}

/// `kept`, found from the front.
pub proof fn lemma_kept_is(bs: Seq<Blk>, k: int)
    requires
        0 <= k <= bs.len(),
        k == 0 || bs[k - 1].last,
        forall|j: int| k <= j < bs.len() ==> !(#[trigger] bs[j]).last,
    ensures
        kept(bs) == bs.take(k),
    decreases bs.len(),
{
    if k == bs.len() {
        assert(bs.take(k) =~= bs);
    } else {
        let t = bs.drop_last();
        assert(!bs[bs.len() - 1].last);
        assert forall|j: int| k <= j < t.len() implies !(#[trigger] t[j]).last by {
            assert(t[j] == bs[j]);
        }
        lemma_kept_is(t, k);
        assert(t.take(k) =~= bs.take(k));
    }
}

// --- reading a block ---

/// What a content says, if it is that of a block of a ring: its place, its generation, the bytes of records, and whether it ends a commit.
pub fn parse(c: &Vec<u8>) -> (r: Option<(u32, u32, Vec<u8>, bool)>)
    requires
        c@.len() == TEXT,
    ensures
        r matches Some((p, g, d, l)) ==> d@.len() <= LOAD && c@ == text(p as int, g, Blk { data: d@, last: l }),
        r is None ==> forall|p: int, g: u32, b: Blk| 0 <= p <= u32::MAX && b.data.len() <= LOAD ==> c@ != #[trigger] text(p, g, b),
{
    let p = read_le32(c.as_slice(), 0);
    let g = read_le32(c.as_slice(), 4);
    let s = read_le32(c.as_slice(), 8);
    let (n, last) = ((s / 2) as usize, s % 2 == 1);
    proof {
        assert forall|q: int, h: u32, b: Blk| 0 <= q <= u32::MAX && b.data.len() <= LOAD && c@ == #[trigger] text(q, h, b) implies s == size_of(b) by {
            lemma_text_front(q, h, b);
            lemma_le32_inj(s, size_of(b));
        }
    }
    if n > LOAD {
        return None;
    }
    let mut i: usize = 12 + n;
    while i < TEXT
        invariant
            c@.len() == TEXT,
            n <= LOAD,
            12 + n <= i <= TEXT,
            n == s / 2,
            forall|j: int| 12 + n <= j < i ==> #[trigger] c@[j] == 0,
            forall|q: int, h: u32, b: Blk| 0 <= q <= u32::MAX && b.data.len() <= LOAD && c@ == #[trigger] text(q, h, b) ==> s == size_of(b),
        decreases TEXT - i,
    {
        if c[i] != 0 {
            assert forall|q: int, h: u32, b: Blk| 0 <= q <= u32::MAX && b.data.len() <= LOAD implies c@ != #[trigger] text(q, h, b) by {
                if c@ == text(q, h, b) {
                    assert(b.data.len() == n);
                    assert(text(q, h, b)[i as int] == 0);
                }
            }
            return None;
        }
        i += 1;
    }
    let mut d: Vec<u8> = Vec::with_capacity(n);
    push_range(&mut d, c.as_slice(), 12, 12 + n);
    proof {
        let b = Blk { data: d@, last };
        assert(size_of(b) == s);
        let x = text(p as int, g, b);
        assert(c@.subrange(0, 4) =~= le32(p));
        assert(c@.subrange(4, 8) =~= le32(g));
        assert(c@.subrange(8, 12) =~= le32(s));
        assert forall|j: int| 0 <= j < TEXT implies c@[j] == x[j] by {
            if j < 4 {
                assert(c@.subrange(0, 4)[j] == c@[j]);
            } else if j < 8 {
                assert(c@.subrange(4, 8)[j - 4] == c@[j]);
            } else if j < 12 {
                assert(c@.subrange(8, 12)[j - 8] == c@[j]);
            }
        }
        assert(c@ =~= x);
    }
    Some((p, g, d, last))
}

} // verus!
