//! The database file: block 0 a header, then the log (`db_disk::either`: one of two flushes a commit, or of one), then the blocks of the page file (`tree`). This module alone touches the device. What each call
//! does is said of the whole device (`db_disk::disk::steps`), so what a crash finds is read off the device's own `trace`.
use crate::fmt::{fill, push_le64};
#[cfg(verus_only)]
use crate::fmt::{le64, lemma_le64_inj, zeros};
#[allow(unused_imports)]
use crate::redo::Pgs;
use db_disk::crc::*;
use db_disk::disk::*;
use db_disk::either::*;
#[allow(unused_imports)]
#[cfg(verus_only)]
use db_disk::journal::next;
#[allow(unused_imports)]
#[cfg(verus_only)]
use db_disk::log::blocks_of;
use db_disk::page::*;
use db_disk::part::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use crate::refused::*;
use dbspec::seams::Harm;
use vstd::prelude::*;

verus! {

// --- the header ---

/// The name of the format of the whole file, `vdbfile5`: whatever changes what an existing file means, in any part of it, the log included, changes this, so that an older file is
/// refused by its first block (`Refused::Format`). A second kind of log did not: byte 17 was zero in every file before.
pub open spec fn magic() -> Seq<u8> {
    seq![0x76, 0x64, 0x62, 0x66, 0x69, 0x6c, 0x65, 0x35]
}

/// What a file was made for, as block 0 says; no more: it is what `create` was told, and says nothing of what is in the file now.
#[derive(Structural, Clone, Copy, PartialEq, Eq, Debug)]
pub enum Content {
    /// Keys and values, as the caller likes.
    Pairs,
    /// Tables, whose keys and values are the query layer's own.
    Tables,
}

impl Content {
    pub open spec fn byte(self) -> u8 {
        match self {
            Content::Pairs => 0x6b,
            Content::Tables => 0x74,
        }
    }

    /// What that byte of a header says.
    pub fn of(b: u8) -> (r: Option<Content>)
        ensures
            r matches Some(c) ==> c.byte() == b,
            r is None ==> forall|c: Content| #[trigger] c.byte() != b,
    {
        match b {
            0x6b => Some(Content::Pairs),
            0x74 => Some(Content::Tables),
            _ => None,
        }
    }

    fn byte_exec(self) -> (b: u8)
        ensures
            b == self.byte(),
    {
        match self {
            Content::Pairs => 0x6b,
            Content::Tables => 0x74,
        }
    }
}

/// The page in block 0 of a database for `c` whose log has `n` blocks and is of kind `k`.
pub open spec fn head(n: u64, c: Content, k: Flushes) -> Seq<u8> {
    magic() + le64(n) + seq![c.byte(), k.byte()] + zeros((PAGE - 18) as nat)
}

/// `p` is that page, for one content or the other.
pub open spec fn heads(p: Option<Seq<u8>>, n: u64) -> bool {
    exists|c: Content, k: Flushes| p == Some(#[trigger] head(n, c, k))
}

/// The kind of log that a block says, as block 0.
#[verifier::opaque]
pub open spec fn flushes_of(x: Seq<u8>) -> Flushes {
    if page_of(0, x) matches Some(d) && d[17] == Flushes::One.byte() {
        Flushes::One
    } else {
        Flushes::Two
    }
}

/// The kind of log that `img` has.
pub open spec fn flushes_in(img: Image) -> Flushes {
    flushes_of(img[0])
}

/// A crash at `m` can leave a block 0 that says a log of kind `k`.
pub open spec fn may_say(m: Media, k: Flushes) -> bool {
    exists|h: Seq<u8>| #[trigger] block_image(m.may[0], h) && flushes_of(h) == k
}

/// Whatever a crash at `m` leaves, block 0 says a log of kind `k`.
pub open spec fn says(m: Media, k: Flushes) -> bool {
    m.may.len() > 0 && forall|h: Seq<u8>| #[trigger] block_image(m.may[0], h) ==> flushes_of(h) == k
}

/// After a crash it is still so.
pub proof fn lemma_says_crash(m: Media, n: Media, k: Flushes)
    requires
        m.crashes_to(n),
        says(m, k),
    ensures
        says(n, k),
{
    assert forall|h: Seq<u8>| #[trigger] block_image(n.may[0], h) implies flushes_of(h) == k by {
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m.may[0][i]).contains(h[i]) by {
            assert(n.may[0][i].subset_of(m.may[0][i]));
            assert(n.may[0][i].contains(h[i]));
        }
        assert(block_image(m.may[0], h));
    }
}

/// If recovery is sure, block 0 says one kind: the one it says now.
pub proof fn lemma_sure_kind(m: Media)
    requires
        m.wf(),
        duo_sure(m),
    ensures
        says(m, flushes_in(m.cur)),
{
    lemma_cur_image(m);
    assert(readable(m.cur));
    let l = Media { loose: Seq::new(m.cur.len(), |b: int| true), ..m };
    assert forall|v: Option<Seq<u8>>| #[trigger] given(l, 0).contains(v) implies v is Some by {
        let x = choose|x: Seq<u8>| #[trigger] l.shows(0, x) && page_of(0, x) == v;
        let img = m.cur.update(0, x);
        assert forall|b: int| 0 <= b < img.len() implies block_image(m.may[b], #[trigger] img[b]) by {
            assert(block_image(m.may[b], m.cur[b]));
        }
        assert(m.crash_image(img));
        assert(readable(img));
        assert(img[0] == x);
    }
    lemma_sure(l, 0);
    assert(l.firm(0));
    assert(l.solid(0));
    assert forall|h: Seq<u8>| #[trigger] block_image(m.may[0], h) implies flushes_of(h) == flushes_in(m.cur) by {
        assert forall|i: int| 0 <= i < BLOCK implies h[i] == m.cur[0][i] by {
            assert(l.may[0][i] == set![l.cur[0][i]]);
            assert(m.may[0][i].contains(h[i]));
        }
        assert(m.cur[0].len() == BLOCK);
        assert(h =~= m.cur[0]);
    }
}

/// From the state `from` of the trace on, block 0 says `k`.
#[verifier::opaque]
pub open spec fn always(trace: Seq<Media>, from: int, k: Flushes) -> bool {
    forall|t: int| from <= t < trace.len() ==> says(#[trigger] trace[t], k)
}

/// Calls whose crashes leave a block 0 that says `k` keep it so.
proof fn lemma_always(a: DiskState, b: DiskState, from: int, k: Flushes, q: spec_fn(Image) -> bool)
    requires
        0 <= from,
        always(a.trace, from, k),
        steps(a, b, q),
        forall|img: Image| #[trigger] q(img) ==> img.len() > 0 && flushes_in(img) == k,
    ensures
        always(b.trace, from, k),
{
    reveal(always);
    assert forall|t: int| from <= t < b.trace.len() implies says(#[trigger] b.trace[t], k) by {
        if t < a.trace.len() {
            assert(b.trace.take(a.trace.len() as int)[t] == b.trace[t]);
        } else {
            let m = b.trace[t];
            assert(m.some_image());
            let img = choose|img: Image| #[trigger] m.crash_image(img);
            assert(q(img));
            assert forall|h: Seq<u8>| #[trigger] block_image(m.may[0], h) implies flushes_of(h) == k by {
                let j = img.update(0, h);
                assert(m.crash_image(j)) by {
                    assert forall|b: int| 0 <= b < j.len() implies block_image(m.may[b], #[trigger] j[b]) by {
                        assert(block_image(m.may[b], img[b]));
                    }
                }
                assert(q(j));
            }
        }
    }
}

/// At a moment when the header is durable, block 0 says what it says now.
proof fn lemma_always_now(d: DiskState, n: u64)
    requires
        headed(d.media, n),
        d.ready(),
        d.trace.len() > 0,
        d.trace.last() == d.media,
    ensures
        always(d.trace, d.trace.len() - 1, flushes_in(d.media.cur)),
{
    reveal(always);
    let m = d.media;
    assert forall|h: Seq<u8>| #[trigger] block_image(m.may[0], h) implies flushes_of(h) == flushes_in(m.cur) by {
        assert forall|i: int| 0 <= i < BLOCK implies h[i] == m.cur[0][i] by {
            assert(m.may[0][i].contains(h[i]));
        }
        assert(m.cur[0].len() == BLOCK);
        assert(h =~= m.cur[0]);
    }
}

/// While a file is opened of which recovery is sure, and when that failed, block 0 says what it said before.
proof fn lemma_always_opens(a: DiskState, b: DiskState)
    requires
        a.media.wf(),
        duo_sure(a.media),
        steps(a, b, opens(a.media)),
    ensures
        kind_kept(a, b),
{
    let k = flushes_in(a.media.cur);
    lemma_sure_kind(a.media);
    assert(always(a.trace, a.trace.len() as int, k)) by {
        reveal(always);
    }
    assert forall|img: Image| #[trigger] opens(a.media)(img) implies img.len() > 0 && flushes_in(img) == k by {
        assert(readable(img));
    }
    lemma_always(a, b, a.trace.len() as int, k, opens(a.media));
}

/// After an opening that found this kind, what holds of it since then holds from the opening on.
pub proof fn lemma_found_kept(a: DiskState, b: DiskState, k: Flushes, since: nat)
    requires
        kind_found(a, true, k, since),
        always(b.trace, since as int, k),
    ensures
        kind_kept(a, b),
{
    lemma_always_later(b.trace, since as int, a.trace.len() as int, k);
}

/// What is found when one thing is sure is found when more is.
pub proof fn lemma_less_sure(a: DiskState, sure: bool, more: bool, k: Flushes, since: nat)
    requires
        kind_found(a, sure, k, since),
        more ==> sure,
    ensures
        kind_found(a, more, k, since),
{
}

/// From later on it is so too.
pub proof fn lemma_always_later(t: Seq<Media>, a: int, b: int, k: Flushes)
    requires
        always(t, a, k),
        a <= b,
    ensures
        always(t, b, k),
{
    reveal(always);
}

/// So does work on a part beside the header.
proof fn lemma_always_part(p: Part, a: DiskState, b: DiskState, n: u64, from: int, k: Flushes, y: spec_fn(Image) -> bool)
    requires
        headed(a.media, n),
        a.ready(),
        !p.has(0),
        flushes_in(a.media.cur) == k,
        p.steps(a, b, y),
        0 <= from,
        always(a.trace, from, k),
    ensures
        always(b.trace, from, k),
{
    let q = |img: Image| y(p.cut(img)) && p.beside(a.media, img);
    assert forall|img: Image| #[trigger] q(img) implies img.len() > 0 && flushes_in(img) == k by {
        lemma_head_kept(p, a, n, img);
    }
    lemma_always(a, b, from, k, q);
}

/// Block 0 of a file with a log of two flushes is what it was when there was no other: nothing but zeros after the content.
pub proof fn lemma_head_two(n: u64, c: Content)
    ensures
        head(n, c, Flushes::Two) == magic() + le64(n) + seq![c.byte()] + zeros((PAGE - 17) as nat),
{
    assert(head(n, c, Flushes::Two) =~= magic() + le64(n) + seq![c.byte()] + zeros((PAGE - 17) as nat));
}

/// Blocks the log can have: two, one after the other, each with room for a root and a page, and small enough to be held in memory.
pub open spec fn log_ok(n: int) -> bool {
    14 <= n <= 2_003_000 && n % 2 == 0
}

/// Blocks one has for batches, if both have `n`: not the first, nor the two of the root.
pub open spec fn cap_of(n: int) -> int {
    blocks_of(n / 2) - 3
}

/// Blocks of both logs if each has `log - 1` for batches.
pub open spec fn parts_for(log: int) -> int {
    2 * (log + 4 + (log + 4) / 1360)
}

pub proof fn lemma_parts_for(log: int)
    requires
        5 <= log <= 1_000_000,
    ensures
        log_ok(parts_for(log)),
        cap_of(parts_for(log)) == log - 1,
{
    let x = log + 4;
    let h = x + x / 1360;
    assert(h / 1361 == x / 1360);
}

/// `img` is laid out with a log on `n` blocks.
pub open spec fn laid(img: Image, n: u64) -> bool {
    &&& log_ok(n as int)
    &&& 1 + n <= img.len()
    &&& heads(page_of(0, img[0]), n)
}

/// Recovery of the log of `img` succeeds.
#[verifier::opaque]
pub open spec fn log_good(n: u64, img: Image) -> bool {
    either_good(flushes_in(img), log_of(n, img))
}

/// It may yield `rs`.
#[verifier::opaque]
pub open spec fn log_reads(n: u64, img: Image, rs: Records) -> bool {
    either_reads(flushes_in(img), log_of(n, img), rs)
}

/// It succeeds and yields `a` or `b`.
pub open spec fn log_yields(n: u64, img: Image, a: Records, b: Records) -> bool {
    &&& log_good(n, img)
    &&& forall|rs: Records| #[trigger] log_reads(n, img, rs) ==> rs == a || rs == b
}

/// If it succeeds it yields something.
pub proof fn lemma_log_reads(n: u64, img: Image) -> (rs: Records)
    requires
        laid(img, n),
        log_good(n, img),
    ensures
        log_reads(n, img, rs),
        rs.len() > 0,
{
    reveal(log_good);
    reveal(log_reads);
    lemma_either_reads(flushes_in(img), log_of(n, img))
}

/// It depends on block 0 and the log's blocks alone.
pub proof fn lemma_same_log(n: u64, a: Image, b: Image)
    requires
        a[0] == b[0],
        log_of(n, a) == log_of(n, b),
    ensures
        log_good(n, a) == log_good(n, b),
        forall|rs: Records| #[trigger] log_reads(n, a, rs) == log_reads(n, b, rs),
        forall|rs: Records| #[trigger] log_reads(n, b, rs) == log_reads(n, a, rs),
{
    reveal(log_good);
    reveal(log_reads);
}

/// The same said of the blocks.
proof fn lemma_yields(n: u64, img: Image, a: Records, b: Records)
    ensures
        log_yields(n, img, a, b) == either_yields(flushes_in(img), log_of(n, img), a, b),
        log_good(n, img) == either_good(flushes_in(img), log_of(n, img)),
{
    reveal(log_good);
    reveal(log_reads);
    let (k, l) = (flushes_in(img), log_of(n, img));
    if log_yields(n, img, a, b) {
        assert forall|rs: Records| #[trigger] either_reads(k, l, rs) implies rs == a || rs == b by {
            assert(log_reads(n, img, rs));
        }
    }
    if either_yields(k, l, a, b) {
        assert forall|rs: Records| #[trigger] log_reads(n, img, rs) implies rs == a || rs == b by {
            assert(either_reads(k, l, rs));
        }
    }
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

proof fn lemma_head(n: u64, c: Content, k: Flushes)
    ensures
        head(n, c, k).len() == PAGE,
        head(n, c, k).subrange(8, 16) == le64(n),
        head(n, c, k)[16] == c.byte(),
        head(n, c, k)[17] == k.byte(),
        head(n, c, k).take(8) == magic(),
        forall|x: Seq<u8>| #[trigger] page_of(0, x) == Some(head(n, c, k)) ==> flushes_of(x) == k,
{
    reveal(flushes_of);
    assert(head(n, c, k).subrange(8, 16) =~= le64(n));
    assert(head(n, c, k).take(8) =~= magic());
}

/// An image is laid out in one way at most.
pub proof fn lemma_laid(img: Image, n: u64, m: u64)
    requires
        laid(img, n),
        laid(img, m),
    ensures
        n == m,
{
    let (a, k) = choose|c: Content, k: Flushes| page_of(0, img[0]) == Some(#[trigger] head(n, c, k));
    let (b, l) = choose|c: Content, k: Flushes| page_of(0, img[0]) == Some(#[trigger] head(m, c, k));
    lemma_head(n, a, k);
    lemma_head(m, b, l);
    lemma_le64_inj(n, m);
}

fn head_of(n: u64, c: Content, k: Flushes) -> (d: Vec<u8>)
    ensures
        d@ == head(n, c, k),
{
    let mut d: Vec<u8> = vec![0x76, 0x64, 0x62, 0x66, 0x69, 0x6c, 0x65, 0x35];
    assert(d@ =~= magic());
    push_le64(&mut d, n);
    d.push(c.byte_exec());
    d.push(k.byte_exec());
    assert(d@ =~= magic() + le64(n) + seq![c.byte(), k.byte()]);
    fill(&mut d);
    d
}

/// Writes the header and flushes. A crash meanwhile leaves of the header any mix of the old block and the new.
fn put_head<D: Disk>(dev: &mut D, n: u64, c: Content, k: Flushes) -> (r: Result<(), IoError>)
    requires
        old(dev)@.ready(),
        n < old(dev)@.blocks(),
    ensures
        calls(old(dev)@, final(dev)@) <= 2,
        final(dev)@.dead == (r is Err),
        r is Err ==> old(dev)@.faulty,
        r is Ok ==> final(dev)@.media == old(dev)@.media.write(0, stamp(0, head(n, c, k))).flushed(),
        r is Ok ==> final(dev)@.ready() && (log_ok(n as int) ==> headed(final(dev)@.media, n)) && flushes_in(final(dev)@.media.cur) == k,
        final(dev)@.trace.len() > old(dev)@.trace.len(),
        steps(old(dev)@, final(dev)@, |img: Image| old(dev)@.media.write(0, stamp(0, head(n, c, k))).crash_image(img)),
{
    let ghost d0 = dev@;
    let ghost w = d0.media.write(0, stamp(0, head(n, c, k)));
    let ghost q = |img: Image| w.crash_image(img);
    let mut x = head_of(n, c, k);
    Crc::new().stamp(0, &mut x);
    proof {
        lemma_head(n, c, k);
        lemma_stamp(0, head(n, c, k));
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
            }
        }
        lemma_image_flush(d1.media, dev@.media);
        lemma_steps_one(d1, dev@, q);
        lemma_steps_trans(d0, d1, dev@, q);
        assert(w.cur[0] == stamp(0, head(n, c, k)));
        assert(page_of(0, w.cur[0]) == Some(head(n, c, k)));
        assert(flushes_in(w.cur) == k);
        assert(w.firm(0));
    }
    r
}

/// The log's size and kind and what the file is for, if `d` is a header.
fn read_head(d: &Vec<u8>) -> (r: Option<(u64, Content, Flushes)>)
    requires
        d@.len() == PAGE,
    ensures
        r matches Some((n, c, k)) ==> d@ == head(n, c, k),
        r is None ==> forall|n: u64, c: Content, k: Flushes| d@ != #[trigger] head(n, c, k),
{
    let (lo, hi) = (read_le32(d.as_slice(), 8), read_le32(d.as_slice(), 12));
    let n = lo as u64 + 0x1_0000_0000 * hi as u64;
    let c = match Content::of(d[16]) {
        Some(c) => c,
        None => {
            assert forall|m: u64, k: Content, l: Flushes| d@ != #[trigger] head(m, k, l) by {
                lemma_head(m, k, l);
            }
            return None;
        },
    };
    let f = match Flushes::of(d[17]) {
        Some(f) => f,
        None => {
            assert forall|m: u64, k: Content, l: Flushes| d@ != #[trigger] head(m, k, l) by {
                lemma_head(m, k, l);
            }
            return None;
        },
    };
    let h = head_of(n, c, f);
    proof {
        assert forall|m: u64, k: Content, l: Flushes| d@ == #[trigger] head(m, k, l) implies m == n && k == c && l == f by {
            lemma_head(m, k, l);
            assert(k.byte() == c.byte() && l.byte() == f.byte());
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
            h@ == head(n, c, f),
            h@.len() == PAGE,
            forall|j: int| 0 <= j < i ==> d@[j] == h@[j],
            forall|m: u64, k: Content, l: Flushes| d@ == #[trigger] head(m, k, l) ==> m == n && k == c && l == f,
        decreases PAGE - i,
    {
        if d[i] != h[i] {
            return None;
        }
        i += 1;
    }
    assert(d@ =~= h@);
    Some((n, c, f))
}

/// `b` is `a` flushed, but for block 0.
spec fn flushed_past(a: Media, b: Media) -> bool {
    &&& b.may.len() == a.may.len()
    &&& b.cur.len() == a.cur.len()
    &&& forall|x: int| 1 <= x < a.cur.len() ==> #[trigger] b.cur[x] == a.cur[x] && b.loose[x] == a.loose[x] && b.may[x]
        == a.flushed().may[x]
}

/// If recovery is sure, the block 0 a program sees is a header.
proof fn lemma_sure_says(m0: Media) -> (r: (u64, Content, Flushes))
    requires
        m0.wf(),
        m0.cur.len() > 0,
        duo_sure(m0),
    ensures
        block_image(m0.may[0], m0.cur[0]),
        page_of(0, m0.cur[0]) == Some(head(r.0, r.1, r.2)),
        log_ok(r.0 as int),
        1 + r.0 <= m0.cur.len(),
{
    lemma_cur_image(m0);
    assert(readable(m0.cur));
    let k = choose|k: u64| #[trigger] laid(m0.cur, k) && log_good(k, m0.cur);
    let (e, l) = choose|c: Content, l: Flushes| page_of(0, m0.cur[0]) == Some(#[trigger] head(k, c, l));
    (k, e, l)
}

/// What block 0 can be read as after a flush it could be before.
proof fn lemma_before_flush(m: Media, x: Seq<u8>)
    requires
        m.wf(),
        m.cur.len() > 0,
        block_image(m.flushed().may[0], x),
    ensures
        block_image(m.may[0], x),
{
    lemma_flushed(m);
    assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m.may[0][i]).contains(x[i]) by {
        assert(m.flushed().may[0][i].contains(x[i]));
        assert(m.may[0][i].contains(m.cur[0][i]));
    }
}

proof fn lemma_says(x: Seq<u8>, n: u64, c: Content, k: Flushes)
    requires
        page_of(0, x) == Some(head(n, c, k)),
    ensures
        heads(page_of(0, x), n),
        flushes_of(x) == k,
{
    lemma_head(n, c, k);
}

/// Writes the header back as it was read, after a flush: it is there for certain from now on.
fn settle_head<D: Disk>(dev: &mut D, n: u64, c: Content, f: Flushes, Ghost(d0): Ghost<DiskState>) -> (r: Result<(), Refused>)
    requires
        d0.ready(),
        old(dev)@.ready(),
        old(dev)@.media == d0.media.flushed(),
        old(dev)@.blocks() == d0.blocks() > 0,
        old(dev)@.faulty == d0.faulty,
        steps(d0, old(dev)@, any()),
        calls(d0, old(dev)@) <= 1,
        duo_sure(d0.media) ==> steps(d0, old(dev)@, opens(d0.media)) && page_of(0, d0.media.cur[0]) == Some(head(n, c, f))
            && old(dev)@.media.solid(0),
        log_ok(n as int),
        n < d0.blocks(),
    ensures
        calls(d0, final(dev)@) <= 3,
        steps(d0, final(dev)@, any()),
        duo_sure(d0.media) ==> steps(d0, final(dev)@, opens(d0.media)),
        r is Ok ==> {
            let b = final(dev)@;
            &&& b.ready()
            &&& b.blocks() == d0.blocks()
            &&& b.faulty == d0.faulty
            &&& b.trace.len() > 0
            &&& b.trace.last() == b.media
            &&& headed(b.media, n)
            &&& flushes_in(b.media.cur) == f
            &&& flushed_past(d0.media, b.media)
        },
        r matches Err(e) ==> e is Io && d0.faulty,
{
    hide(log_ok);
    let ghost d1 = dev@;
    let ghost m0 = d0.media;
    let ghost all = duo_sure(m0);
    let ghost q = opens(m0);
    proof {
        lemma_flushed(m0);
        if all {
            lemma_sure_opens(m0);
        }
    }
    let r = put_head(dev, n, c, f);
    let ghost d2 = dev@;
    let ghost x = stamp(0, head(n, c, f));
    let ghost w = d1.media.write(0, x);
    proof {
        lemma_steps_weaken(d1, d2, |img: Image| d1.media.write(0, stamp(0, head(n, c, f))).crash_image(img), any());
        lemma_steps_trans(d0, d1, d2, any());
        lemma_head(n, c, f);
        lemma_stamp(0, head(n, c, f));
        lemma_write_wf(d1.media, 0, x);
        if all {
            lemma_stamped(0, d1.media.cur[0]);
            assert(d1.media.cur[0] == x);
            assert forall|img: Image| #[trigger] w.crash_image(img) implies q(img) by {
                lemma_same_write(d1.media, x, img);
                lemma_flushed_image(m0, img);
            }
            lemma_steps_weaken(d1, d2, |img: Image| d1.media.write(0, stamp(0, head(n, c, f))).crash_image(img), q);
            lemma_steps_trans(d0, d1, d2, q);
        }
    }
    if r.is_err() {
        return Err(Refused::Io);
    }
    proof {
        lemma_flushed(w);
        assert forall|y: int| 1 <= y < m0.cur.len() implies #[trigger] d2.media.cur[y] == m0.cur[y] && d2.media.loose[y]
            == m0.loose[y] && d2.media.may[y] == m0.flushed().may[y] by {
            assert(w.may[y] == m0.flushed().may[y]);
        }
    }
    Ok(())
}

/// The log's size and kind from the header, which is durable afterwards, as is everything else that was not in flight at a crash.
fn find_head<D: Disk>(dev: &mut D) -> (r: Result<(u64, Flushes), Refused>)
    requires
        old(dev)@.ready(),
    ensures
        calls(old(dev)@, final(dev)@) <= 3,
        steps(old(dev)@, final(dev)@, any()),
        duo_sure(old(dev)@.media) ==> steps(old(dev)@, final(dev)@, opens(old(dev)@.media)),
        r matches Ok((n, f)) ==> {
            let (a, b) = (old(dev)@, final(dev)@);
            &&& b.ready()
            &&& b.blocks() == a.blocks() <= u64::MAX
            &&& b.faulty == a.faulty
            &&& b.trace.len() > 0
            &&& b.trace.last() == b.media
            &&& headed(b.media, n)
            &&& flushes_in(b.media.cur) == f
            &&& 1 + n <= a.blocks()
            &&& flushed_past(a.media, b.media)
            &&& duo_sure(a.media) || !a.faulty ==> exists|h: Seq<u8>| #[trigger] block_image(a.media.may[0], h) && heads(page_of(0, h), n)
                && flushes_of(h) == f
        },
        r matches Err(e) ==> {
            &&& fair(e, old(dev)@)
            &&& e is Io ==> old(dev)@.faulty
            &&& old(dev)@.faulty || !duo_sure(old(dev)@.media)
        },
{
    hide(log_ok);
    let blocks = dev.blocks();
    let ghost d0 = dev@;
    let ghost m0 = d0.media;
    let ghost all = duo_sure(m0);
    let ghost q = opens(m0);
    proof {
        lemma_steps_refl(d0, q);
        lemma_steps_refl(d0, any());
        lemma_cur_image(m0);
        assert(all ==> readable(m0.cur));
        if all {
            lemma_sure_opens(m0);
        }
    }
    if blocks == 0 {
        return Err(Refused::NotOurs);
    }
    let r = dev.flush();
    proof {
        lemma_image_flush(m0, dev@.media);
        lemma_flushed(m0);
        assert forall|img: Image| #[trigger] dev@.media.crash_image(img) implies m0.crash_image(img) by {
            if r is Ok {
                lemma_flushed_image(m0, img);
            }
        }
        lemma_steps_one(d0, dev@, any());
        if all {
            lemma_steps_one(d0, dev@, q);
        }
    }
    if r.is_err() {
        return Err(Refused::Io);
    }
    let ghost d1 = dev@;
    let ghost p0 = Part { lo: 0, n: 1 };
    let top = PageStore::new(Part { lo: 0, n: 1 });
    proof {
        p0.lemma_wf(d1);
        if all {
            lemma_sure_head(m0, d1.media);
            lemma_sure(p0.on(d1), 0);
        }
    }
    let h = match top.read(dev, 0) {
        Ok(h) => h,
        Err(_) => {
            let e = judge(&*dev, 0);
            proof {
                lemma_fair_flushed(e, d0, d1);
            }
            return Err(e);
        },
    };
    let ghost b = choose|b: Seq<u8>| #[trigger] p0.on(d1).shows(0, b) && page_of(0, b) == Some(h@);
    proof {
        if all {
            lemma_given(p0.on(d1), 0);
            assert(top.on(d1).pages[0] == page_of(0, d1.media.cur[0]));
            assert(p0.on(d1).shows(0, d1.media.cur[0]));
            assert(m0.crash_image(m0.cur));
        }
    }
    let (n, c, f) = match read_head(&h) {
        Some(x) => x,
        None => {
            proof {
                if all {
                    let (k, e, l) = lemma_sure_says(m0);
                    assert(h@ == head(k, e, l));
                }
            }
            let e = judge(&*dev, h[17]);
            proof {
                lemma_fair_flushed(e, d0, d1);
            }
            return Err(e);
        },
    };
    proof {
        if all {
            let (k, e, l) = lemma_sure_says(m0);
            assert(h@ == head(k, e, l));
            lemma_head(k, e, l);
            lemma_head(n, c, f);
            lemma_le64_inj(k, n);
        }
    }
    assert(log_ok(n as int) == (14 <= n <= 2_003_000 && n % 2 == 0)) by {
        reveal(log_ok);
    }
    if n < 14 || n > 2_003_000 || n % 2 != 0 {
        return Err(Refused::Header(Harm::Wrong));
    }
    if n >= blocks {
        // the log, block 0, and a page at least
        return Err(Refused::Shorter { was: n + 2, is: blocks });
    }
    proof {
        if all || !d0.faulty {
            let x = if all { m0.cur[0] } else { b };
            if !all {
                assert(p0.on(d1).shows(0, b));
                lemma_shows(p0.on(d1), 0, b);
                lemma_before_flush(m0, b);
            }
            lemma_says(x, n, c, f);
        }
    }
    settle_head(dev, n, c, f, Ghost(d0))?;
    Ok((n, f))
}

/// What is said of a device after a flush holds of it before.
proof fn lemma_fair_flushed(e: Refused, a: DiskState, b: DiskState)
    requires
        a.media.wf(),
        b.media == a.media.flushed(),
        b.faulty == a.faulty,
        fair(e, b),
    ensures
        fair(e, a),
{
    lemma_flushed(a.media);
    if (e is NotOurs || e is Format || e is Flushes) && !a.faulty && a.blocks() > 0 {
        let x = choose|x: Seq<u8>| #[trigger] block_image(b.media.may[0], x) && head_says(x, e);
        lemma_before_flush(a.media, x);
        assert(block_image(a.media.may[0], x));
    }
}

/// If recovery is sure, block 0 cannot be read but as a page.
proof fn lemma_sure_head(m0: Media, m1: Media)
    requires
        m0.wf(),
        m1 == m0.flushed(),
        m0.cur.len() > 0,
        duo_sure(m0),
    ensures
        !given((Part { lo: 0, n: 1 }).of(m1), 0).contains(None),
{
    let m = (Part { lo: 0, n: 1 }).of(m1);
    lemma_cur_image(m0);
    assert forall|x: Seq<u8>| #[trigger] m.shows(0, x) implies page_of(0, x) is Some by {
        let img = m0.cur.update(0, x);
        assert(m0.crash_image(img)) by {
            assert forall|b: int| 0 <= b < img.len() implies block_image(m0.may[b], #[trigger] img[b]) by {
                assert(block_image(m0.may[b], m0.cur[b]));
            }
        }
        assert(readable(img));
        assert(img[0] == x);
    }
}

/// Each image recovery is sure of is one a crash could leave.
proof fn lemma_sure_opens(m: Media)
    requires
        duo_sure(m),
    ensures
        forall|img: Image| #[trigger] m.crash_image(img) ==> opens(m)(img),
{
    assert forall|img: Image| #[trigger] m.crash_image(img) implies opens(m)(img) by {
        assert forall|n: u64, rs: Records| #[trigger] laid(img, n) && #[trigger] log_reads(n, img, rs) implies found(
            m,
            n,
            rs,
            pages_of(file_of(n, img)),
        ) by {}
    }
}

/// A header, a log and pages, each as a crash can leave it, are what a crash can leave.
proof fn lemma_glue(m: Media, n: u64, h: Seq<u8>, l: Image, f: Image) -> (img: Image)
    requires
        1 + n <= m.may.len() <= u64::MAX,
        block_image(m.may[0], h),
        log_part(n).of(m).crash_image(l),
        file_part(n, m.may.len()).of(m).crash_image(f),
    ensures
        m.crash_image(img),
        img[0] == h,
        log_of(n, img) == l,
        file_of(n, img) == f,
{
    let img = seq![h] + l + f;
    assert forall|b: int| 0 <= b < img.len() implies block_image(m.may[b], #[trigger] img[b]) by {
        if 1 <= b < 1 + n {
            assert(block_image(log_part(n).of(m).may[b - 1], l[b - 1]));
        } else if b >= 1 + n {
            assert(block_image(file_part(n, m.may.len()).of(m).may[b - 1 - n], f[b - 1 - n]));
        }
    }
    assert(log_of(n, img) =~= l);
    assert(file_of(n, img) =~= f);
    img
}

// --- what a crash leaves ---

/// The pages a device's part holds.
pub open spec fn pages_of(img: Image) -> Pgs {
    Seq::new(img.len(), |b: int| page_of(b, img[b]))
}

/// The header is there, recovery of the log yields `a` or `b`, and the settled pages of `v` are kept, but perhaps page `skip`.
pub open spec fn both(n: u64, a: Records, b: Records, v: PagesView, skip: int) -> spec_fn(Image) -> bool {
    |img: Image|
        laid(img, n) && img.len() == 1 + n + v.pages.len() && log_yields(n, img, a, b) && keeps(v, skip, file_of(n, img))
}

/// Of `img` every block but `x` is what a crash at `m` could leave.
pub open spec fn aside(m: Media, x: int) -> spec_fn(Image) -> bool {
    |img: Image| img.len() == m.may.len() && forall|b: int| 0 <= b < img.len() && b != x ==> block_image(m.may[b], #[trigger] img[b])
}

/// The header is there, recovery of the log yields `new` or what it could after a crash at `m`, and the pages are what that could
/// leave.
pub open spec fn turned(n: u64, m: Media, new: Records) -> spec_fn(Image) -> bool {
    |img: Image|
        {
            &&& laid(img, n)
            &&& img.len() == m.may.len()
            &&& flushes_in(img) == flushes_in(m.cur)
            &&& either_turns(flushes_in(img), log_part(n).of(m), new)(log_of(n, img))
            &&& file_part(n, m.may.len()).of(m).crash_image(file_of(n, img))
        }
}

/// Records of so many bytes fit, one by one, and in memory.
proof fn lemma_fits(k: Flushes, rs: Records, cap: int)
    requires
        encode(rs).len() <= k.load() * cap,
        1 <= cap <= 1_002_000,
    ensures
        k.blocks(encode(rs).len()) <= cap,
        encode(rs).len() + k.load() <= usize::MAX,
        forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() <= u32::MAX,
{
    let e = encode(rs).len() as int;
    assert(e <= 4076 * 1_002_000) by (nonlinear_arith)
        requires
            e <= k.load() * cap,
            k.load() <= 4076,
            1 <= cap <= 1_002_000,
    ;
    lemma_blocks_fit(k, encode(rs).len(), cap);
    assert forall|i: int| 0 <= i < rs.len() implies (#[trigger] rs[i]).len() <= u32::MAX by {
        lemma_one_of(rs, i);
    }
}

proof fn lemma_one_of(rs: Records, i: int)
    requires
        0 <= i < rs.len(),
    ensures
        rs[i].len() <= encode(rs).len(),
    decreases rs.len(),
{
    if i < rs.len() - 1 {
        lemma_one_of(rs.drop_last(), i);
        assert(rs.drop_last()[i] == rs[i]);
    }
}

/// Recovery of `img` succeeds.
pub open spec fn readable(img: Image) -> bool {
    exists|n: u64| #[trigger] laid(img, n) && log_good(n, img)
}

/// Whatever a crash at `m` leaves, recovery succeeds.
pub open spec fn duo_sure(m: Media) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> readable(img)
}

/// A crash at `m` can leave a log of `n` blocks that yields `rs`, and with it the pages `t`.
pub open spec fn found(m: Media, n: u64, rs: Records, t: Pgs) -> bool {
    exists|img: Image| #[trigger] m.crash_image(img) && laid(img, n) && log_reads(n, img, rs) && pages_of(file_of(n, img)) == t
}

/// Reading each page once can find `t`.
pub open spec fn picks(v: PagesView, t: Pgs) -> bool {
    &&& t.len() == v.gives.len()
    &&& forall|b: int| 0 <= b < t.len() ==> #[trigger] v.gives[b].contains(t[b])
}

/// What a crash while opening a device in state `m` leaves: recovery succeeds on it, with nothing it could not yield before, and the same kind
/// of log.
pub open spec fn opens(m: Media) -> spec_fn(Image) -> bool {
    |img: Image|
        {
            &&& readable(img)
            &&& img.len() == m.may.len()
            &&& may_say(m, flushes_in(img))
            &&& forall|n: u64, rs: Records| #[trigger]
                laid(img, n) && #[trigger] log_reads(n, img, rs) ==> found(m, n, rs, pages_of(file_of(n, img)))
        }
}

/// What the opening of the device `d` says of the kind `k` that it found, and of the state `since` which it has said it from (`Duo::since`). If recovery is
/// `sure`, it is the one kind that block 0 says, before the opening, during it and after it; if not, and the device does not fail, one that a crash at `d`
/// could leave.
pub open spec fn kind_found(d: DiskState, sure: bool, k: Flushes, since: nat) -> bool {
    &&& sure ==> k == flushes_in(d.media.cur) && since <= d.trace.len()
    &&& !d.faulty ==> may_say(d.media, k)
}

/// In every state from `a` to `b`, which is the same device after some calls, block 0 says the kind that it says at `a`.
pub open spec fn kind_kept(a: DiskState, b: DiskState) -> bool {
    always(b.trace, a.trace.len() as int, flushes_in(a.media.cur))
}

/// The device `d` may be opened as one with a log of one flush: its block 0 can be read so. Or it may fail, and it held no database for certain.
pub open spec fn may_be_one(d: DiskState) -> bool {
    ||| exists|h: Seq<u8>| #[trigger] block_image(d.media.may[0], h) && flushes_of(h) is One
    ||| d.faulty && !duo_sure(d.media)
}

/// An open that found no log made no more calls than one of a log of two flushes; or it is one of one flush, whose blocks are all written.
pub open spec fn gave_up_log(a: DiskState, b: DiskState) -> bool {
    calls(a, b) <= 8 || may_be_one(a) && exists|n: u64| #[trigger] log_ok(n as int) && n < a.blocks() && calls(a, b) <= n + 6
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
        flushes_in(b.media.cur) == flushes_in(a.media.cur),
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
        img[0] == a.media.cur[0],
        flushes_in(img) == flushes_in(a.media.cur),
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

// --- one property through many calls ---

/// `q` says nothing of block `x`.
pub open spec fn blind(q: spec_fn(Image) -> bool, x: int) -> bool {
    forall|img: Image, y: Seq<u8>| q(img) && 0 <= x < img.len() ==> #[trigger] q(img.update(x, y))
}

/// Whatever a crash at `m` leaves satisfies `q`.
pub open spec fn all_sat(m: Media, q: spec_fn(Image) -> bool) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> q(img)
}

proof fn lemma_aside_sat(a: DiskState, b: DiskState, x: int, q: spec_fn(Image) -> bool)
    requires
        a.media.wf(),
        a.blocks() == a.media.may.len(),
        steps(a, b, aside(a.media, x)),
        a.trace.len() < b.trace.len(),
        all_sat(a.media, q),
        x >= 0 ==> x < a.blocks() && blind(q, x),
    ensures
        steps(a, b, q),
        all_sat(b.media, q),
{
    let w = aside(a.media, x);
    assert forall|img: Image| #[trigger] w(img) implies q(img) by {
        if x < 0 {
            assert(a.media.crash_image(img));
        } else {
            let base = img.update(x, a.media.cur[x]);
            assert(a.media.crash_image(base)) by {
                lemma_cur_image(a.media);
                assert forall|b: int| 0 <= b < base.len() implies block_image(a.media.may[b], #[trigger] base[b]) by {
                    if b == x {
                        assert(block_image(a.media.may[x], a.media.cur[x]));
                    } else {
                        assert(block_image(a.media.may[b], img[b]));
                    }
                }
            }
            assert(q(base.update(x, img[x])));
            assert(base.update(x, img[x]) =~= img);
        }
    }
    lemma_steps_weaken(a, b, w, q);
    assert(b.media == b.trace.last());
}

pub struct Duo<D: Disk> {
    dev: D,
    log: Either,
    file: PageStore,
    /// From this state of the trace on, block 0 says the kind.
    since: Ghost<nat>,
}

impl<D: Disk> Duo<D> {
    /// The device.
    pub closed spec fn dev(&self) -> DiskState {
        self.dev@
    }

    pub closed spec fn log(&self) -> Either {
        self.log
    }

    /// The kind of log. The same over the file's whole life.
    pub open spec fn flushes(&self) -> Flushes {
        self.log().flushes()
    }

    /// The state of the trace from which on block 0 has said the kind of log, whenever a crash comes: when the file was made or opened, or before
    /// the opening if recovery was sure.
    pub closed spec fn since(&self) -> nat {
        self.since@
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
        &&& log_ok(self.n() as int)
        &&& self.dev@.trace.len() > 0
        &&& self.dev@.trace.last() == self.dev@.media
        &&& !self.dead() ==> self.dev@.ready() && headed(self.dev@.media, self.n()) && flushes_in(self.dev@.media.cur) == self.flushes()
        &&& self.since@ < self.dev@.trace.len()
        &&& always(self.dev@.trace, self.since@ as int, self.flushes())
    }

    /// A crash now, or in any call since the file was made or opened, leaves a file with the same kind of log.
    pub proof fn lemma_kind(&self)
        requires
            self.inv(),
        ensures
            self.since() < self.dev().trace.len(),
            always(self.dev().trace, self.since() as int, self.flushes()),
    {
    }

    /// The device, given back.
    pub fn into_dev(self) -> (r: D)
        ensures
            r@ == self.dev(),
            self.inv() ==> always(r@.trace, self.since() as int, self.flushes()),
    {
        self.dev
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
            self.file().gives.len() == self.count(),
            !self.dead() ==> forall|p: int| 0 <= p < self.count() ==> #[trigger] self.file().gives[p].contains(self.file().pages[p]),
            !self.dead() ==> forall|p: int| 0 <= p < self.count() && self.file().pages[p] is Some ==> forall|v: Option<Seq<u8>>| #[trigger]
                self.file().gives[p].contains(v) ==> v == self.file().pages[p],
            !self.dead() ==> self.dev().media.some_image(),
            log_ok(self.n() as int),
            self.log().settled() ==> self.log().sure(),
            1 + self.n() + self.count() == self.dev().blocks() <= u64::MAX,
            self.dev().media.may.len() == self.dev().blocks() || self.dead(),
            !self.dead() ==> self.dev().media.wf(),
            !self.dead() ==> headed(self.dev().media, self.n()) && flushes_in(self.dev().media.cur) == self.flushes(),
            !self.dead() && self.log().settled() ==> self.log()@.synced.len() > 0 && forall|img: Image| #[trigger]
                self.dev().media.crash_image(img) ==> both(self.n(), self.log()@.synced, self.log()@.synced, self.file(), -1)(img),
    {
        self.log.lemma_part(self.dev@);
        if !self.dead() {
            let d = self.dev@;
            lemma_cur_image(d.media);
            self.file.lemma_quiet(d);
            self.log.lemma_part(d);
            if self.log.settled() {
                self.log.lemma_quiet(d);
            }
            assert forall|img: Image| #[trigger] d.media.crash_image(img) && self.log.settled() implies both(
                self.n(),
                self.log@.synced,
                self.log@.synced,
                self.file(),
                -1,
            )(img) by {
                self.log.part().lemma_cut(d.media, img);
                self.file.part().lemma_cut(d.media, img);
                lemma_head_kept(self.log.part(), d, self.n(), img);
                lemma_yields(self.n(), img, self.log@.synced, self.log@.synced);
                assert(self.log.part().on(d).crash_image(log_of(self.n(), img)));
                assert(self.file.part().on(d).crash_image(file_of(self.n(), img)));
            }
        }
    }

    /// The header with what a crash leaves of the log and of the pages is something it leaves.
    pub proof fn lemma_joined(&self, l: Image, f: Image) -> (img: Image)
        requires
            self.inv(),
            !self.dead(),
            log_part(self.n()).of(self.dev().media).crash_image(l),
            file_part(self.n(), self.dev().blocks()).of(self.dev().media).crash_image(f),
        ensures
            self.dev().media.crash_image(img),
            laid(img, self.n()),
            flushes_in(img) == self.flushes(),
            log_of(self.n(), img) == l,
            file_of(self.n(), img) == f,
    {
        let m = self.dev@.media;
        lemma_cur_image(m);
        let img = lemma_glue(m, self.n(), m.cur[0], l, f);
        img
    }

    /// If the write that let in the last records was lost, recovery finds them nevertheless (`Journal::lemma_lost`). **Only with two flushes a commit**: with one the log
    /// then ends before them, and nobody notices.
    pub proof fn lemma_lost(&self, img: Image, x: Seq<u8>)
        requires
            self.flushes() is Two,
            self.inv(),
            !self.dead(),
            self.log().settled(),
            self.dev().media.crash_image(img),
            self.log().unflagged(x),
        ensures
            0 <= self.log().hinge() < self.n(),
            both(self.n(), self.log()@.synced, self.log()@.synced, self.file(), -1)(img.update(1 + self.log().hinge(), x)),
    {
        hide(either_good);
        hide(either_reads);
        hide(heads);
        self.lemma_quiet();
        let (d, n) = (self.dev@, self.n());
        let (l, f) = (log_of(n, img), file_of(n, img));
        let i = self.log.hinge();
        let j = img.update(1 + i, x);
        self.log.lemma_part(d);
        self.log.part().lemma_cut(d.media, img);
        assert(self.log.part().on(d).crash_image(l));
        lemma_head_kept(self.log.part(), d, n, img);
        self.log.lemma_lost(d, l, x);
        assert(log_of(n, j) =~= l.update(i, x));
        assert(file_of(n, j) =~= f);
        assert(j[0] == img[0]);
        lemma_yields(n, j, self.log@.synced, self.log@.synced);
        assert(both(n, self.log@.synced, self.log@.synced, self.file(), -1)(img));
    }

    /// The records in the log fit in its blocks.
    pub proof fn lemma_size(&self)
        requires
            self.inv(),
            !self.dead(),
            self.log().settled(),
        ensures
            encode(self.log()@.synced + self.log()@.buffered).len() == encode(self.log()@.synced).len() + encode(self.log()@.buffered).len(),
            encode(self.log()@.synced + self.log()@.buffered).len() <= self.flushes().load() * (cap_of(self.n() as int) + 2),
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
            s.log.flushes() == o.log.flushes(),
            s.since == o.since,
            o.log.part().steps(o.dev@, s.dev@, |img: Image| either_yields(o.log.flushes(), img, a, b)),
        ensures
            s.inv(),
            steps(o.dev(), s.dev(), both(o.n(), a, b, o.file(), -1)),
            !s.dead() ==> s.file().pages == o.file().pages && s.file().gives == o.file().gives,
            !s.dead() ==> forall|p: int| 0 <= p < o.count() && o.file().settled[p] ==> #[trigger] s.file().settled[p],
    {
        let (d0, d1) = (o.dev@, s.dev@);
        let (l, f) = (o.log.part(), o.file.part());
        let y = |img: Image| either_yields(o.log.flushes(), img, a, b);
        let q = |img: Image| y(l.cut(img)) && l.beside(d0.media, img);
        let r = both(o.n(), a, b, o.file(), -1);
        o.file.lemma_quiet(d0);
        assert forall|img: Image| #[trigger] q(img) implies r(img) by {
            lemma_head_kept(l, d0, o.n(), img);
            lemma_other(l, f, d0, img);
            lemma_yields(o.n(), img, a, b);
        }
        lemma_steps_weaken(d0, d1, q, r);
        if !s.dead() {
            l.lemma_apart(f, d0, d1);
            lemma_headed(l, d0, d1, o.n());
        }
        lemma_always_part(l, d0, d1, o.n(), o.since() as int, o.flushes(), y);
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
            s.since == o.since,
            s.file.inv(s.dev@),
            o.file.part().steps(o.dev@, s.dev@, |img: Image| keeps(o.file.on(o.dev@), skip, img)),
        ensures
            s.inv(),
            steps(o.dev(), s.dev(), any()),
            o.log().settled() ==> steps(o.dev(), s.dev(), both(o.n(), o.log()@.synced, o.log()@.synced, o.file(), skip)),
    {
        let (d0, d1) = (o.dev@, s.dev@);
        let (l, f) = (o.log.part(), o.file.part());
        let rs = o.log@.synced;
        let y = |img: Image| keeps(o.file.on(o.dev@), skip, img);
        let q = |img: Image| y(f.cut(img)) && f.beside(d0.media, img);
        let r = both(o.n(), rs, rs, o.file(), skip);
        o.log.lemma_part(d0);
        lemma_steps_weaken(d0, d1, q, any());
        if o.log.settled() {
            o.log.lemma_quiet(d0);
            assert forall|img: Image| #[trigger] q(img) implies r(img) by {
                lemma_head_kept(f, d0, o.n(), img);
                lemma_other(f, l, d0, img);
                lemma_yields(o.n(), img, rs, rs);
            }
            lemma_steps_weaken(d0, d1, q, r);
        }
        if !s.dead() {
            f.lemma_apart(l, d0, d1);
            lemma_headed(f, d0, d1, o.n());
        }
        lemma_always_part(f, d0, d1, o.n(), o.since() as int, o.flushes(), y);
        o.log.lemma_calm(d0, d1);
        lemma_last(d0, d1, any());
    }

    /// Makes the device a database file with a log of kind `k` on `n` blocks, which needs a `turn` before it can be used. A crash before that
    /// returns can leave anything. Create a database where nothing looks for it yet.
    pub fn create(dev: D, n: u64, what: Content, k: Flushes) -> (r: Result<Self, WalError>)
        requires
            dev@.ready(),
            log_ok(n as int),
            n < dev@.blocks(),
        ensures
            r matches Ok(d) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.n() == n
                &&& d.flushes() == k
                &&& !d.log().settled()
                &&& !d.log().sure()
                &&& d.count() == dev@.blocks() - 1 - n
                &&& d.faulty() == dev@.faulty
                &&& steps(dev@, d.dev(), any())
            },
            r is Err ==> dev@.faulty,
    {
        let mut dev = dev;
        let blocks = dev.blocks();
        let part = Part { lo: 1, n };
        let ghost d0 = dev@;
        let log = match Either::create(part, &mut dev, k) {
            Ok(w) => w,
            Err(_) => return Err(WalError::Io),
        };
        let ghost d1 = dev@;
        let ghost top = Part { lo: 0, n: 1 };
        proof {
            log.lemma_part(d1);
        }
        if put_head(&mut dev, n, what, k).is_err() {
            return Err(WalError::Io);
        }
        let file = PageStore::new(Part { lo: 1 + n, n: blocks - 1 - n });
        proof {
            lemma_beyond_head(d1, dev@, stamp(0, head(n, what, k)));
            lemma_steps_weaken(d0, d1, |img: Image| any()(part.cut(img)) && part.beside(d0.media, img), any());
            lemma_steps_weaken(d1, dev@, |img: Image| d1.media.write(0, stamp(0, head(n, what, k))).crash_image(img), any());
            lemma_steps_trans(d0, d1, dev@, any());
            top.lemma_apart(part, d1, dev@);
            log.lemma_calm(d1, dev@);
        }
        let ghost d2 = dev@;
        let ghost since = (d2.trace.len() - 1) as nat;
        proof {
            lemma_always_now(d2, n);
        }
        Ok(Duo { dev, log, file, since: Ghost(since) })
    }

    /// Opens a database file; also the records found in its log. Whatever the device holds, `Ok` gives a usable file; that it
    /// is one there was is said for a device that does not fail, or on which recovery was sure to succeed. The log then needs
    /// a `turn`, with the records found; pages that were in flight at the crash hold nothing yet.
    pub fn open(dev: D) -> (r: Result<(Self, Vec<Vec<u8>>), (Refused, D)>)
        requires
            dev@.ready(),
        ensures
            r matches Ok((d, recs)) ==> {
                &&& steps(dev@, d.dev(), any())
                &&& calls(dev@, d.dev()) <= 3 + d.flushes().opening(d.n() as nat)
                &&& d.inv()
                &&& !d.dead()
                &&& d.log()@.synced == recs@.map_values(|x: Vec<u8>| x@)
                &&& d.log()@.buffered.len() == 0
                &&& d.flushes() is Two ==> !d.log().settled()
                &&& d.flushes() is One ==> may_be_one(dev@)
                &&& kind_found(dev@, duo_sure(dev@.media), d.flushes(), d.since())
                &&& duo_sure(dev@.media) ==> d.log().sure()
                &&& recs@.len() > 0
                &&& encode(d.log()@.synced).len() <= d.flushes().load() * (cap_of(d.n() as int) + 2)
                &&& duo_sure(dev@.media) ==> forall|img: Image| #[trigger] d.dev().media.crash_image(img) ==> opens(dev@.media)(img)
                &&& d.count() == dev@.blocks() - 1 - d.n()
                &&& log_ok(d.n() as int)
                &&& d.faulty() == dev@.faulty
                &&& forall|f: Image| #[trigger]
                    file_part(d.n(), d.dev().blocks()).of(d.dev().media).crash_image(f) ==> picks(d.file(), pages_of(f))
                &&& forall|p: int| 0 <= p < d.count() && d.file().pages[p] is Some ==> #[trigger] d.file().settled[p]
                &&& duo_sure(dev@.media) || !dev@.faulty ==> forall|t: Pgs| #[trigger]
                    picks(d.file(), t) ==> found(dev@.media, d.n(), d.log()@.synced, t)
                &&& duo_sure(dev@.media) ==> steps(dev@, d.dev(), opens(dev@.media))
            },
            r matches Err((e, d)) ==> {
                &&& steps(dev@, d@, any())
                &&& gave_up_log(dev@, d@)
                &&& fair(e, dev@)
                &&& e is Io ==> dev@.faulty
                &&& dev@.faulty || !duo_sure(dev@.media)
                &&& duo_sure(dev@.media) ==> steps(dev@, d@, opens(dev@.media)) && kind_kept(dev@, d@)
            },
    {
        let mut dev = dev;
        let blocks = dev.blocks();
        let ghost d0 = dev@;
        let ghost m0 = d0.media;
        let ghost all = duo_sure(m0);
        let (n, k) = match find_head(&mut dev) {
            Ok(x) => x,
            Err(e) => {
                proof {
                    if all {
                        lemma_always_opens(d0, dev@);
                    }
                }
                return Err((e, dev));
            },
        };
        let ghost d2 = dev@;
        let part = Part { lo: 1, n };
        proof {
            part.lemma_wf(d2);
            if all {
                lemma_sure_log(m0, d2, n, k);
            }
        }
        let r = Either::open(part, &mut dev, k);
        let ghost d3 = dev@;
        let file = PageStore::new(Part { lo: 1 + n, n: blocks - 1 - n });
        proof {
            lemma_steps_weaken(d2, d3, |img: Image| any()(part.cut(img)) && part.beside(d2.media, img), any());
            lemma_steps_trans(d0, d2, d3, any());
            if all {
                lemma_opening(m0, d2, d3, n, k);
                lemma_steps_trans(d0, d2, d3, opens(m0));
                lemma_always_opens(d0, d3);
                lemma_sure_kind(m0);
            }
            if !d3.dead {
                part.lemma_apart(file.part(), d2, d3);
            }
        }
        match r {
            Ok((log, recs)) => {
                proof {
                    lemma_past_settled(file, m0, d2);
                    file.lemma_calm(d2, d3);
                    lemma_past_picked(file, m0, d2, d3);
                    lemma_headed(part, d2, d3, n);
                    file.lemma_quiet(d3);
                    lemma_last(d2, d3, |img: Image| any()(part.cut(img)) && part.beside(d2.media, img));
                    if all {
                        lemma_opened(m0, d2, d3, n, k);
                    }
                    if all || !d0.faulty {
                        lemma_found_all(m0, d2, n, k, log@.synced);
                        assert forall|t: Pgs| #[trigger] picks(file.on(d3), t) implies found(m0, n, log@.synced, t) by {
                            assert(picks(pages_view(file_part(n, m0.may.len()).on(d2)), t));
                        }
                    }
                }
                let ghost since = if all && d0.trace.len() < d3.trace.len() {
                    d0.trace.len()
                } else {
                    (d3.trace.len() - 1) as nat
                };
                proof {
                    lemma_always_now(d3, n);
                }
                Ok((Duo { dev, log, file, since: Ghost(since) }, recs))
            },
            Err(WalError::Io) => Err((Refused::Io, dev)),
            Err(_) => Err((Refused::Log, dev)),
        }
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

    /// How often a commit flushes.
    pub fn flushes_exec(&self) -> (k: Flushes)
        ensures
            k == self.flushes(),
    {
        self.log.flushes_exec()
    }

    /// The generation of the log.
    pub fn gen_exec(&self) -> (g: u32)
        ensures
            g == self.log().gen(),
    {
        self.log.gen_exec()
    }

    /// Blocks of the device.
    pub fn blocks_exec(&self) -> (n: u64)
        requires
            self.inv(),
        ensures
            n == self.dev().blocks(),
    {
        self.dev.blocks()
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
            r matches Ok(d) ==> self.faulty() || self.file().gives[p as int].contains(Some(d@)),
            r is Err ==> self.faulty() || self.file().pages[p as int] is None,
            r is Err ==> self.faulty() || self.file().gives[p as int].contains(None),
    {
        self.file.read(&self.dev, p)
    }

    /// Blocks of the log not in use.
    pub fn free(&self) -> (r: u64)
        requires
            self.inv(),
            !self.dead(),
        ensures
            r == self.log().room(),
    {
        assert(self.log.inv(self.dev@));
        self.log.free()
    }

    pub fn waiting(&self) -> (r: usize)
        requires
            self.inv(),
            !self.dead(),
        ensures
            r == encode(self.log()@.buffered).len(),
    {
        assert(self.log.inv(self.dev@));
        self.log.waiting()
    }

    pub fn idle(&self) -> (r: bool)
        requires
            self.inv(),
            !self.dead(),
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
            old(self).log().settled(),
        ensures
            final(self).inv(),
            final(self).dev() == old(self).dev(),
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            final(self).since() == old(self).since(),
            final(self).file() == old(self).file(),
            final(self).log().room() == old(self).log().room(),
            final(self).log()@.synced == old(self).log()@.synced,
            r is Ok ==> final(self).log()@.buffered == old(self).log()@.buffered.push(rec@),
            r is Ok ==> old(self).flushes().blocks(encode(final(self).log()@.buffered).len()) <= old(self).log().room(),
            final(self).log().same(old(self).log()),
            r is Err ==> final(self).log()@.buffered == old(self).log()@.buffered,
            r matches Err(e) ==> e is Full && !old(self).log().fits(rec@.len()),
            final(self).dev() == old(self).dev(),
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
            old(self).log().settled(),
        ensures
            final(self).log().same(old(self).log()),
            final(self).inv(),
            final(self).dead() == (r is Err),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) <= old(self).flushes().blocks(encode(old(self).log()@.buffered).len()) + old(self).flushes().ends(),
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            final(self).since() == old(self).since(),
            r is Ok ==> final(self).log()@.synced == old(self).log()@.synced + old(self).log()@.buffered,
            r is Ok ==> final(self).log()@.buffered.len() == 0,
            r is Ok && old(self).log()@.buffered.len() > 0 ==> final(self).log().room() == old(self).log().room() - old(self).flushes().blocks(
                encode(old(self).log()@.buffered).len(),
            ),
            r is Ok ==> final(self).file().pages == old(self).file().pages && final(self).file().gives == old(self).file().gives,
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

    /// Replaces the records by `recs`, whose first names the next generation, all at once.
    pub fn turn(&mut self, recs: &Vec<Vec<u8>>) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            recs@.len() > 0,
            recs@[0]@.len() >= 4,
            gen_rec(recs@.map_values(|x: Vec<u8>| x@)) == next(old(self).log().gen()),
            encode(recs@.map_values(|x: Vec<u8>| x@)).len() <= old(self).flushes().load() * (cap_of(old(self).n() as int) + 2),
        ensures
            final(self).inv(),
            final(self).dead() == (r is Err),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) <= old(self).flushes().blocks(encode(recs@.map_values(|x: Vec<u8>| x@)).len()) + old(self).n() / 2
                / 1361 + 8,
            final(self).n() == old(self).n(),
            final(self).flushes() == old(self).flushes(),
            final(self).count() == old(self).count(),
            final(self).since() == old(self).since(),
            r is Ok ==> {
                &&& final(self).log().settled()
                &&& final(self).log().gen() == next(old(self).log().gen())
                &&& final(self).log()@.synced == recs@.map_values(|x: Vec<u8>| x@)
                &&& final(self).log()@.buffered.len() == 0
                &&& final(self).log().room() == cap_of(old(self).n() as int) + 2 - old(self).flushes().blocks(
                    encode(recs@.map_values(|x: Vec<u8>| x@)).len(),
                )
            },
            r is Ok ==> final(self).file().pages == old(self).file().pages && final(self).file().gives == old(self).file().gives,
            r is Ok ==> forall|p: int| 0 <= p < old(self).count() && old(self).file().settled[p] ==> #[trigger] final(self).file().settled[p],
            steps(old(self).dev(), final(self).dev(), any()),
            old(self).log().sure() ==> steps(
                old(self).dev(),
                final(self).dev(),
                turned(old(self).n(), old(self).dev().media, recs@.map_values(|x: Vec<u8>| x@)),
            ),
            old(self).log().settled() ==> steps(
                old(self).dev(),
                final(self).dev(),
                both(old(self).n(), recs@.map_values(|x: Vec<u8>| x@), old(self).log()@.synced, old(self).file(), -1),
            ),
    {
        let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
        let ghost o = *self;
        let ghost (d0, l) = (self.dev@, self.log.part());
        let ghost cap = self.log.cap();
        proof {
            self.log.lemma_part(d0);
            lemma_fits(self.log.flushes(), rs, cap);
        }
        let r = self.log.turn(&mut self.dev, recs);
        proof {
            let d1 = self.dev@;
            Self::lemma_turned(&o, self, rs);
        }
        match r {
            Ok(()) => Ok(()),
            Err(_) => Err(IoError),
        }
    }

    proof fn lemma_turned(o: &Self, s: &Self, rs: Records)
        requires
            o.inv(),
            !o.dead(),
            s.file == o.file,
            s.log.inv(s.dev@),
            s.log.part() == o.log.part(),
            s.log.flushes() == o.log.flushes(),
            s.since == o.since,
            o.log.part().steps(o.dev@, s.dev@, any()),
            o.log.sure() ==> o.log.part().steps(o.dev@, s.dev@, either_turns(o.log.flushes(), o.log.part().on(o.dev@), rs)),
        ensures
            s.inv(),
            steps(o.dev(), s.dev(), any()),
            o.log.sure() ==> steps(o.dev(), s.dev(), turned(o.n(), o.dev().media, rs)),
            o.log.settled() ==> steps(o.dev(), s.dev(), both(o.n(), rs, o.log@.synced, o.file(), -1)),
            !s.dead() ==> s.file().pages == o.file().pages && s.file().gives == o.file().gives,
            !s.dead() ==> forall|p: int| 0 <= p < o.count() && o.file().settled[p] ==> #[trigger] s.file().settled[p],
    {
        let (d0, d1) = (o.dev@, s.dev@);
        let (l, f) = (o.log.part(), o.file.part());
        let m = l.on(d0);
        o.log.lemma_part(d0);
        o.file.lemma_quiet(d0);
        lemma_steps_weaken(d0, d1, |img: Image| any()(l.cut(img)) && l.beside(d0.media, img), any());
        if o.log.sure() {
            let k = o.log.flushes();
            let y = either_turns(k, m, rs);
            let q = |img: Image| y(l.cut(img)) && l.beside(d0.media, img);
            let t = turned(o.n(), d0.media, rs);
            assert forall|img: Image| #[trigger] q(img) implies t(img) by {
                lemma_head_kept(l, d0, o.n(), img);
                lemma_other(l, f, d0, img);
            }
            lemma_steps_weaken(d0, d1, q, t);
            if o.log.settled() {
                o.log.lemma_quiet(d0);
                let a = o.log@.synced;
                let b = both(o.n(), rs, a, o.file(), -1);
                assert forall|img: Image| #[trigger] t(img) implies b(img) by {
                    let g = log_of(o.n(), img);
                    assert(flushes_in(img) == k);
                    assert forall|r: Records| #[trigger] either_reads(k, g, r) implies r == rs || r == a by {
                        if r != rs {
                            assert(either_could(k, m, r));
                            let base = choose|base: Image| #[trigger] m.crash_image(base) && either_reads(k, base, r);
                            assert(either_yields(k, base, a, a));
                        }
                    }
                    lemma_yields(o.n(), img, rs, a);
                }
                lemma_steps_weaken(d0, d1, t, b);
            }
        }
        if !s.dead() {
            l.lemma_apart(f, d0, d1);
            lemma_headed(l, d0, d1, o.n());
        }
        lemma_always_part(l, d0, d1, o.n(), o.since() as int, o.flushes(), any());
        o.file.lemma_calm(d0, d1);
        lemma_last(d0, d1, any());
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
            final(self).dead() == (r is Err),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) == 1,
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            final(self).since() == old(self).since(),
            final(self).log() == old(self).log(),
            r is Ok ==> final(self).file().pages == old(self).file().pages.update(p as int, Some(d@)),
            r is Ok ==> forall|c: int| 0 <= c < old(self).count() && c != p ==> #[trigger] final(self).file().gives[c]
                == old(self).file().gives[c],
            r is Ok ==> forall|c: int| 0 <= c < old(self).count() && c != p && old(self).file().settled[c] ==> #[trigger] final(self).file().settled[c],
            steps(old(self).dev(), final(self).dev(), aside(old(self).dev().media, 1 + old(self).n() + p)),
            old(self).log().settled() ==> steps(
                old(self).dev(),
                final(self).dev(),
                both(old(self).n(), old(self).log()@.synced, old(self).log()@.synced, old(self).file(), p as int),
            ),
    {
        let r = self.file.write(&mut self.dev, p, d);
        proof {
            Self::lemma_file_step(old(self), self, p as int);
            lemma_aside(self.file.part(), p as int, old(self).dev@, self.dev@);
        }
        r
    }

    /// Settles every page that holds something.
    pub fn flush(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            final(self).dead() == (r is Err),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) == 1,
            final(self).n() == old(self).n(),
            final(self).count() == old(self).count(),
            final(self).since() == old(self).since(),
            final(self).log() == old(self).log(),
            r is Ok ==> final(self).file().pages == old(self).file().pages && final(self).file().gives == old(self).file().gives,
            r is Ok ==> forall|c: int| 0 <= c < old(self).count() && old(self).file().pages[c] is Some ==> #[trigger] final(self).file().settled[c],
            steps(old(self).dev(), final(self).dev(), aside(old(self).dev().media, -1)),
            old(self).log().settled() ==> steps(
                old(self).dev(),
                final(self).dev(),
                both(old(self).n(), old(self).log()@.synced, old(self).log()@.synced, old(self).file(), -1),
            ),
    {
        let r = self.file.flush(&mut self.dev);
        proof {
            Self::lemma_file_step(old(self), self, -1);
            lemma_flush_aside(self.file.part(), old(self).dev@, self.dev@);
        }
        r
    }

    /// `write`, after which everything a crash could leave since `d0` satisfies `q`, as it did before; `q` says nothing of the page.
    pub fn write_sat(&mut self, p: u64, d: Vec<u8>, Ghost(d0): Ghost<DiskState>, Ghost(q): Ghost<spec_fn(Image) -> bool>) -> (r: Result<
        (),
        IoError,
    >)
        requires
            old(self).inv(),
            !old(self).dead(),
            p < old(self).count(),
            d@.len() == PAGE,
            steps(d0, old(self).dev(), q),
            all_sat(old(self).dev().media, q),
            blind(q, 1 + old(self).n() + p),
        ensures
            final(self).inv(),
            final(self).dead() == (r is Err),
            final(self).kept(*old(self)),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) == 1,
            r is Ok ==> final(self).file().pages == old(self).file().pages.update(p as int, Some(d@)),
            r is Ok ==> forall|c: int| 0 <= c < old(self).count() && c != p ==> #[trigger] final(self).file().gives[c]
                == old(self).file().gives[c],
            r is Ok ==> forall|c: int| 0 <= c < old(self).count() && c != p && old(self).file().settled[c] ==> #[trigger] final(self).file().settled[c],
            steps(d0, final(self).dev(), q),
            all_sat(final(self).dev().media, q),
    {
        let ghost a = self.dev();
        proof {
            self.lemma_quiet();
        }
        let r = self.write(p, d);
        proof {
            lemma_aside_sat(a, self.dev(), 1 + self.n() + p, q);
            lemma_steps_trans(d0, a, self.dev(), q);
        }
        r
    }

    /// `flush`, likewise.
    pub fn flush_sat(&mut self, Ghost(d0): Ghost<DiskState>, Ghost(q): Ghost<spec_fn(Image) -> bool>) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            steps(d0, old(self).dev(), q),
            all_sat(old(self).dev().media, q),
        ensures
            final(self).inv(),
            final(self).dead() == (r is Err),
            final(self).kept(*old(self)),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) == 1,
            r is Ok ==> final(self).file().pages == old(self).file().pages && final(self).file().gives == old(self).file().gives,
            r is Ok ==> forall|c: int| 0 <= c < old(self).count() && old(self).file().pages[c] is Some ==> #[trigger] final(self).file().settled[c],
            steps(d0, final(self).dev(), q),
            all_sat(final(self).dev().media, q),
    {
        let ghost a = self.dev();
        proof {
            self.lemma_quiet();
        }
        let r = self.flush();
        proof {
            lemma_aside_sat(a, self.dev(), -1, q);
            lemma_steps_trans(d0, a, self.dev(), q);
        }
        r
    }

    /// What work on the pages leaves alone.
    pub open spec fn kept(self, o: Self) -> bool {
        &&& self.n() == o.n()
        &&& self.count() == o.count()
        &&& self.faulty() == o.faulty()
        &&& self.since() == o.since()
        &&& self.log() == o.log()
    }
}

/// What a crash can leave of a part after the header was found, one before could.
proof fn lemma_past_image(m0: Media, m2: Media, p: Part, x: Image)
    requires
        m0.wf(),
        flushed_past(m0, m2),
        p.lo >= 1,
        p.lo + p.n <= m0.may.len(),
        p.of(m2).crash_image(x),
    ensures
        p.of(m0).crash_image(x),
{
    assert forall|b: int| 0 <= b < x.len() implies block_image(p.of(m0).may[b], #[trigger] x[b]) by {
        let y = p.lo + b;
        assert(m2.cur[y] == m0.cur[y]);
        assert(block_image(p.of(m2).may[b], x[b]));
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] p.of(m0).may[b][i]).contains(x[b][i]) by {
            assert(p.of(m2).may[b][i].contains(x[b][i]));
            assert(m0.may[y][i].contains(m0.cur[y][i]));
        }
    }
}

/// Block 0 can be read as the header of a file with a log of kind `k` on `n` blocks.
spec fn heads_as(m0: Media, n: u64, k: Flushes) -> bool {
    exists|h: Seq<u8>| #[trigger] block_image(m0.may[0], h) && heads(page_of(0, h), n) && flushes_of(h) == k
}

/// Recovery of the log is sure if that of the file is.
proof fn lemma_sure_log(m0: Media, d2: DiskState, n: u64, k: Flushes)
    requires
        m0.wf(),
        d2.ready(),
        1 + n <= m0.may.len() <= u64::MAX,
        flushed_past(m0, d2.media),
        heads_as(m0, n, k),
        duo_sure(m0),
        log_ok(n as int),
    ensures
        either_sure(k, log_part(n).on(d2)),
{
    reveal(log_good);
    reveal(log_reads);
    let h = choose|h: Seq<u8>| #[trigger] block_image(m0.may[0], h) && heads(page_of(0, h), n) && flushes_of(h) == k;
    let f = file_part(n, m0.may.len());
    lemma_cur_image(m0);
    f.lemma_cut(m0, m0.cur);
    assert forall|l: Image| #[trigger] log_part(n).on(d2).crash_image(l) implies either_good(k, l) by {
        lemma_past_image(m0, d2.media, log_part(n), l);
        let img = lemma_glue(m0, n, h, l, f.cut(m0.cur));
        assert(readable(img));
        let j = choose|j: u64| #[trigger] laid(img, j) && log_good(j, img);
        assert(laid(img, n));
        lemma_laid(img, n, j);
    }
}

/// Opening the log: a crash meanwhile leaves the header, and a log and pages there could have been.
proof fn lemma_opening(m0: Media, a: DiskState, b: DiskState, n: u64, k: Flushes)
    requires
        m0.wf(),
        a.ready(),
        a.blocks() == m0.may.len() <= u64::MAX,
        headed(a.media, n),
        flushes_in(a.media.cur) == k,
        flushed_past(m0, a.media),
        heads_as(m0, n, k),
        log_part(n).steps(a, b, either_reopens(k, log_part(n).on(a))),
    ensures
        steps(a, b, opens(m0)),
{
    let p = log_part(n);
    let f = file_part(n, a.blocks());
    let y = either_reopens(k, p.on(a));
    let q = |img: Image| y(p.cut(img)) && p.beside(a.media, img);
    let r = opens(m0);
    let h = choose|h: Seq<u8>| #[trigger] block_image(m0.may[0], h) && heads(page_of(0, h), n) && flushes_of(h) == k;
    assert forall|img: Image| #[trigger] q(img) implies r(img) by {
        lemma_opening_one(m0, a, n, k, img);
    }
    lemma_steps_weaken(a, b, q, r);
}

/// The same once it is open.
proof fn lemma_opened_image(m0: Media, a: DiskState, b: DiskState, n: u64, k: Flushes, img: Image)
    requires
        m0.wf(),
        a.ready(),
        b.ready(),
        a.blocks() == m0.may.len() <= u64::MAX,
        headed(a.media, n),
        flushes_in(a.media.cur) == k,
        flushed_past(m0, a.media),
        heads_as(m0, n, k),
        log_part(n).steps(a, b, any()),
        forall|l: Image| #[trigger] log_part(n).on(b).crash_image(l) ==> either_reopens(k, log_part(n).on(a))(l),
        b.media.crash_image(img),
    ensures
        opens(m0)(img),
{
    let p = log_part(n);
    let f = file_part(n, a.blocks());
    p.lemma_cut(b.media, img);
    assert(p.beside(a.media, img)) by {
        assert forall|x: int| 0 <= x < img.len() && !p.has(x) implies block_image(a.media.may[x], #[trigger] img[x]) by {
            assert(tamer(a.media, b.media, x));
            assert(block_image(b.media.may[x], img[x]));
            assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] a.media.may[x][i]).contains(img[x][i]) by {
                assert(b.media.may[x][i].subset_of(a.media.may[x][i]));
                assert(b.media.may[x][i].contains(img[x][i]));
            }
        }
    }
    assert(p.on(b).crash_image(p.cut(img)));
    assert(log_of(n, img) == p.cut(img));
    lemma_opening_one(m0, a, n, k, img);
}

/// What `lemma_opening` says of one image.
proof fn lemma_opening_one(m0: Media, a: DiskState, n: u64, k: Flushes, img: Image)
    requires
        m0.wf(),
        a.ready(),
        a.blocks() == m0.may.len() <= u64::MAX,
        headed(a.media, n),
        flushes_in(a.media.cur) == k,
        flushed_past(m0, a.media),
        heads_as(m0, n, k),
        either_reopens(k, log_part(n).on(a))(log_of(n, img)),
        log_part(n).beside(a.media, img),
    ensures
        opens(m0)(img),
{
    reveal(log_good);
    reveal(log_reads);
    let p = log_part(n);
    let f = file_part(n, a.blocks());
    let h = choose|h: Seq<u8>| #[trigger] block_image(m0.may[0], h) && heads(page_of(0, h), n) && flushes_of(h) == k;
    lemma_head_kept(p, a, n, img);
    lemma_other(p, f, a, img);
    lemma_past_image(m0, a.media, f, file_of(n, img));
    assert(log_good(n, img));
    assert forall|j: u64, rs: Records| #[trigger] laid(img, j) && #[trigger] log_reads(j, img, rs) implies found(
        m0,
        j,
        rs,
        pages_of(file_of(j, img)),
    ) by {
        lemma_laid(img, n, j);
        assert(either_could(k, p.on(a), rs));
        let l = choose|l: Image| #[trigger] p.on(a).crash_image(l) && either_reads(k, l, rs);
        lemma_past_image(m0, a.media, p, l);
        let base = lemma_glue(m0, n, h, l, file_of(n, img));
        assert(laid(base, n));
        assert(log_reads(n, base, rs));
    }
}

proof fn lemma_opened(m0: Media, a: DiskState, b: DiskState, n: u64, k: Flushes)
    requires
        m0.wf(),
        a.ready(),
        b.ready(),
        a.blocks() == m0.may.len() <= u64::MAX,
        headed(a.media, n),
        flushes_in(a.media.cur) == k,
        flushed_past(m0, a.media),
        heads_as(m0, n, k),
        log_part(n).steps(a, b, any()),
        forall|l: Image| #[trigger] log_part(n).on(b).crash_image(l) ==> either_reopens(k, log_part(n).on(a))(l),
    ensures
        forall|img: Image| #[trigger] b.media.crash_image(img) ==> opens(m0)(img),
{
    assert forall|img: Image| #[trigger] b.media.crash_image(img) implies opens(m0)(img) by {
        lemma_opened_image(m0, a, b, n, k, img);
    }
}

proof fn lemma_found_all(m0: Media, d2: DiskState, n: u64, k: Flushes, rs: Records)
    requires
        m0.wf(),
        d2.ready(),
        log_ok(n as int),
        1 + n <= m0.may.len() <= u64::MAX,
        flushed_past(m0, d2.media),
        heads_as(m0, n, k),
        either_could(k, log_part(n).on(d2), rs),
    ensures
        forall|t: Pgs| #[trigger] picks(pages_view(file_part(n, m0.may.len()).on(d2)), t) ==> found(m0, n, rs, t),
{
    assert forall|t: Pgs| #[trigger] picks(pages_view(file_part(n, m0.may.len()).on(d2)), t) implies found(m0, n, rs, t) by {
        lemma_found(m0, d2, n, k, rs, t);
    }
}

/// Whatever the pages were read as, a crash could have left them, with the log that was found.
proof fn lemma_found(m0: Media, d2: DiskState, n: u64, k: Flushes, rs: Records, t: Pgs)
    requires
        m0.wf(),
        d2.ready(),
        log_ok(n as int),
        1 + n <= m0.may.len() <= u64::MAX,
        flushed_past(m0, d2.media),
        heads_as(m0, n, k),
        either_could(k, log_part(n).on(d2), rs),
        picks(pages_view(file_part(n, m0.may.len()).on(d2)), t),
    ensures
        found(m0, n, rs, t),
{
    reveal(log_good);
    reveal(log_reads);
    let fp = file_part(n, m0.may.len());
    let m = fp.on(d2);
    fp.lemma_wf(d2);
    let h = choose|h: Seq<u8>| #[trigger] block_image(m0.may[0], h) && heads(page_of(0, h), n) && flushes_of(h) == k;
    let l = choose|l: Image| #[trigger] log_part(n).on(d2).crash_image(l) && either_reads(k, l, rs);
    let f = Seq::new(t.len(), |b: int| choose|x: Seq<u8>| #[trigger] m.shows(b, x) && page_of(b, x) == t[b]);
    assert forall|b: int| 0 <= b < f.len() implies block_image(m.may[b], #[trigger] f[b]) && page_of(b, f[b]) == t[b] by {
        assert(pages_view(m).gives[b].contains(t[b]));
        lemma_shows(m, b, f[b]);
    }
    assert(m.crash_image(f));
    lemma_past_image(m0, d2.media, fp, f);
    lemma_past_image(m0, d2.media, log_part(n), l);
    let img = lemma_glue(m0, n, h, l, f);
    assert(laid(img, n));
    assert(pages_of(f) =~= t);
}

proof fn lemma_aside(p: Part, x: int, a: DiskState, b: DiskState)
    requires
        p.ready(a),
        0 <= x < p.n,
        p.moved(a, b),
        forall|c: int| 0 <= c < p.n && c != x ==> #[trigger] p.on(b).may[c] == p.on(a).may[c],
    ensures
        steps(a, b, aside(a.media, p.lo + x)),
{
    let q = aside(a.media, p.lo + x);
    assert forall|img: Image| #[trigger] b.media.crash_image(img) implies q(img) by {
        assert forall|y: int| 0 <= y < img.len() && y != p.lo + x implies block_image(a.media.may[y], #[trigger] img[y]) by {
            assert(block_image(b.media.may[y], img[y]));
            if p.has(y) {
                assert(p.on(b).may[y - p.lo] == p.on(a).may[y - p.lo]);
            } else {
                lemma_tame(a.media, b.media, y, img[y]);
            }
        }
    }
    lemma_steps_one(a, b, q);
}

proof fn lemma_tame(a: Media, b: Media, y: int, x: Seq<u8>)
    requires
        tamer(a, b, y),
        block_image(b.may[y], x),
    ensures
        block_image(a.may[y], x),
{
    assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] a.may[y][i]).contains(x[i]) by {
        assert(b.may[y][i].subset_of(a.may[y][i]));
        assert(b.may[y][i].contains(x[i]));
    }
}

proof fn lemma_flush_aside(p: Part, a: DiskState, b: DiskState)
    requires
        p.ready(a),
        p.moved(a, b),
        forall|img: Image| #[trigger] p.on(b).crash_image(img) ==> p.on(a).crash_image(img),
    ensures
        steps(a, b, aside(a.media, -1)),
{
    let q = aside(a.media, -1);
    assert forall|img: Image| #[trigger] b.media.crash_image(img) implies q(img) by {
        p.lemma_cut(b.media, img);
        assert(p.on(b).crash_image(p.cut(img)));
        assert(p.on(a).crash_image(p.cut(img)));
        assert forall|y: int| 0 <= y < img.len() implies block_image(a.media.may[y], #[trigger] img[y]) by {
            assert(block_image(b.media.may[y], img[y]));
            if p.has(y) {
                assert(p.cut(img)[y - p.lo] == img[y]);
            } else {
                lemma_tame(a.media, b.media, y, img[y]);
            }
        }
    }
    lemma_steps_one(a, b, q);
}

/// Rewriting the header and flushing leaves the rest as it was, now durable.
proof fn lemma_beyond_head(a: DiskState, b: DiskState, x: Seq<u8>)
    requires
        a.ready(),
        a.blocks() > 0,
        x.len() == BLOCK,
        b.media == a.media.write(0, x).flushed(),
    ensures
        flushed_past(a.media, b.media),
        (Part { lo: 0, n: 1 }).spares(a, b),
        b.media.may.len() == a.media.may.len(),
        b.blocks() == a.blocks(),
{
    let top = Part { lo: 0, n: 1 };
    lemma_write_wf(a.media, 0, x);
    lemma_flushed(a.media);
    assert forall|y: int| 1 <= y < a.blocks() implies #[trigger] b.media.cur[y] == a.media.cur[y] && b.media.loose[y]
        == a.media.loose[y] && b.media.may[y] == a.media.flushed().may[y] by {}
    assert forall|y: int| 0 <= y < a.media.may.len() && !top.has(y) implies #[trigger] tamer(a.media, b.media, y) by {
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] b.media.may[y][i]).subset_of(a.media.may[y][i]) by {
            assert(a.media.may[y][i].contains(a.media.cur[y][i]));
        }
    }
}

/// After a flush of the whole device every page that holds something is settled.
proof fn lemma_all_settled(f: PageStore, a: DiskState, d: DiskState)
    requires
        f.inv(d),
        f.part().ready(d),
        f.part().lo >= 1,
        a.ready(),
        d.ready(),
        a.blocks() == d.blocks(),
        flushed_past(a.media, d.media),
    ensures
        forall|p: int| 0 <= p < f.part().n && f.on(d).pages[p] is Some ==> #[trigger] f.on(d).settled[p],
{
    let part = f.part();
    part.lemma_wf(d);
    assert forall|p: int| 0 <= p < part.n && f.on(d).pages[p] is Some implies #[trigger] f.on(d).settled[p] by {
        let y = part.lo + p;
        assert(part.on(d).firm(p));
        assert(d.media.cur[y] == a.media.cur[y]);
        if !part.on(d).loose[p] {
            assert forall|i: int| 0 <= i < BLOCK implies #[trigger] part.on(d).may[p][i] == set![part.on(d).cur[p][i]] by {}
        }
        assert(part.on(d).solid(p));
    }
}

proof fn lemma_past_settled(f: PageStore, m0: Media, d: DiskState)
    requires
        f.inv(d),
        f.part().ready(d),
        f.part().lo >= 1,
        m0.wf(),
        d.ready(),
        m0.cur.len() == d.blocks(),
        flushed_past(m0, d.media),
    ensures
        forall|p: int| 0 <= p < f.part().n && f.on(d).pages[p] is Some ==> #[trigger] f.on(d).settled[p],
{
    let a = DiskState { media: m0, dead: false, faulty: d.faulty, trace: Seq::empty() };
    lemma_all_settled(f, a, d);
}

/// Rewriting a durable block as it is changes nothing for a crash.
proof fn lemma_past_picked(f: PageStore, m0: Media, d: DiskState, e: DiskState)
    requires
        f.inv(d),
        !d.dead,
        !e.dead,
        flushed_past(m0, d.media),
        m0.wf(),
        m0.may.len() == d.blocks(),
        f.part().lo >= 1,
        f.part().calm(d, e),
        f.on(e).gives == f.on(d).gives,
    ensures
        forall|x: Image| #[trigger] f.part().of(e.media).crash_image(x) ==> picks(f.on(e), pages_of(x)),
{
    let p = f.part();
    f.lemma_quiet(d);
    p.lemma_wf(d);
    p.lemma_calm(d, e);
    let m = p.on(d);
    assert forall|x: Image| #[trigger] p.of(e.media).crash_image(x) implies picks(f.on(e), pages_of(x)) by {
        p.lemma_calm_image(d, e);
        assert(m.crash_image(x));
        assert forall|b: int| 0 <= b < x.len() implies #[trigger] f.on(e).gives[b].contains(pages_of(x)[b]) by {
            let y = p.lo + b;
            assert(block_image(m.may[b], x[b]));
            assert(d.media.cur[y] == m0.cur[y]);
            if !m.loose[b] {
                assert(m.solid(b));
                lemma_solid(m, b, x);
            }
            assert(m.shows(b, x[b]) && page_of(b, x[b]) == pages_of(x)[b]);
            assert(f.on(d).gives[b].contains(pages_of(x)[b]));
        }
    }
}

proof fn lemma_same_write(m: Media, x: Seq<u8>, img: Image)
    requires
        m.wf(),
        m.cur.len() > 0,
        m.solid(0),
        m.cur[0] == x,
        m.write(0, x).crash_image(img),
    ensures
        m.crash_image(img),
{
    let w = m.write(0, x);
    assert(w.may[0] =~= m.may[0]) by {
        assert forall|i: int| 0 <= i < BLOCK implies w.may[0][i] == m.may[0][i] by {
            assert(m.may[0][i] == set![m.cur[0][i]]);
            assert(w.may[0][i] =~= m.may[0][i]);
        }
    }
    assert(w.may =~= m.may);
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

/// What block 0 says the file was made for, in one read; `None` if it cannot be read as ours. For a device not opened yet: no open asks this,
/// and no other contract speaks of it.
pub fn made_for<D: Disk>(dev: &D) -> (r: Option<Content>)
    requires
        dev@.ready(),
    ensures
        r matches Some(c) ==> dev@.faulty || dev@.blocks() > 0 && exists|b: Seq<u8>, n: u64, k: Flushes| #[trigger]
            block_image(dev@.media.may[0], b) && page_of(0, b) == Some(#[trigger] head(n, c, k)),
{
    if dev.blocks() == 0 {
        return None;
    }
    let ghost p = Part { lo: 0, n: 1 };
    let top = PageStore::new(Part { lo: 0, n: 1 });
    proof {
        p.lemma_wf(dev@);
    }
    let h = match top.read(dev, 0) {
        Ok(h) => h,
        Err(_) => return None,
    };
    let (n, c, k) = match read_head(&h) {
        Some(x) => x,
        None => return None,
    };
    proof {
        if !dev@.faulty {
            let b = choose|b: Seq<u8>| #[trigger] p.on(dev@).shows(0, b) && page_of(0, b) == Some(h@);
            lemma_shows(p.on(dev@), 0, b);
            assert(block_image(dev@.media.may[0], b) && page_of(0, b) == Some(head(n, c, k)));
        }
    }
    Some(c)
}

} // verus!
