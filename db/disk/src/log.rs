//! A log of blocks that grows by any number of blocks at once, and empties, atomically, with no assumption that a block is
//! written atomically.
//!
//! Block 0 is a head with a fixed payload; blocks `1 ..= n` hold the pages. Each block says in its last 12 bytes, the
//! flag, whether the next one belongs to the log. To append, the new blocks are written after the last and flushed; only
//! then is the last block's flag set, and flushed. A crash tears the flag at worst, and both readings of a torn flag
//! are right: the log before the append or after it. The flag is kept in three copies at least 4 bytes apart, so one
//! damaged read cannot turn a whole flag around.
#[allow(unused_imports)]
use crate::crc::*;
#[allow(unused_imports)]
use crate::disk::*;
use crate::part::*;
use vstd::prelude::*;

verus! {

/// Bytes of a block under the checksum, checksum included.
pub const BODY: usize = 4084;

/// Payload bytes a block can hold: the body less its length and checksum.
pub const DATA: usize = 4076;

pub open spec fn magic() -> Seq<u8> {
    seq![0x76, 0x64, 0x62, 0x6c, 0x6f, 0x67, 0x30, 0x31]
}

// --- format ---

/// The length, the payload, zeros up to `DATA`, the checksum.
pub open spec fn body(at: int, p: Seq<u8>) -> Seq<u8> {
    stamp(at, le32(p.len() as u32) + p + Seq::new((DATA - p.len()) as nat, |i: int| 0u8))
}

pub open spec fn block_of(at: int, p: Seq<u8>, next: bool) -> Seq<u8> {
    body(at, p) + Seq::new(12, |i: int| if next { 1u8 } else { 0u8 })
}

/// Every copy of the flag says the log goes on.
pub open spec fn set(x: Seq<u8>) -> bool {
    x[4084] == 1 && x[4088] == 1 && x[4092] == 1
}

/// No copy does.
pub open spec fn unset(x: Seq<u8>) -> bool {
    x[4084] != 1 && x[4088] != 1 && x[4092] != 1
}

/// Block `x` has payload `p`, whatever its flag.
pub open spec fn has_page(at: int, x: Seq<u8>, p: Seq<u8>) -> bool {
    x.len() == BLOCK && p.len() <= DATA && x.take(BODY as int) == body(at, p)
}

/// Block `x` has some payload.
pub open spec fn valid(at: int, x: Seq<u8>) -> bool {
    exists|p: Seq<u8>| has_page(at, x, p)
}

/// A block written for one place in the log is refused in every other.
pub proof fn lemma_misplaced(i: int, j: int, x: Seq<u8>)
    requires
        valid(i, x),
        i != j,
        0 <= i <= u32::MAX,
        0 <= j <= u32::MAX,
    ensures
        !valid(j, x),
{
    if valid(j, x) {
        let p = choose|p: Seq<u8>| has_page(i, x, p);
        let q = choose|q: Seq<u8>| has_page(j, x, q);
        lemma_body(i, p);
        lemma_body(j, q);
        lemma_place(i, j, x.take(BODY as int));
    }
}

/// The payload of block `i` of a log holding `pages`.
pub open spec fn page_at(pages: Seq<Seq<u8>>, i: int) -> Seq<u8> {
    if i == 0 {
        magic()
    } else {
        pages[i - 1]
    }
}

/// Recovery of `img` may yield `pages`. Only a torn flag leaves it a choice.
pub open spec fn holds(img: Image, pages: Seq<Seq<u8>>) -> bool {
    &&& pages.len() < img.len()
    &&& forall|i: int| 0 <= i <= pages.len() ==> has_page(i, #[trigger] img[i], page_at(pages, i))
    &&& forall|i: int| 0 <= i < pages.len() ==> !unset(#[trigger] img[i])
    &&& !set(img[pages.len() as int])
}

/// Recovery succeeds whichever way it reads torn flags: block `t` ends the log for sure and every block up to it is valid.
pub open spec fn good_to(img: Image, t: int) -> bool {
    &&& 0 <= t < img.len()
    &&& unset(img[t])
    &&& has_page(0, img[0], magic())
    &&& forall|i: int| 0 <= i <= t ==> valid(i, #[trigger] img[i])
}

pub open spec fn good(img: Image) -> bool {
    exists|t: int| good_to(img, t)
}

/// Recovery that succeeds yields something.
pub proof fn lemma_good_holds(img: Image) -> (pages: Seq<Seq<u8>>)
    requires
        good(img),
    ensures
        holds(img, pages),
{
    hide(body);
    let t = choose|t: int| good_to(img, t);
    let n = lemma_first_unset(img, t);
    let pages = Seq::new(n as nat, |i: int| choose|p: Seq<u8>| #[trigger] has_page(i + 1, img[i + 1], p));
    assert forall|i: int| 0 <= i <= pages.len() implies has_page(i, #[trigger] img[i], page_at(pages, i)) by {
        assert(valid(i, img[i]));
    }
    pages
}

proof fn lemma_first_unset(img: Image, t: int) -> (n: int)
    requires
        0 <= t < img.len(),
        unset(img[t]),
    ensures
        0 <= n <= t,
        unset(img[n]),
        forall|i: int| 0 <= i < n ==> !unset(#[trigger] img[i]),
    decreases t,
{
    if exists|i: int| 0 <= i < t && unset(#[trigger] img[i]) {
        let i = choose|i: int| 0 <= i < t && unset(#[trigger] img[i]);
        lemma_first_unset(img, i)
    } else {
        t
    }
}

/// Recovery of `img` succeeds and yields `a` or `b`.
pub open spec fn yields(img: Image, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>) -> bool {
    &&& good(img)
    &&& forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) ==> q == a || q == b
}

/// Whatever a crash at `m` leaves, recovery succeeds.
pub open spec fn sure(m: Media) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> good(img)
}

/// After a crash at `m` recovery may yield `q`.
pub open spec fn could(m: Media, q: Seq<Seq<u8>>) -> bool {
    exists|base: Image| #[trigger] m.crash_image(base) && holds(base, q)
}

/// What a crash during recovery of `m` leaves: recovery succeeds on it, with nothing it could not yield before.
pub open spec fn reopens(m: Media) -> spec_fn(Image) -> bool {
    |img: Image| good(img) && forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) ==> could(m, q)
}

/// The payloads `d` is cut into: all full but the last.
pub open spec fn chunks(d: Seq<u8>) -> Seq<Seq<u8>>
    decreases d.len(),
{
    if d.len() <= DATA {
        seq![d]
    } else {
        seq![d.take(DATA as int)] + chunks(d.skip(DATA as int))
    }
}

/// Blocks `chunks` needs.
pub open spec fn chunks_len(n: nat) -> nat {
    if n == 0 {
        1
    } else {
        (n + DATA - 1) as nat / DATA as nat
    }
}

/// More bytes fill no fewer blocks.
pub proof fn lemma_chunks_more(a: nat, b: nat)
    requires
        a <= b,
    ensures
        chunks_len(a) <= chunks_len(b),
{
}

pub proof fn lemma_chunks_len(d: Seq<u8>)
    ensures
        chunks(d).len() == chunks_len(d.len()),
    decreases d.len(),
{
    if d.len() > DATA {
        lemma_chunks_len(d.skip(DATA as int));
        let n = d.len() as int;
        assert((n + DATA - 1) / DATA as int == 1 + (n - DATA + DATA - 1) / DATA as int) by (nonlinear_arith)
            requires
                DATA == 4076,
        ;
    } else if d.len() > 0 {
        let n = d.len() as int;
        assert((n + DATA - 1) / DATA as int == 1) by (nonlinear_arith)
            requires
                0 < n <= DATA,
                DATA == 4076,
        ;
    }
}

// --- format lemmas ---

proof fn lemma_body(at: int, p: Seq<u8>)
    requires
        p.len() <= DATA,
    ensures
        body(at, p).len() == BODY,
        is_stamped(at, body(at, p)),
        body(at, p).subrange(0, 4) == le32(p.len() as u32),
        body(at, p).subrange(4, 4 + p.len() as int) == p,
        forall|m: int| 4 + p.len() <= m < BODY - 4 ==> #[trigger] body(at, p)[m] == 0,
{
    let d = le32(p.len() as u32) + p + Seq::new((DATA - p.len()) as nat, |i: int| 0u8);
    lemma_stamp(at, d);
    assert(body(at, p).subrange(0, 4) =~= le32(p.len() as u32));
    assert(body(at, p).subrange(4, 4 + p.len() as int) =~= p);
}

proof fn lemma_body_inj(at: int, p: Seq<u8>, q: Seq<u8>)
    requires
        p.len() <= DATA,
        q.len() <= DATA,
        body(at, p) == body(at, q),
    ensures
        p == q,
{
    lemma_body(at, p);
    lemma_body(at, q);
    lemma_le32_inj(p.len() as u32, q.len() as u32);
}

proof fn lemma_block_of(at: int, p: Seq<u8>, next: bool)
    requires
        p.len() <= DATA,
    ensures
        has_page(at, block_of(at, p, next), p),
        next ==> set(block_of(at, p, next)),
        !next ==> unset(block_of(at, p, next)),
        forall|i: int| BODY <= i < BLOCK ==> #[trigger] block_of(at, p, next)[i] == (if next { 1u8 } else { 0u8 }),
{
    lemma_body(at, p);
    assert(block_of(at, p, next).take(BODY as int) =~= body(at, p));
}

/// Two logs of one length in one image are the same.
proof fn lemma_same(img: Image, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    requires
        holds(img, a),
        holds(img, b),
        a.len() == b.len(),
    ensures
        a == b,
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        let x = img[i + 1];
        assert(has_page(i + 1, x, page_at(a, i + 1)));
        assert(has_page(i + 1, x, page_at(b, i + 1)));
        lemma_body_inj(i + 1, a[i], b[i]);
    }
    assert(a =~= b);
}

/// A log is the only one of its image that is as long as the first `from` blocks are flagged for sure.
proof fn lemma_unique(img: Image, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, from: int)
    requires
        holds(img, a),
        holds(img, b),
        0 <= from <= b.len(),
        forall|i: int| from <= i < a.len() ==> set(#[trigger] img[i]),
        unset(img[a.len() as int]),
    ensures
        a == b,
{
    if b.len() < a.len() {
        assert(set(img[b.len() as int]));
    } else if b.len() > a.len() {
        assert(!unset(img[a.len() as int]));
    }
    lemma_same(img, a, b);
}

/// A block whose bytes are each from `x` or `y`, two blocks with one body.
proof fn lemma_mix(at: int, x: Seq<u8>, y: Seq<u8>, z: Seq<u8>, p: Seq<u8>)
    requires
        has_page(at, x, p),
        has_page(at, y, p),
        z.len() == BLOCK,
        forall|i: int| 0 <= i < BLOCK ==> #[trigger] z[i] == x[i] || z[i] == y[i],
    ensures
        has_page(at, z, p),
{
    assert forall|i: int| 0 <= i < BODY implies z[i] == x[i] by {
        assert(x.take(BODY as int)[i] == x[i]);
        assert(y.take(BODY as int)[i] == y[i]);
        assert(z[i] == x[i] || z[i] == y[i]);
    }
    assert(z.take(BODY as int) =~= x.take(BODY as int));
}

// --- what is on the device between operations ---

/// The log holds `pages`, all of it durable; blocks after it can be anything.
pub open spec fn clean(m: Media, pages: Seq<Seq<u8>>) -> bool {
    &&& m.wf()
    &&& pages.len() < m.cur.len()
    &&& forall|i: int| 0 <= i < pages.len() ==> (#[trigger] pages[i]).len() <= DATA
    &&& forall|i: int| 0 <= i <= pages.len() ==> m.solid(i)
    &&& forall|i: int| 0 <= i <= pages.len() ==> #[trigger] m.cur[i] == block_of(i, page_at(pages, i), i < pages.len())
}

/// The image has exactly this log: every flag of it whole.
proof fn lemma_exact(img: Image, pages: Seq<Seq<u8>>)
    requires
        pages.len() < img.len(),
        forall|i: int| 0 <= i < pages.len() ==> (#[trigger] pages[i]).len() <= DATA,
        forall|i: int| 0 <= i <= pages.len() ==> #[trigger] img[i] == block_of(i, page_at(pages, i), i < pages.len()),
    ensures
        holds(img, pages),
        good_to(img, pages.len() as int),
        yields(img, pages, pages),
        forall|i: int| 0 <= i < pages.len() ==> set(#[trigger] img[i]),
{
    assert forall|i: int| 0 <= i <= pages.len() implies has_page(i, #[trigger] img[i], page_at(pages, i)) && (i < pages.len()
        ==> set(img[i])) && (i == pages.len() ==> unset(img[i])) by {
        lemma_block_of(i, page_at(pages, i), i < pages.len());
    }
    assert(has_page(0, img[0], page_at(pages, 0)));
    assert forall|i: int| 0 <= i <= pages.len() implies valid(i, #[trigger] img[i]) by {
        assert(has_page(i, img[i], page_at(pages, i)));
    }
    assert(good_to(img, pages.len() as int));
    assert forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) implies q == pages by {
        lemma_unique(img, pages, q, 0);
    }
}

pub proof fn lemma_clean(m: Media, pages: Seq<Seq<u8>>, img: Image)
    requires
        clean(m, pages),
        m.crash_image(img),
    ensures
        yields(img, pages, pages),
        holds(img, pages),
{
    assert forall|i: int| 0 <= i <= pages.len() implies #[trigger] img[i] == block_of(i, page_at(pages, i), i < pages.len()) by {
        assert(m.solid(i));
        lemma_solid(m, i, img);
        assert(m.cur[i] == block_of(i, page_at(pages, i), i < pages.len()));
    }
    lemma_exact(img, pages);
}

/// The one write that decides: block `at` of a clean log of `b` gets its flag from the other of two logs `a` and `b`,
/// where `a` ends at `at` and `b` goes on. Whichever way the write is torn, recovery yields one of the two.
proof fn lemma_flip(img: Image, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    requires
        a.len() < b.len() < img.len(),
        a == b.take(a.len() as int),
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).len() <= DATA,
        forall|i: int| 0 <= i <= b.len() && i != a.len() ==> #[trigger] img[i] == block_of(i, page_at(b, i), i < b.len()),
        has_page(a.len() as int, img[a.len() as int], page_at(b, a.len() as int)),
    ensures
        yields(img, a, b),
{
    hide(body);
    let n = a.len() as int;
    assert forall|i: int| 0 <= i <= b.len() implies has_page(i, #[trigger] img[i], page_at(b, i)) && (i < b.len() && i != n
        ==> set(img[i])) && (i == b.len() ==> unset(img[i])) by {
        if i != n {
            lemma_block_of(i, page_at(b, i), i < b.len());
        }
    }
    assert(has_page(0, img[0], page_at(b, 0)));
    assert forall|i: int| 0 <= i <= b.len() implies valid(i, #[trigger] img[i]) by {
        assert(has_page(i, img[i], page_at(b, i)));
    }
    assert(good_to(img, b.len() as int));
    assert forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) implies q == a || q == b by {
        if q.len() < n {
            assert(set(img[q.len() as int]));
        } else if q.len() == n {
            assert forall|i: int| 0 <= i <= n implies has_page(i, #[trigger] img[i], page_at(a, i)) by {
                assert(page_at(a, i) == page_at(b, i));
            }
            assert forall|i: int| 0 <= i < n implies !unset(#[trigger] img[i]) by {
                assert(set(img[i]));
            }
            assert(holds(img, a));
            lemma_same(img, a, q);
        } else {
            assert(!unset(img[n]));
            assert(holds(img, b));
            lemma_unique(img, b, q, n + 1);
        }
    }
}

/// `y`, left by a crash while a block that could be anything of `may` is written back as read, has page `p`, and its flag can be read
/// only in ways it could be before.
pub open spec fn reads_like(at: int, y: Seq<u8>, may: Seq<Set<u8>>, p: Seq<u8>) -> bool {
    &&& has_page(at, y, p)
    &&& !unset(y) ==> exists|z: Seq<u8>| #[trigger] block_image(may, z) && has_page(at, z, p) && !unset(z)
    &&& !set(y) ==> exists|z: Seq<u8>| #[trigger] block_image(may, z) && has_page(at, z, p) && !set(z)
}

/// A block valid whatever the crash left has one payload.
proof fn lemma_one_page(at: int, may: Seq<Set<u8>>, x: Seq<u8>, y: Seq<u8>, p: Seq<u8>)
    requires
        block_image(may, x),
        block_image(may, y),
        has_page(at, x, p),
        forall|z: Seq<u8>| #[trigger] block_image(may, z) ==> valid(at, z),
    ensures
        has_page(at, y, p),
{
    assert forall|i: int| 0 <= i < BODY implies x[i] == y[i] by {
        if x[i] != y[i] {
            let z = x.update(i, y[i]);
            assert(block_image(may, z)) by {
                assert forall|k: int| 0 <= k < BLOCK implies (#[trigger] may[k]).contains(z[k]) by {}
            }
            let q = choose|q: Seq<u8>| has_page(at, z, q);
            lemma_body(at, p);
            lemma_body(at, q);
            let (g, h) = (x.take(BODY as int), z.take(BODY as int));
            assert(near_at(g, h, i));
            lemma_stamp_burst(at, g, h, i);
            assert(g[i] == h[i]);
        }
    }
    assert(x.take(BODY as int) =~= y.take(BODY as int));
}

/// Writing a block back as it was read, torn anywhere.
proof fn lemma_back(at: int, may: Seq<Set<u8>>, x: Seq<u8>, p: Seq<u8>, next: bool, y: Seq<u8>)
    requires
        block_image(may, x),
        has_page(at, x, p),
        next ==> !unset(x),
        !next ==> !set(x),
        forall|z: Seq<u8>| #[trigger] block_image(may, z) ==> valid(at, z),
        y.len() == BLOCK,
        forall|k: int| 0 <= k < BLOCK ==> #[trigger] may[k].contains(y[k]) || y[k] == block_of(at, p, next)[k],
    ensures
        reads_like(at, y, may, p),
{
    let d = block_of(at, p, next);
    lemma_block_of(at, p, next);
    assert forall|i: int| 0 <= i < BODY implies x[i] == y[i] by {
        if may[i].contains(y[i]) {
            let z = x.update(i, y[i]);
            assert(block_image(may, z)) by {
                assert forall|k: int| 0 <= k < BLOCK implies (#[trigger] may[k]).contains(z[k]) by {}
            }
            lemma_one_page(at, may, x, z, p);
            assert(x.take(BODY as int)[i] == z.take(BODY as int)[i]);
        } else {
            assert(x.take(BODY as int)[i] == d.take(BODY as int)[i]);
        }
    }
    assert(x.take(BODY as int) =~= y.take(BODY as int));
    let flag = |c: int, v: u8| x.update(c, v);
    assert forall|c: int, v: u8| BODY <= c < BLOCK && may[c].contains(v) implies block_image(may, #[trigger] flag(c, v)) && has_page(at,
        flag(c, v),
        p,
    ) by {
        let z = flag(c, v);
        assert forall|k: int| 0 <= k < BLOCK implies (#[trigger] may[k]).contains(z[k]) by {}
        assert(z.take(BODY as int) =~= x.take(BODY as int));
    }
    assert(may[4084].contains(y[4084]) || y[4084] == d[4084]);
    assert(may[4088].contains(y[4088]) || y[4088] == d[4088]);
    assert(may[4092].contains(y[4092]) || y[4092] == d[4092]);
    if next && !set(y) {
        let c = if y[4084] != 1 { 4084int } else if y[4088] != 1 { 4088 } else { 4092 };
        let z = flag(c, y[c]);
        assert(block_image(may, z) && has_page(at, z, p) && !set(z));
    }
    if !next && !unset(y) {
        let c = if y[4084] == 1 { 4084int } else if y[4088] == 1 { 4088 } else { 4092 };
        let z = flag(c, y[c]);
        assert(block_image(may, z) && has_page(at, z, p) && !unset(z));
    }
}

// --- code ---

pub enum LogError {
    /// The device failed, now or earlier.
    Io,
    /// Not a log, or a damaged one.
    Corrupt,
}

/// A log on part `part` of a device. The device is passed to every call.
pub struct Log {
    part: Part,
    crc: Crc,
    /// Pages in the log, and so the index of its last block.
    n: u64,
    /// The last block.
    last: Vec<u8>,
    pages: Ghost<Seq<Seq<u8>>>,
}

fn magic_exec() -> (r: Vec<u8>)
    ensures
        r@ == magic(),
{
    let r = vec![0x76, 0x64, 0x62, 0x6c, 0x6f, 0x67, 0x30, 0x31];
    assert(r@ =~= magic());
    r
}

/// The block holding bytes `from .. to` of `d`.
fn make_block(crc: &Crc, at: u64, d: &[u8], from: usize, to: usize, next: bool) -> (r: Vec<u8>)
    requires
        crc.inv(),
        from <= to <= d@.len(),
        to - from <= DATA,
    ensures
        r@ == block_of(at as int, d@.subrange(from as int, to as int), next),
        r@.len() == BLOCK,
{
    let ghost p = d@.subrange(from as int, to as int);
    let mut x: Vec<u8> = Vec::with_capacity(BLOCK);
    push_le32(&mut x, (to - from) as u32);
    let mut i = from;
    while i < to
        invariant
            from <= i <= to <= d@.len(),
            p == d@.subrange(from as int, to as int),
            x@ == le32(p.len() as u32) + p.take(i - from),
        decreases to - i,
    {
        x.push(d[i]);
        i += 1;
        assert(x@ =~= le32(p.len() as u32) + p.take(i - from));
    }
    assert(p.take(to - from) =~= p);
    while x.len() < BODY - 4
        invariant
            p.len() <= DATA,
            4 + p.len() <= x@.len() <= BODY - 4,
            x@ == le32(p.len() as u32) + p + Seq::new((x@.len() - 4 - p.len()) as nat, |i: int| 0u8),
        decreases BODY - x@.len(),
    {
        x.push(0);
        assert(x@ =~= le32(p.len() as u32) + p + Seq::new((x@.len() - 4 - p.len()) as nat, |i: int| 0u8));
    }
    crc.stamp(at, &mut x);
    proof {
        lemma_body(at as int, p);
        assert(x@ == body(at as int, p));
    }
    set_flag(&mut x, BODY, next);
    assert(x@ =~= block_of(at as int, p, next));
    x
}

/// Makes the flag, from byte `BODY` on, `next`.
fn set_flag(x: &mut Vec<u8>, keep: usize, next: bool)
    requires
        keep == BODY,
        old(x)@.len() >= BODY,
    ensures
        final(x)@ == old(x)@.take(BODY as int) + Seq::new(12, |i: int| if next { 1u8 } else { 0u8 }),
{
    let ghost b = x@.take(BODY as int);
    x.truncate(keep);
    let f: u8 = if next { 1 } else { 0 };
    assert(x@ =~= b);
    while x.len() < BLOCK
        invariant
            b.len() == BODY,
            BODY <= x@.len() <= BLOCK,
            f == (if next { 1u8 } else { 0u8 }),
            x@ == b + Seq::new((x@.len() - BODY) as nat, |i: int| f),
        decreases BLOCK - x@.len(),
    {
        x.push(f);
        assert(x@ =~= b + Seq::new((x@.len() - BODY) as nat, |i: int| f));
    }
    assert(x@ =~= b + Seq::new(12, |i: int| if next { 1u8 } else { 0u8 }));
}

/// The payload in what was read.
fn payload(got: &[u8], n: usize) -> (p: Vec<u8>)
    requires
        n <= DATA,
        got@.len() == BLOCK,
    ensures
        p@ == got@.subrange(4, 4 + n as int),
{
    let mut p: Vec<u8> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            i <= n <= DATA,
            got@.len() == BLOCK,
            p@ == got@.subrange(4, 4 + i),
        decreases n - i,
    {
        p.push(got[4 + i]);
        i += 1;
        assert(p@ =~= got@.subrange(4, 4 + i));
    }
    p
}

/// Whether the rest of the body is padding.
fn padded(got: &[u8], n: usize) -> (r: bool)
    requires
        n <= DATA,
        got@.len() == BLOCK,
    ensures
        r <==> forall|m: int| 4 + n <= m < BODY - 4 ==> got@[m] == 0,
{
    let mut j = 4 + n;
    while j < BODY - 4
        invariant
            4 + n <= j <= BODY - 4,
            got@.len() == BLOCK,
            forall|m: int| 4 + n <= m < j ==> got@[m] == 0,
        decreases BODY - j,
    {
        if got[j] != 0 {
            return false;
        }
        j += 1;
    }
    true
}

/// The flag of `x` as most of its three copies in what was read say.
fn flag_of(got: &[u8], Ghost(x): Ghost<Seq<u8>>) -> (next: bool)
    requires
        x.len() == BLOCK,
        near(x, got@),
    ensures
        next ==> !unset(x),
        !next ==> !set(x),
{
    let ghost k = choose|k: int| #[trigger] near_at(x, got@, k);
    let (a, b, c) = (got[4084] == 1, got[4088] == 1, got[4092] == 1);
    proof {
        assert(!(k <= 4084 < k + 4) ==> got@[4084] == x[4084]);
        assert(!(k <= 4088 < k + 4) ==> got@[4088] == x[4088]);
        assert(!(k <= 4092 < k + 4) ==> got@[4092] == x[4092]);
    }
    (a && b) || (a && c) || (b && c)
}

/// What is stamped, says its length and is padded is a body.
proof fn lemma_is_body(at: int, g: Seq<u8>, n: int)
    requires
        g.len() == BODY,
        is_stamped(at, g),
        0 <= n <= DATA,
        g.subrange(0, 4) == le32(n as u32),
        forall|m: int| 4 + n <= m < BODY - 4 ==> #[trigger] g[m] == 0,
    ensures
        g == body(at, g.subrange(4, 4 + n)),
{
    let q = g.subrange(4, 4 + n);
    let d = le32(n as u32) + q + Seq::new((DATA - n) as nat, |i: int| 0u8);
    assert forall|m: int| 0 <= m < BODY - 4 implies g[m] == d[m] by {
        if m < 4 {
            assert(g.subrange(0, 4)[m] == g[m]);
        }
    }
    assert(g.take(BODY - 4) =~= d);
    lemma_stamped(at, g);
}

/// What a read of block `x` tells: the payload and a way to read its flag, `None` if damaged.
fn parse(crc: &Crc, at: u64, got: &[u8], Ghost(x): Ghost<Seq<u8>>) -> (r: Option<(Vec<u8>, bool)>)
    requires
        crc.inv(),
        x.len() == BLOCK,
        near(x, got@),
    ensures
        r matches Some((p, next)) ==> {
            &&& p@.len() <= DATA
            &&& valid(at as int, x) || got@ == x ==> has_page(at as int, x, p@)
            &&& next ==> !unset(x)
            &&& !next ==> !set(x)
        },
        r is None ==> got@ != x || !valid(at as int, x),
{
    hide(body);
    hide(is_stamped);
    let ghost k = choose|k: int| #[trigger] near_at(x, got@, k);
    let sealed = crc.check_at(at, got, BODY);
    let ghost g = got@.take(BODY as int);
    let ghost y = x.take(BODY as int);
    proof {
        if valid(at as int, x) {
            let q = choose|q: Seq<u8>| has_page(at as int, x, q);
            lemma_body(at as int, q);
            if sealed {
                assert forall|i: int| 0 <= i < y.len() && !(k <= i < k + 4) implies #[trigger] g[i] == y[i] by {
                    assert(got@[i] == x[i]);
                }
                lemma_stamp_burst(at as int, y, g, k);
            }
        }
    }
    if !sealed {
        return None;
    }
    let n = read_le32(got, 0) as usize;
    proof {
        if valid(at as int, x) {
            let q = choose|q: Seq<u8>| has_page(at as int, x, q);
            assert(got@.subrange(0, 4) =~= g.subrange(0, 4));
            lemma_body(at as int, q);
            lemma_le32_inj(n as u32, q.len() as u32);
            assert(got@.subrange(4, 4 + n as int) =~= g.subrange(4, 4 + n as int));
        }
    }
    if n > DATA {
        return None;
    }
    if !padded(got, n) {
        proof {
            if valid(at as int, x) {
                let q = choose|q: Seq<u8>| q.len() == n && has_page(at as int, x, q);
                assert forall|m: int| 4 + n <= m < BODY - 4 implies got@[m] == 0 by {
                    assert(body(at as int, q)[m] == 0);
                    assert(g[m] == got@[m]);
                }
            }
        }
        return None;
    }
    proof {
        assert(got@.subrange(0, 4) =~= g.subrange(0, 4));
        assert(got@.subrange(4, 4 + n as int) =~= g.subrange(4, 4 + n as int));
        lemma_is_body(at as int, g, n as int);
    }
    Some((payload(got, n), flag_of(got, Ghost(x))))
}

/// Recovery of `m0` has looked at `i` blocks, whose pages are `ps`, and written them back; the rest is untouched.
spec fn scanning(m: Media, m0: Media, ps: Seq<Seq<u8>>, i: int) -> bool {
    &&& m.wf()
    &&& m0.wf()
    &&& m.cur.len() == m0.cur.len()
    &&& 0 <= i <= m.cur.len()
    &&& forall|j: int, y: Seq<u8>| i <= j < m.cur.len() && #[trigger] block_image(m.may[j], y) ==> block_image(m0.may[j], y)
    &&& forall|j: int, y: Seq<u8>|
        0 <= j < i && #[trigger] block_image(m.may[j], y) ==> reads_like(j, y, m0.may[j], page_at(ps, j))
}

/// Block `j` was `x` when it was read, and holds a page of the log.
spec fn was(m0: Media, ps: Seq<Seq<u8>>, x: Seq<u8>, j: int) -> bool {
    block_image(m0.may[j], x) && has_page(j, x, page_at(ps, j))
}

/// The first `i` blocks were `xs` when they were read, which go on, with these pages.
spec fn scanned(m0: Media, xs: Image, ps: Seq<Seq<u8>>, i: int) -> bool {
    &&& xs.len() == i
    &&& forall|j: int| 0 <= j < i ==> was(m0, ps, #[trigger] xs[j], j) && !unset(xs[j])
}

/// Blocks as they were read, or as the choice `f` says, are what the crash can have left.
proof fn lemma_mixed(m0: Media, m: Media, img: Image, n: int, f: spec_fn(int) -> Seq<u8>)
    requires
        m0.wf(),
        m.wf(),
        m.cur.len() == m0.cur.len(),
        0 <= n <= m.cur.len(),
        m.crash_image(img),
        forall|j: int, y: Seq<u8>| n <= j < m.cur.len() && #[trigger] block_image(m.may[j], y) ==> block_image(m0.may[j], y),
        forall|j: int| 0 <= j < n ==> block_image(m0.may[j], #[trigger] f(j)),
    ensures
        m0.crash_image(Seq::new(img.len(), |j: int| if j < n { f(j) } else { img[j] })),
{
    let b = Seq::new(img.len(), |j: int| if j < n { f(j) } else { img[j] });
    assert forall|j: int| 0 <= j < b.len() implies block_image(m0.may[j], #[trigger] b[j]) by {
        if j >= n {
            assert(block_image(m.may[j], img[j]));
        }
    }
}

/// A crash when `n` blocks were looked at, all but the last of which go on.
proof fn lemma_scanning(m: Media, m0: Media, xs: Image, ps: Seq<Seq<u8>>, n: int, img: Image)
    requires
        scanning(m, m0, ps, n),
        sure(m0),
        xs.len() == n,
        forall|j: int| 0 <= j < n ==> was(m0, ps, #[trigger] xs[j], j),
        forall|j: int| 0 <= j < n - 1 ==> !unset(#[trigger] xs[j]),
        m.crash_image(img),
    ensures
        reopens(m0)(img),
{
    assert forall|j: int| 0 <= j < n implies reads_like(j, #[trigger] img[j], m0.may[j], page_at(ps, j)) by {
        assert(block_image(m.may[j], img[j]));
    }
    lemma_scanning_good(m, m0, xs, ps, n, img);
    assert forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) implies could(m0, q) by {
        lemma_scanning_holds(m, m0, xs, ps, n, img, q);
    }
}

proof fn lemma_scanning_good(m: Media, m0: Media, xs: Image, ps: Seq<Seq<u8>>, n: int, img: Image)
    requires
        scanning(m, m0, ps, n),
        sure(m0),
        xs.len() == n,
        forall|j: int| 0 <= j < n ==> was(m0, ps, #[trigger] xs[j], j),
        forall|j: int| 0 <= j < n - 1 ==> !unset(#[trigger] xs[j]),
        m.crash_image(img),
        forall|j: int| 0 <= j < n ==> reads_like(j, #[trigger] img[j], m0.may[j], page_at(ps, j)),
    ensures
        good(img),
{
    hide(body);
    // the reading that goes on as far as any
    let on = n > 0 && !unset(img[n - 1]);
    let far = choose|z: Seq<u8>| #[trigger] block_image(m0.may[n - 1], z) && has_page(n - 1, z, page_at(ps, n - 1)) && !unset(z);
    let f = |j: int| if j == n - 1 && on { far } else { xs[j] };
    assert forall|j: int| 0 <= j < n implies block_image(m0.may[j], #[trigger] f(j)) by {
        assert(was(m0, ps, xs[j], j));
        assert(reads_like(j, img[j], m0.may[j], page_at(ps, j)));
    }
    let b = Seq::new(img.len(), |j: int| if j < n { f(j) } else { img[j] });
    lemma_mixed(m0, m, img, n, f);
    assert(good(b));
    let t = choose|t: int| good_to(b, t);
    if t < n - 1 {
        assert(!unset(xs[t]));
        assert(b[t] == xs[t]);
    }
    if n > 0 {
        assert(reads_like(n - 1, img[n - 1], m0.may[n - 1], page_at(ps, n - 1)));
        assert(b[n - 1] == f(n - 1));
    }
    assert forall|j: int| 0 <= j <= t implies valid(j, #[trigger] img[j]) by {
        if j >= n {
            assert(valid(j, b[j]));
        } else {
            assert(reads_like(j, img[j], m0.may[j], page_at(ps, j)));
        }
    }
    if n > 0 {
        assert(reads_like(0, img[0], m0.may[0], page_at(ps, 0)));
    }
    assert(good_to(img, t));
}

proof fn lemma_scanning_holds(m: Media, m0: Media, xs: Image, ps: Seq<Seq<u8>>, n: int, img: Image, q: Seq<Seq<u8>>)
    requires
        scanning(m, m0, ps, n),
        xs.len() == n,
        forall|j: int| 0 <= j < n ==> was(m0, ps, #[trigger] xs[j], j),
        forall|j: int| 0 <= j < n - 1 ==> !unset(#[trigger] xs[j]),
        m.crash_image(img),
        forall|j: int| 0 <= j < n ==> reads_like(j, #[trigger] img[j], m0.may[j], page_at(ps, j)),
        holds(img, q),
    ensures
        could(m0, q),
{
    let l = q.len() as int;
    let on = |j: int| choose|z: Seq<u8>| #[trigger] block_image(m0.may[j], z) && has_page(j, z, page_at(ps, j)) && !unset(z);
    let end = |j: int| choose|z: Seq<u8>| #[trigger] block_image(m0.may[j], z) && has_page(j, z, page_at(ps, j)) && !set(z);
    let f = |j: int| if j < l { on(j) } else if j == l { end(j) } else { xs[j] };
    assert forall|j: int| 0 <= j < n implies block_image(m0.may[j], #[trigger] f(j)) && has_page(j, f(j), page_at(ps, j)) && (j < l
        ==> !unset(f(j))) && (j == l ==> !set(f(j))) by {
        assert(reads_like(j, img[j], m0.may[j], page_at(ps, j)));
        assert(was(m0, ps, xs[j], j));
    }
    lemma_mixed(m0, m, img, n, f);
    let b = Seq::new(img.len(), |j: int| if j < n { f(j) } else { img[j] });
    assert forall|j: int| 0 <= j <= l implies has_page(j, #[trigger] b[j], page_at(q, j)) by {
        assert(has_page(j, img[j], page_at(q, j)));
        if j < n {
            assert(reads_like(j, img[j], m0.may[j], page_at(ps, j)));
            assert(b[j] == f(j));
            lemma_body_inj(j, page_at(ps, j), page_at(q, j));
        }
    }
    assert forall|j: int| 0 <= j < l implies !unset(#[trigger] b[j]) by {
        if j < n {
            assert(b[j] == f(j));
        } else {
            assert(b[j] == img[j]);
        }
    }
    if l < n {
        assert(b[l] == f(l));
    } else {
        assert(b[l] == img[l]);
    }
    assert(holds(b, q));
}

/// When recovery is sure to succeed, the block after those that go on is valid.
proof fn lemma_goes_on(m0: Media, xs: Image, ps: Seq<Seq<u8>>, i: int)
    requires
        m0.wf(),
        sure(m0),
        scanned(m0, xs, ps, i),
        i <= m0.cur.len(),
    ensures
        i < m0.cur.len(),
        forall|y: Seq<u8>| #[trigger] block_image(m0.may[i], y) ==> valid(i, y) && (i == 0 ==> has_page(i, y, magic())),
{
    lemma_cur_image(m0);
    let f = |j: int| xs[j];
    assert forall|j: int| 0 <= j < i implies block_image(m0.may[j], #[trigger] f(j)) by {
        assert(was(m0, ps, xs[j], j));
    }
    let g = |y: Seq<u8>, j: int| if j < i { xs[j] } else { y };
    lemma_mixed(m0, m0, m0.cur, i, f);
    let b = Seq::new(m0.cur.len(), |j: int| if j < i { f(j) } else { m0.cur[j] });
    assert(good(b));
    let t = choose|t: int| good_to(b, t);
    if t < i {
        assert(b[t] == xs[t]);
    }
    assert forall|y: Seq<u8>| #[trigger] block_image(m0.may[i], y) implies valid(i, y) && (i == 0 ==> has_page(i, y, magic())) by {
        let h = |j: int| g(y, j);
        assert forall|j: int| 0 <= j < i + 1 implies block_image(m0.may[j], #[trigger] h(j)) by {
            if j < i {
                assert(was(m0, ps, xs[j], j));
            }
        }
        lemma_mixed(m0, m0, m0.cur, i + 1, h);
        let c = Seq::new(m0.cur.len(), |j: int| if j < i + 1 { h(j) } else { m0.cur[j] });
        assert(good(c));
        let t = choose|t: int| good_to(c, t);
        if t < i {
            assert(c[t] == xs[t]);
        }
        assert(c[i] == y);
        assert(valid(i, c[i]));
    }
}

proof fn lemma_scan_write(m: Media, m0: Media, ps: Seq<Seq<u8>>, ps1: Seq<Seq<u8>>, i: int, x: Seq<u8>, p: Seq<u8>, next: bool)
    requires
        scanning(m, m0, ps, i),
        0 <= i < m0.cur.len(),
        grown(ps, ps1, i, p),
        block_image(m.may[i], x),
        has_page(i, x, p),
        next ==> !unset(x),
        !next ==> !set(x),
        forall|z: Seq<u8>| #[trigger] block_image(m0.may[i], z) ==> valid(i, z),
    ensures
        scanning(m.write(i, block_of(i, p, next)), m0, ps1, i + 1),
        was(m0, ps1, x, i),
{
    let d = block_of(i, p, next);
    let w = m.write(i, d);
    lemma_block_of(i, p, next);
    lemma_write_wf(m, i, d);
    assert(block_image(m0.may[i], x));
    assert forall|j: int, y: Seq<u8>| i + 1 <= j < m.cur.len() && #[trigger] block_image(w.may[j], y) implies block_image(m0.may[j], y) by {
        assert(block_image(m.may[j], y));
    }
    assert forall|j: int, y: Seq<u8>| 0 <= j < i + 1 && #[trigger] block_image(w.may[j], y) implies reads_like(j,
        y,
        m0.may[j],
        page_at(ps1, j),
    ) by {
        if j == i {
            assert forall|k: int| 0 <= k < BLOCK implies #[trigger] m0.may[i][k].contains(y[k]) || y[k] == d[k] by {
                assert(w.may[i][k].contains(y[k]));
                if m.may[i][k].contains(y[k]) {
                    let z = x.update(k, y[k]);
                    assert(block_image(m.may[i], z)) by {
                        assert forall|l: int| 0 <= l < BLOCK implies (#[trigger] m.may[i][l]).contains(z[l]) by {}
                    }
                    assert(block_image(m0.may[i], z));
                    assert(m0.may[i][k].contains(z[k]));
                }
            }
            lemma_back(i, m0.may[i], x, p, next, y);
        } else {
            assert(block_image(m.may[j], y));
            assert(page_at(ps1, j) == page_at(ps, j));
        }
    }
}

/// The first `i` blocks were written back with these pages and whole flags.
spec fn rewritten(m: Media, pages: Seq<Seq<u8>>, i: int) -> bool {
    &&& forall|j: int| 0 <= j < pages.len() ==> (#[trigger] pages[j]).len() <= DATA
    &&& forall|j: int| 0 <= j < i ==> #[trigger] m.cur[j] == block_of(j, page_at(pages, j), true) && !m.loose[j]
}

proof fn lemma_rewritten_none(m: Media, pages: Seq<Seq<u8>>)
    requires
        pages.len() == 0,
    ensures
        rewritten(m, pages, 0),
{
}

/// `pages1` is `pages` with the payload of block `i`.
spec fn grown(pages: Seq<Seq<u8>>, pages1: Seq<Seq<u8>>, i: int, p: Seq<u8>) -> bool {
    &&& p.len() <= DATA
    &&& i == 0 ==> pages.len() == 0 && pages1 == pages && p == magic()
    &&& i > 0 ==> pages.len() == i - 1 && pages1 == pages.push(p)
}

proof fn lemma_rewritten_next(m: Media, pages: Seq<Seq<u8>>, pages1: Seq<Seq<u8>>, i: int, p: Seq<u8>)
    requires
        m.wf(),
        rewritten(m, pages, i),
        0 <= i < m.cur.len(),
        grown(pages, pages1, i, p),
    ensures
        rewritten(m.write(i, block_of(i, p, true)), pages1, i + 1),
{
    let w = m.write(i, block_of(i, p, true));
    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] w.cur[j] == block_of(j, page_at(pages1, j), true) && !w.loose[j] by {
        if j < i {
            assert(m.cur[j] == block_of(j, page_at(pages, j), true));
        }
    }
}

proof fn lemma_rewritten_last(m: Media, pages: Seq<Seq<u8>>, pages1: Seq<Seq<u8>>, i: int, p: Seq<u8>)
    requires
        m.wf(),
        rewritten(m, pages, i),
        0 <= i < m.cur.len(),
        grown(pages, pages1, i, p),
    ensures
        clean(m.write(i, block_of(i, p, false)).flushed(), pages1),
{
    let w = m.write(i, block_of(i, p, false));
    lemma_block_of(i, p, false);
    lemma_write_wf(m, i, block_of(i, p, false));
    lemma_flushed(w);
    assert forall|j: int| 0 <= j <= pages1.len() implies #[trigger] w.flushed().cur[j] == block_of(j,
        page_at(pages1, j),
        j < pages1.len(),
    ) && w.flushed().solid(j) by {
        if j < i {
            assert(m.cur[j] == block_of(j, page_at(pages, j), true));
        }
        assert(w.firm(j));
    }
}

/// Block `i` was read as `x`, and goes on.
proof fn lemma_scanned_next(m0: Media, xs: Image, ps: Seq<Seq<u8>>, ps1: Seq<Seq<u8>>, i: int, x: Seq<u8>, p: Seq<u8>)
    requires
        scanned(m0, xs, ps, i),
        i >= 0,
        grown(ps, ps1, i, p),
        block_image(m0.may[i], x),
        has_page(i, x, p),
        !unset(x),
    ensures
        scanned(m0, xs.push(x), ps1, i + 1),
{
    let ys = xs.push(x);
    assert forall|j: int| 0 <= j < i + 1 implies was(m0, ps1, #[trigger] ys[j], j) && !unset(ys[j]) by {
        if j < i {
            assert(was(m0, ps, xs[j], j));
        }
    }
}

/// It does not: this is the log.
proof fn lemma_scanned_last(m0: Media, xs: Image, ps: Seq<Seq<u8>>, ps1: Seq<Seq<u8>>, i: int, x: Seq<u8>, p: Seq<u8>)
    requires
        m0.wf(),
        scanned(m0, xs, ps, i),
        0 <= i < m0.cur.len(),
        grown(ps, ps1, i, p),
        block_image(m0.may[i], x),
        has_page(i, x, p),
        !set(x),
    ensures
        could(m0, ps1),
{
    lemma_cur_image(m0);
    let f = |j: int| if j < i { xs[j] } else { x };
    assert forall|j: int| 0 <= j < i + 1 implies block_image(m0.may[j], #[trigger] f(j)) by {
        if j < i {
            assert(was(m0, ps, xs[j], j));
        }
    }
    lemma_mixed(m0, m0, m0.cur, i + 1, f);
    let b = Seq::new(m0.cur.len(), |j: int| if j < i + 1 { f(j) } else { m0.cur[j] });
    assert forall|j: int| 0 <= j <= ps1.len() implies has_page(j, #[trigger] b[j], page_at(ps1, j)) by {
        if j < i {
            assert(was(m0, ps, xs[j], j));
        }
    }
    assert forall|j: int| 0 <= j < ps1.len() implies !unset(#[trigger] b[j]) by {
        assert(b[j] == xs[j]);
    }
    assert(holds(b, ps1));
}

/// Recovery's step at block `i`: reads it, decides its flag and writes it back whole. `x` is what it was.
fn visit<D: Disk>(
    part: Part,
    dev: &mut D,
    crc: &Crc,
    head: &Vec<u8>,
    i: u64,
    Ghost(m0): Ghost<Media>,
    Ghost(xs): Ghost<Image>,
    Ghost(ps): Ghost<Seq<Seq<u8>>>,
) -> (r: Result<(Vec<u8>, bool, Vec<u8>, Ghost<Seq<u8>>), LogError>)
    requires
        crc.inv(),
        head@ == magic(),
        part.ready(old(dev)@),
        i < part.n,
        part.n == m0.cur.len(),
        m0.wf(),
        ps.len() == (if i == 0 { 0 } else { i - 1 }),
        forall|j: int, y: Seq<u8>| i <= j < part.n && #[trigger] block_image(part.on(old(dev)@).may[j], y) ==> block_image(m0.may[j], y),
        sure(m0) ==> scanning(part.on(old(dev)@), m0, ps, i as int) && scanned(m0, xs, ps, i as int),
    ensures
        part.steps(old(dev)@, final(dev)@, any()),
        sure(m0) ==> part.steps(old(dev)@, final(dev)@, reopens(m0)),
        r matches Ok((p, next, d, x)) ==> {
            &&& p@.len() <= DATA
            &&& i == 0 ==> p@ == magic()
            &&& d@ == block_of(i as int, p@, next)
            &&& part.ready(final(dev)@)
            &&& final(dev)@.faulty == old(dev)@.faulty
            &&& part.on(final(dev)@) == part.on(old(dev)@).write(i as int, d@)
            &&& block_image(m0.may[i as int], x@)
            &&& sure(m0) || !old(dev)@.faulty ==> has_page(i as int, x@, p@) && (next ==> !unset(x@)) && (!next ==> !set(x@))
            &&& sure(m0) ==> scanning(part.on(final(dev)@), m0, with(ps, i as int, p@), i + 1)
        },
        r matches Err(LogError::Io) ==> old(dev)@.faulty,
        r matches Err(LogError::Corrupt) ==> old(dev)@.faulty || !sure(m0),
{
    let ghost d1 = dev@;
    let ghost q = reopens(m0);
    proof {
        part.lemma_wf(d1);
        part.lemma_steps_refl(d1, q);
        part.lemma_steps_refl(d1, any());
        if sure(m0) {
            lemma_goes_on(m0, xs, ps, i as int);
        }
    }
    let got = match part.read(dev, i) {
        Ok(g) => g,
        Err(_) => return Err(LogError::Io),
    };
    let ghost x = lemma_read(part.on(d1), i as int, d1.faulty, got@);
    let (p, next) = match parse(crc, i, got.as_slice(), Ghost(x)) {
        Some(v) => v,
        None => return Err(LogError::Corrupt),
    };
    if i == 0 && !same(p.as_slice(), head.as_slice()) {
        proof {
            if sure(m0) {
                lemma_body_inj(i as int, p@, magic());
            }
        }
        return Err(LogError::Corrupt);
    }
    let last = make_block(crc, i, p.as_slice(), 0, p.len(), next);
    assert(p@.subrange(0, p@.len() as int) =~= p@);
    let r = part.write(dev, i, last.as_slice());
    proof {
        let w = part.on(d1).write(i as int, last@);
        lemma_write_wf(part.on(d1), i as int, last@);
        part.lemma_steps_one(d1, dev@, any());
        if sure(m0) {
            let ps1 = with(ps, i as int, p@);
            lemma_scan_write(part.on(d1), m0, ps, ps1, i as int, x, p@, next);
            let ys = xs.push(x);
            assert forall|j: int| 0 <= j < i + 1 implies was(m0, ps1, #[trigger] ys[j], j) && (j < i ==> !unset(ys[j])) by {
                if j < i {
                    assert(was(m0, ps, xs[j], j));
                }
            }
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                assert(w.crash_image(img));
                lemma_scanning(w, m0, ys, ps1, i + 1, img);
            }
            part.lemma_steps_one(d1, dev@, q);
        }
    }
    if r.is_err() {
        return Err(LogError::Io);
    }
    Ok((p, next, last, Ghost(x)))
}

/// The pages with that of block `i`; block 0 holds none.
spec fn with(ps: Seq<Seq<u8>>, i: int, p: Seq<u8>) -> Seq<Seq<u8>> {
    if i == 0 {
        ps
    } else {
        ps.push(p)
    }
}

/// Before anything is looked at, only a flush was done.
proof fn lemma_only_flushed(m0: Media)
    requires
        m0.wf(),
    ensures
        forall|j: int, y: Seq<u8>| 0 <= j < m0.cur.len() && #[trigger] block_image(m0.flushed().may[j], y) ==> block_image(m0.may[j], y),
        scanning(m0.flushed(), m0, Seq::empty(), 0),
{
    let f = m0.flushed();
    lemma_flushed(m0);
    assert forall|j: int, y: Seq<u8>| 0 <= j < m0.cur.len() && #[trigger] block_image(f.may[j], y) implies block_image(m0.may[j], y) by {
        assert forall|k: int| 0 <= k < BLOCK implies (#[trigger] m0.may[j][k]).contains(y[k]) by {
            assert(f.may[j][k].contains(y[k]));
            assert(m0.may[j][k].contains(m0.cur[j][k]));
        }
    }
}

/// A crash when the last block of the log was written back.
proof fn lemma_end(m: Media, m0: Media, ys: Image, xs: Image, ps: Seq<Seq<u8>>, ps1: Seq<Seq<u8>>, i: int, p: Seq<u8>)
    requires
        scanning(m, m0, ps1, i + 1),
        sure(m0),
        i >= 0,
        scanned(m0, xs, ps, i),
        ys == xs.push(ys.last()),
        ys.len() == i + 1,
        grown(ps, ps1, i, p),
        block_image(m0.may[i], ys.last()),
        has_page(i, ys.last(), p),
    ensures
        forall|img: Image| #[trigger] m.crash_image(img) ==> reopens(m0)(img),
{
    assert forall|j: int| 0 <= j < i + 1 implies was(m0, ps1, #[trigger] ys[j], j) && (j < i ==> !unset(ys[j])) by {
        if j < i {
            assert(ys[j] == xs[j]);
            assert(was(m0, ps, xs[j], j));
        }
    }
    assert forall|img: Image| #[trigger] m.crash_image(img) implies reopens(m0)(img) by {
        lemma_scanning(m, m0, ys, ps1, i + 1, img);
    }
}

impl Log {
    /// The log is what `part` of a device in state `d` holds.
    pub closed spec fn inv(&self, d: DiskState) -> bool {
        &&& self.crc.inv()
        &&& self.n == self.pages@.len()
        &&& self.n < self.part.n
        &&& !d.dead ==> self.part.ready(d) && clean(self.part.on(d), self.pages@) && self.last@ == self.part.on(d).cur[self.n as int]
    }

    pub closed spec fn part(&self) -> Part {
        self.part
    }

    pub fn part_exec(&self) -> (r: Part)
        ensures
            r == self.part(),
    {
        self.part
    }

    /// The log's pages; after a failure, those before the operation that failed.
    pub closed spec fn view(&self) -> Seq<Seq<u8>> {
        self.pages@
    }

    /// Pages that still fit.
    pub open spec fn room(&self) -> int {
        self.part().n - 1 - self@.len()
    }

    /// What the log holds is in blocks it has.
    pub proof fn lemma_sizes(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
        ensures
            self.room() >= 0,
            forall|i: int| 0 <= i < self@.len() ==> (#[trigger] self@[i]).len() <= DATA,
    {
    }

    /// Between operations a crash changes nothing.
    pub proof fn lemma_quiet(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
        ensures
            self.part().ready(d),
            clean(self.part().on(d), self@),
            forall|img: Image| #[trigger] self.part().on(d).crash_image(img) ==> yields(img, self@, self@),
    {
        assert forall|img: Image| #[trigger] self.part().on(d).crash_image(img) implies yields(img, self@, self@) by {
            lemma_clean(self.part().on(d), self@, img);
        }
    }

    /// What is done elsewhere on the device does not touch the log.
    pub proof fn lemma_calm(&self, a: DiskState, b: DiskState)
        requires
            self.inv(a),
            !a.dead,
            b.dead || self.part().calm(a, b),
        ensures
            self.inv(b),
    {
        if !b.dead {
            self.part.lemma_calm(a, b);
        }
    }

    pub fn room_exec(&self) -> (r: u64)
        requires
            exists|d: DiskState| #[trigger] self.inv(d),
        ensures
            r == self.room(),
    {
        self.part.n - 1 - self.n
    }

    /// Makes the part an empty log. A crash before it returns can leave the old contents there, or no log at all.
    pub fn create<D: Disk>(part: Part, dev: &mut D) -> (r: Result<Log, IoError>)
        requires
            part.ready(old(dev)@),
            0 < part.n,
        ensures
            r matches Ok(l) ==> l.inv(final(dev)@) && l@.len() == 0 && l.part() == part,
            final(dev)@.dead == (r is Err),
            r is Err ==> old(dev)@.faulty,
            part.steps(old(dev)@, final(dev)@, any()),
    {
        let ghost d0 = dev@;
        let ghost q = any();
        let crc = Crc::new();
        let head = magic_exec();
        assert(head@.subrange(0, 8) =~= magic());
        let last = make_block(&crc, 0, head.as_slice(), 0, 8, false);
        proof {
            part.lemma_wf(d0);
            lemma_write_wf(part.on(d0), 0, last@);
            lemma_flushed(part.on(d0).write(0, last@));
        }
        let r = part.write(dev, 0, last.as_slice());
        proof {
            part.lemma_steps_one(d0, dev@, q);
        }
        if let Err(e) = r {
            return Err(e);
        }
        let ghost d1 = dev@;
        let r = part.flush(dev);
        proof {
            part.lemma_steps_one(d1, dev@, q);
            part.lemma_steps_trans(d0, d1, dev@, q);
        }
        if let Err(e) = r {
            return Err(e);
        }
        Ok(Log { part, crc, n: 0, last, pages: Ghost(Seq::empty()) })
    }

    /// Recovery. Returns the pages too, each in its own vector.
    pub fn open<D: Disk>(part: Part, dev: &mut D) -> (r: Result<(Log, Vec<Vec<u8>>), LogError>)
        requires
            part.ready(old(dev)@),
        ensures
            part.steps(old(dev)@, final(dev)@, any()),
            sure(part.on(old(dev)@)) ==> part.steps(old(dev)@, final(dev)@, reopens(part.on(old(dev)@))),
            r matches Ok((l, ps)) ==> {
                &&& l.inv(final(dev)@)
                &&& !final(dev)@.dead
                &&& l.part() == part
                &&& l@ == ps@.map_values(|v: Vec<u8>| v@)
                &&& final(dev)@.faulty == old(dev)@.faulty
                &&& sure(part.on(old(dev)@)) || !old(dev)@.faulty ==> could(part.on(old(dev)@), l@)
            },
            r matches Err(LogError::Io) ==> old(dev)@.faulty,
            r matches Err(LogError::Corrupt) ==> old(dev)@.faulty || !sure(part.on(old(dev)@)),
    {
        let ghost d0 = dev@;
        let ghost m0 = part.on(d0);
        let ghost q = reopens(m0);
        proof {
            part.lemma_wf(d0);
            if sure(m0) {
                assert forall|img: Image| #[trigger] m0.crash_image(img) implies q(img) by {}
            }
        }
        let r = part.flush(dev);
        proof {
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies m0.crash_image(img) by {
                if r is Ok {
                    lemma_flushed_image(m0, img);
                }
            }
            part.lemma_steps_one(d0, dev@, any());
            lemma_flushed(m0);
            if sure(m0) {
                part.lemma_steps_one(d0, dev@, q);
            }
            if r is Ok {
                lemma_only_flushed(m0);
            }
        }
        if r.is_err() {
            return Err(LogError::Io);
        }
        let crc = Crc::new();
        let head = magic_exec();
        let blocks = part.n;
        let mut out: Vec<Vec<u8>> = Vec::new();
        let mut i: u64 = 0;
        let ghost mut pages: Seq<Seq<u8>> = Seq::empty();
        let ghost mut xs: Image = Seq::empty();
        proof {
            lemma_rewritten_none(part.on(dev@), pages);
        }
        while i < blocks
            invariant
                crc.inv(),
                part.ready(dev@),
                part.n == blocks == m0.cur.len(),
                m0.wf(),
                dev@.faulty == d0.faulty,
                d0 == old(dev)@,
                m0 == part.on(d0),
                head@ == magic(),
                part.steps(d0, dev@, any()),
                sure(m0) ==> part.steps(d0, dev@, q),
                q == reopens(m0),
                sure(m0) ==> scanning(part.on(dev@), m0, pages, i as int),
                sure(m0) || !d0.faulty ==> scanned(m0, xs, pages, i as int),
                forall|j: int, y: Seq<u8>| i <= j < part.n && #[trigger] block_image(part.on(dev@).may[j], y) ==> block_image(m0.may[j], y),
                pages.len() == (if i == 0 { 0 } else { i - 1 }),
                pages == out@.map_values(|v: Vec<u8>| v@),
                i <= blocks,
                rewritten(part.on(dev@), pages, i as int),
            decreases blocks - i,
        {
            let ghost d1 = dev@;
            let ghost pages0 = pages;
            let (p, next, last, x) = match visit(part, dev, &crc, &head, i, Ghost(m0), Ghost(xs), Ghost(pages)) {
                Ok(v) => v,
                Err(e) => {
                    proof {
                        part.lemma_steps_trans(d0, d1, dev@, any());
                        if sure(m0) {
                            part.lemma_steps_trans(d0, d1, dev@, q);
                        }
                    }
                    return Err(e);
                },
            };
            let ghost pv = p@;
            if i > 0 {
                out.push(p);
                proof {
                    pages = pages.push(pv);
                    assert(pages =~= out@.map_values(|v: Vec<u8>| v@));
                }
            }
            proof {
                part.lemma_steps_trans(d0, d1, dev@, any());
                if sure(m0) {
                    part.lemma_steps_trans(d0, d1, dev@, q);
                }
                assert(page_at(pages, i as int) == pv);
                assert(pages == with(pages0, i as int, pv));
            }
            if !next {
                let ghost d2 = dev@;
                proof {
                    part.lemma_wf(d2);
                    if sure(m0) || !d0.faulty {
                        lemma_scanned_last(m0, xs, pages0, pages, i as int, x@, pv);
                    }
                    if sure(m0) {
                        lemma_end(part.on(d2), m0, xs.push(x@), xs, pages0, pages, i as int, pv);
                    }
                }
                let r = part.flush(dev);
                proof {
                    part.lemma_wf(d1);
                    lemma_rewritten_last(part.on(d1), pages0, pages, i as int, pv);
                    part.lemma_steps_one(d2, dev@, any());
                    part.lemma_steps_trans(d0, d2, dev@, any());
                    if sure(m0) {
                        assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                            if r is Ok {
                                lemma_flushed_image(part.on(d2), img);
                            }
                            assert(part.on(d2).crash_image(img));
                        }
                        part.lemma_steps_one(d2, dev@, q);
                        part.lemma_steps_trans(d0, d2, dev@, q);
                    }
                }
                if r.is_err() {
                    return Err(LogError::Io);
                }
                return Ok((Log { part, crc, n: i, last, pages: Ghost(pages) }, out));
            }
            proof {
                part.lemma_wf(d1);
                lemma_rewritten_next(part.on(d1), pages0, pages, i as int, pv);
                if sure(m0) || !d0.faulty {
                    lemma_scanned_next(m0, xs, pages0, pages, i as int, x@, pv);
                }
                xs = xs.push(x@);
                assert forall|j: int, y: Seq<u8>| i + 1 <= j < part.n && #[trigger] block_image(part.on(dev@).may[j], y) implies block_image(
                    m0.may[j],
                    y,
                ) by {
                    assert(block_image(part.on(d1).may[j], y));
                }
            }
            i += 1;
        }
        proof {
            if sure(m0) {
                lemma_goes_on(m0, xs, pages, i as int);
            }
        }
        Err(LogError::Corrupt)
    }

    /// Appends `data`, cut into pages, all of it or nothing, and makes it durable.
    pub fn append<D: Disk>(&mut self, dev: &mut D, data: &[u8]) -> (r: Result<(), IoError>)
        requires
            old(self).inv(old(dev)@),
            !old(dev)@.dead,
            chunks(data@).len() <= old(self).room(),
        ensures
            final(self).inv(final(dev)@),
            final(self).part() == old(self).part(),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) <= chunks(data@).len() + 3,
            r is Ok ==> final(self)@ == old(self)@ + chunks(data@),
            r is Err ==> old(dev)@.faulty,
            old(self).part().steps(old(dev)@, final(dev)@, |img: Image| yields(img, old(self)@, old(self)@ + chunks(data@))),
    {
        hide(body);
        hide(Media::some_image);
        let part = self.part;
        let ghost d0 = dev@;
        let ghost a = self.pages@;
        let ghost b = a + chunks(data@);
        let ghost q = |img: Image| yields(img, a, b);
        proof {
            part.lemma_wf(d0);
            part.lemma_steps_refl(d0, q);
        }
        let mut off: usize = 0;
        let mut at: u64 = self.n;
        let mut last: Vec<u8> = Vec::new();
        let ghost mut done: Seq<Seq<u8>> = Seq::empty();
        let mut more = true;
        assert(data@.skip(0) =~= data@);
        assert(done + chunks(data@) =~= chunks(data@));
        while more
            invariant
                d0 == old(dev)@,
                part == old(self).part(),
                part == self.part,
                a == old(self)@,
                self.crc.inv(),
                part.ready(dev@),
                self.n == a.len(),
                self.pages@ == a,
                self.last@ == part.on(d0).cur[a.len() as int],
                dev@.faulty == d0.faulty,
                b == a + chunks(data@),
                b.len() < part.n,
                q == (|img: Image| yields(img, a, b)),
                clean(part.on(dev@), a),
                part.on(dev@).cur[a.len() as int] == part.on(d0).cur[a.len() as int],
                part.steps(d0, dev@, q),
                calls(d0, dev@) == done.len(),
                done.len() <= chunks(data@).len(),
                off <= data@.len(),
                at == a.len() + done.len(),
                more ==> done + chunks(data@.skip(off as int)) == chunks(data@),
                !more ==> done == chunks(data@) && last@ == part.on(dev@).cur[at as int] && done.len() > 0,
                forall|j: int| 0 <= j < done.len() ==> (#[trigger] done[j]).len() <= DATA,
                forall|j: int| 0 <= j < done.len() ==> #[trigger] part.on(dev@).cur[a.len() + 1 + j] == block_of(
                    a.len() + 1 + j,
                    done[j],
                    more || j + 1 < done.len(),
                ) && !part.on(dev@).loose[a.len() + 1 + j],
            decreases data@.len() - off, (if more { 1int } else { 0 }),
        {
            let ghost d1 = dev@;
            let ghost done0 = done;
            let ghost rest = data@.skip(off as int);
            let next = data.len() - off > DATA;
            let to = if next { off + DATA } else { data.len() };
            let ghost p = data@.subrange(off as int, to as int);
            proof {
                if next {
                    assert(rest.take(DATA as int) =~= p);
                    assert(rest.skip(DATA as int) =~= data@.skip(to as int));
                    assert(done0 + chunks(rest) =~= done0.push(p) + chunks(data@.skip(to as int)));
                    lemma_chunks_len(data@.skip(to as int));
                } else {
                    assert(rest =~= p);
                    assert(done0 + chunks(rest) =~= done0.push(p));
                }
                assert(done0.push(p).len() <= chunks(data@).len());
            }
            let x = make_block(&self.crc, at + 1, data, off, to, next);
            proof {
                lemma_write_wf(part.on(d1), at + 1, x@);
            }
            let r = part.write(dev, at + 1, x.as_slice());
            proof {
                let w = part.on(d1).write(at + 1, x@);
                assert(clean(w, a)) by {
                    assert forall|i: int| 0 <= i <= a.len() implies #[trigger] w.cur[i] == block_of(i, page_at(a, i), i < a.len()) by {
                        assert(part.on(d1).cur[i] == block_of(i, page_at(a, i), i < a.len()));
                    }
                }
                assert forall|img: Image| #[trigger] self.part.on(dev@).crash_image(img) implies q(img) by {
                    assert(w.crash_image(img));
                    lemma_clean(w, a, img);
                }
                part.lemma_steps_one(d1, dev@, q);
                part.lemma_steps_trans(d0, d1, dev@, q);
            }
            if r.is_err() {
                    return Err(IoError);
            }
            proof {
                done = done.push(p);
                assert forall|j: int| 0 <= j < done.len() implies #[trigger] part.on(dev@).cur[a.len() + 1 + j] == block_of(
                    a.len() + 1 + j,
                    done[j],
                    next || j + 1 < done.len(),
                ) && !part.on(dev@).loose[a.len() + 1 + j] by {
                    if j < done0.len() {
                        assert(part.on(d1).cur[a.len() + 1 + j] == block_of(a.len() + 1 + j, done0[j], true));
                    }
                }
            }
            off = to;
            at += 1;
            more = next;
            last = x;
        }
        // the new blocks are out of the log's reach until they are durable
        let ghost d2 = dev@;
        let r = part.flush(dev);
        proof {
            lemma_flushed(part.on(d2));
            assert forall|img: Image| #[trigger] self.part.on(dev@).crash_image(img) implies q(img) by {
                if r is Ok {
                    lemma_flushed_image(part.on(d2), img);
                }
                assert(part.on(d2).crash_image(img));
                lemma_clean(part.on(d2), a, img);
            }
            part.lemma_steps_one(d2, dev@, q);
            part.lemma_steps_trans(d0, d2, dev@, q);
        }
        if r.is_err() {
            return Err(IoError);
        }
        // now the flag that lets them in
        let ghost d3 = dev@;
        let ghost old_last = self.last@;
        let n = self.n;
        set_flag(&mut self.last, BODY, true);
        proof {
            let pn = page_at(a, n as int);
            assert(part.on(d3).cur[n as int] == block_of(n as int, pn, false));
            lemma_block_of(n as int, pn, false);
            assert(self.last@ =~= block_of(n as int, pn, true));
            lemma_write_wf(part.on(d3), n as int, self.last@);
        }
        let ghost w = part.on(d3).write(n as int, self.last@);
        let r = part.write(dev, n, self.last.as_slice());
        proof {
            lemma_joined(part.on(d2), a, done, b);
            lemma_after_flip(part.on(d3), a, b, n as int, true);
            assert forall|img: Image| #[trigger] self.part.on(dev@).crash_image(img) implies q(img) by {
                assert(w.crash_image(img));
            }
            part.lemma_steps_one(d3, dev@, q);
            part.lemma_steps_trans(d0, d3, dev@, q);
        }
        if r.is_err() {
            return Err(IoError);
        }
        let ghost d4 = dev@;
        let r = part.flush(dev);
        proof {
            lemma_flushed(part.on(d4));
            assert forall|img: Image| #[trigger] self.part.on(dev@).crash_image(img) implies q(img) by {
                if r is Ok {
                    lemma_flushed_image(part.on(d4), img);
                }
                assert(w.crash_image(img));
            }
            part.lemma_steps_one(d4, dev@, q);
            part.lemma_steps_trans(d0, d4, dev@, q);
        }
        if r.is_err() {
            return Err(IoError);
        }
        self.n = at;
        self.last = last;
        self.pages = Ghost(b);
        Ok(())
    }

    /// Empties the log.
    pub fn reset<D: Disk>(&mut self, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            old(self).inv(old(dev)@),
            !old(dev)@.dead,
        ensures
            final(self).inv(final(dev)@),
            final(self).part() == old(self).part(),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) <= 2,
            r is Ok ==> final(self)@ == Seq::<Seq<u8>>::empty(),
            r is Err ==> old(dev)@.faulty,
            old(self).part().steps(old(dev)@, final(dev)@, |img: Image| yields(img, Seq::empty(), old(self)@)),
    {
        let part = self.part;
        let ghost d0 = dev@;
        let ghost a = Seq::<Seq<u8>>::empty();
        let ghost b = self.pages@;
        let ghost q = |img: Image| yields(img, Seq::empty(), b);
        proof {
            part.lemma_wf(d0);
            part.lemma_steps_refl(d0, q);
        }
        if self.n == 0 {
            assert(b =~= a);
            return Ok(());
        }
        let head = magic_exec();
        assert(head@.subrange(0, 8) =~= magic());
        let x = make_block(&self.crc, 0, head.as_slice(), 0, 8, false);
        let ghost w = part.on(d0).write(0, x@);
        let r = part.write(dev, 0, x.as_slice());
        proof {
            lemma_write_wf(part.on(d0), 0, x@);
            assert(b.take(0) =~= a);
            assert(part.on(d0).solid(0));
            assert forall|i: int| 0 <= i <= b.len() implies part.on(d0).solid(i) && (i != 0 ==> #[trigger] part.on(d0).cur[i]
                == block_of(i, page_at(b, i), i < b.len())) by {}
            assert(part.on(d0).cur[0] == block_of(0, magic(), 0 < b.len()));
            lemma_after_flip(part.on(d0), a, b, 0, false);
            assert forall|img: Image| #[trigger] self.part.on(dev@).crash_image(img) implies q(img) by {
                assert(w.crash_image(img));
            }
            part.lemma_steps_one(d0, dev@, q);
        }
        if r.is_err() {
            return Err(IoError);
        }
        let ghost d1 = dev@;
        let r = part.flush(dev);
        proof {
            lemma_flushed(part.on(d1));
            assert forall|img: Image| #[trigger] self.part.on(dev@).crash_image(img) implies q(img) by {
                if r is Ok {
                    lemma_flushed_image(part.on(d1), img);
                }
                assert(w.crash_image(img));
            }
            part.lemma_steps_one(d1, dev@, q);
            part.lemma_steps_trans(d0, d1, dev@, q);
        }
        if r.is_err() {
            return Err(IoError);
        }
        self.n = 0;
        self.last = x;
        self.pages = Ghost(a);
        Ok(())
    }
}

/// The new blocks `done` written after a clean log `a` make, with the flag of its last block, the clean log `b`.
proof fn lemma_joined(m: Media, a: Seq<Seq<u8>>, done: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    requires
        clean(m, a),
        done.len() > 0,
        b == a + done,
        b.len() < m.cur.len(),
        forall|j: int| 0 <= j < done.len() ==> (#[trigger] done[j]).len() <= DATA,
        forall|j: int| 0 <= j < done.len() ==> #[trigger] m.cur[a.len() + 1 + j] == block_of(a.len() + 1 + j, done[j], j + 1 < done.len())
            && !m.loose[a.len() + 1 + j],
    ensures
        forall|i: int| 0 <= i <= b.len() ==> #[trigger] m.flushed().solid(i),
        a == b.take(a.len() as int),
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).len() <= DATA,
        forall|i: int| 0 <= i <= b.len() && i != a.len() ==> #[trigger] m.cur[i] == block_of(i, page_at(b, i), i < b.len()),
        page_at(b, a.len() as int) == page_at(a, a.len() as int),
        clean(m.flushed().write(a.len() as int, block_of(a.len() as int, page_at(b, a.len() as int), true)).flushed(), b),
{
    hide(body);
    let n = a.len() as int;
    assert(b.take(n) =~= a);
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]).len() <= DATA by {
        if i < n {
            assert(b[i] == a[i]);
        } else {
            assert(b[i] == done[i - n]);
        }
    }
    assert forall|i: int| 0 <= i <= b.len() && i != n implies #[trigger] m.cur[i] == block_of(i, page_at(b, i), i < b.len()) by {
        if i < n {
            assert(m.cur[i] == block_of(i, page_at(a, i), i < a.len()));
        } else {
            assert(m.cur[a.len() + 1 + (i - n - 1)] == block_of(a.len() + 1 + (i - n - 1), done[i - n - 1], i - n < done.len()));
        }
    }
    let d = block_of(n, page_at(b, n), true);
    lemma_block_of(n, page_at(a, n), true);
    lemma_flushed(m);
    assert forall|i: int| 0 <= i <= b.len() implies #[trigger] m.flushed().solid(i) by {
        if i <= n {
            assert(m.solid(i));
        } else {
            assert(m.cur[a.len() + 1 + (i - n - 1)] == block_of(a.len() + 1 + (i - n - 1), done[i - n - 1], i - n < done.len()));
        }
        assert(m.firm(i));
    }
    lemma_write_wf(m.flushed(), n, d);
    lemma_flushed(m.flushed().write(n, d));
}

/// The deciding write, `lemma_flip` on a device: all blocks of `b` durable, block `n` solid with either flag and now
/// written with flag `to`.
proof fn lemma_after_flip(m: Media, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, n: int, to: bool)
    requires
        m.wf(),
        n == a.len(),
        n < b.len() < m.cur.len(),
        a == b.take(n),
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).len() <= DATA,
        forall|i: int| 0 <= i <= b.len() ==> m.solid(i),
        forall|i: int| 0 <= i <= b.len() && i != n ==> #[trigger] m.cur[i] == block_of(i, page_at(b, i), i < b.len()),
        m.cur[n] == block_of(n, page_at(b, n), !to),
    ensures
        forall|img: Image| #[trigger] m.write(n, block_of(n, page_at(b, n), to)).crash_image(img) ==> yields(img, a, b),
{
    let pn = page_at(b, n);
    let d = block_of(n, pn, to);
    let w = m.write(n, d);
    lemma_block_of(n, pn, to);
    lemma_block_of(n, pn, !to);
    lemma_write_wf(m, n, d);
    assert forall|img: Image| #[trigger] w.crash_image(img) implies yields(img, a, b) by {
        assert forall|i: int| 0 <= i <= b.len() && i != n implies #[trigger] img[i] == block_of(i, page_at(b, i), i < b.len()) by {
            assert(m.solid(i));
            assert(w.solid(i));
            lemma_solid(w, i, img);
            assert(m.cur[i] == block_of(i, page_at(b, i), i < b.len()));
        }
        assert(block_image(w.may[n], img[n]));
        assert(m.solid(n));
        assert forall|k: int| 0 <= k < BLOCK implies #[trigger] img[n][k] == m.cur[n][k] || img[n][k] == d[k] by {
            assert(w.may[n][k].contains(img[n][k]));
            assert(m.may[n][k] == set![m.cur[n][k]]);
        }
        lemma_mix(n, m.cur[n], d, img[n], pn);
        lemma_flip(img, a, b);
    }
}

fn same(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

} // verus!
