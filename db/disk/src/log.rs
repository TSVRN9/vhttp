//! A log of blocks that grows by any number of blocks at once, atomically, with no assumption that a block is written atomically.
//!
//! Block 0 is a head with a fixed payload; blocks `1 ..= n` hold the pages. Each block says in its last 12 bytes, the
//! flag, whether the next one belongs to the log. To append, the new blocks are written after the last and flushed; only
//! then is the last block's flag set, and flushed. A crash tears the flag at worst, and both readings of a torn flag
//! are right: the log before the append or after it. The flag is kept in three copies at least 4 bytes apart, so one
//! damaged read cannot turn a whole flag around.
//!
//! Every flag has a mirror in a few blocks at the end of the part, written with the flag before the same flush, and the log goes on
//! where either says so. So a device that loses the write of the flag does not make the log end early (`Log::lemma_lost`).
//!
//! From the second page on a block has the log's generation under its checksum, which the first page names. So what an earlier use of
//! the log left there is refused (`lemma_aged`).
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
    seq![0x76, 0x64, 0x62, 0x6c, 0x6f, 0x67, 0x30, 0x34]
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

/// Flags one block of mirrors holds, each three times.
pub const FLAGS: usize = 1360;

/// Of the `n` blocks of a part, those before the mirrors.
pub open spec fn blocks_of(n: int) -> int {
    n - n / 1361 - 2
}

/// The block with the mirror of block `i`'s flag. That of block 0 has one to itself: to empty the log only that one is written, and
/// block 0.
pub open spec fn mirror_at(n: int, i: int) -> int {
    if i == 0 {
        blocks_of(n)
    } else {
        blocks_of(n) + 1 + i / 1360
    }
}

fn mirror_exec(n: u64, i: u64) -> (r: u64)
    requires
        3 <= n,
        i < blocks_of(n as int),
    ensures
        r == mirror_at(n as int, i as int),
{
    let lo = n - n / 1361 - 2;
    if i == 0 {
        lo
    } else {
        lo + 1 + i / 1360
    }
}

proof fn lemma_layout(n: int)
    requires
        n >= 3,
    ensures
        1 <= blocks_of(n) < n,
        forall|i: int| 0 <= i < blocks_of(n) ==> blocks_of(n) <= #[trigger] mirror_at(n, i) < n,
        forall|i: int| 0 < i < blocks_of(n) ==> blocks_of(n) < #[trigger] mirror_at(n, i),
{
}

/// Every copy of the mirror says the log goes on after block `i`.
pub open spec fn mset(img: Image, i: int) -> bool {
    let x = img[mirror_at(img.len() as int, i)];
    x[i % 1360] == 1 && x[1360 + i % 1360] == 1 && x[2720 + i % 1360] == 1
}

/// No copy does.
pub open spec fn munset(img: Image, i: int) -> bool {
    let x = img[mirror_at(img.len() as int, i)];
    x[i % 1360] != 1 && x[1360 + i % 1360] != 1 && x[2720 + i % 1360] != 1
}

/// However it is read, the log goes on after block `i`.
pub open spec fn on_at(img: Image, i: int) -> bool {
    set(img[i]) || mset(img, i)
}

/// However it is read, it does not.
pub open spec fn off_at(img: Image, i: int) -> bool {
    unset(img[i]) && munset(img, i)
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

/// The generation of a log: the second number in its first page. Whoever fills a log again takes another.
pub open spec fn gen_of(p: Seq<u8>) -> u32 {
    if p.len() >= 8 {
        num4(p.subrange(4, 8))
    } else {
        0
    }
}

/// What is under the checksum of block `i` of a log holding `pages`: its number, and from block 2 on the generation. So a block left
/// from another generation is refused (`lemma_other_gen`).
pub open spec fn place(pages: Seq<Seq<u8>>, i: int) -> int {
    if i <= 1 || pages.len() == 0 {
        i
    } else {
        tag(gen_of(pages[0]) as int, i)
    }
}

/// The payload of block 1.
pub open spec fn first(x: Seq<u8>) -> Seq<u8> {
    choose|p: Seq<u8>| has_page(1, x, p)
}

/// `place` as far as an image tells it.
pub open spec fn place_in(img: Image, i: int) -> int {
    if i <= 1 {
        i
    } else {
        tag(gen_of(first(img[1])) as int, i)
    }
}

proof fn lemma_first(x: Seq<u8>, p: Seq<u8>)
    requires
        has_page(1, x, p),
    ensures
        first(x) == p,
{
    lemma_body_inj(1, p, first(x));
}

/// Recovery of `img` may yield `pages`. Only a torn flag leaves it a choice.
pub open spec fn holds(img: Image, pages: Seq<Seq<u8>>) -> bool {
    &&& pages.len() < blocks_of(img.len() as int)
    &&& forall|i: int| 0 <= i <= pages.len() ==> has_page(place(pages, i), #[trigger] img[i], page_at(pages, i))
    &&& forall|i: int| 0 <= i < pages.len() ==> !#[trigger] off_at(img, i)
    &&& !on_at(img, pages.len() as int)
}

/// Block `i` of a log holds a block that was written for the same place in another generation `v`. The old one is never read as part of the log: what
/// can still be found ends before it, at a flag that was torn already, and was there to be found with the right block too. If every flag before it is
/// whole, nothing is found and the log is refused.
///
/// This is as far as it goes. A block that is of another generation *and* from another place differs in up to 8 bytes side by side of what is under
/// the checksum, and 32 bits of CRC are certain for 4: for any two places there is one difference of generations that passes.
pub proof fn lemma_other_gen(img: Image, pages: Seq<Seq<u8>>, i: int, v: u32, x: Seq<u8>)
    requires
        holds(img, pages),
        2 <= i <= pages.len(),
        i <= u32::MAX,
        valid(tag(v as int, i), x),
        v != gen_of(pages[0]),
    ensures
        forall|q: Seq<Seq<u8>>| #[trigger] holds(img.update(i, x), q) ==> q.len() < i && holds(img, q),
        (forall|k: int| 0 <= k < i ==> #[trigger] on_at(img, k)) ==> forall|q: Seq<Seq<u8>>| !#[trigger] holds(img.update(i, x), q),
{
    let j = img.update(i, x);
    let n = img.len() as int;
    assert(blocks_of(n) <= n - 2);
    assert(has_page(place(pages, 1), img[1], page_at(pages, 1)));
    assert forall|k: int| 0 <= k < i implies j[k] == img[k] && on_at(j, k) == on_at(img, k) && off_at(j, k) == off_at(img, k) by {
        assert(mirror_at(n, k) >= blocks_of(n));
    }
    assert forall|q: Seq<Seq<u8>>| #[trigger] holds(j, q) implies q.len() < i && holds(img, q) by {
        if q.len() >= i {
            assert(has_page(place(q, 1), j[1], page_at(q, 1)));
            lemma_body_inj(1, pages[0], q[0]);
            assert(has_page(place(q, i), j[i], page_at(q, i)));
            let p = choose|p: Seq<u8>| has_page(tag(v as int, i), x, p);
            lemma_body(tag(v as int, i), p);
            lemma_body(tag(gen_of(pages[0]) as int, i), page_at(q, i));
            lemma_aged(i, v as int, gen_of(pages[0]) as int, x.take(BODY as int));
        }
        assert forall|k: int| 0 <= k <= q.len() implies has_page(place(q, k), #[trigger] img[k], page_at(q, k)) by {
            assert(has_page(place(q, k), j[k], page_at(q, k)));
        }
        assert forall|k: int| 0 <= k < q.len() implies !#[trigger] off_at(img, k) by {
            assert(!off_at(j, k));
        }
    }
    if forall|k: int| 0 <= k < i ==> #[trigger] on_at(img, k) {
        assert forall|q: Seq<Seq<u8>>| !#[trigger] holds(j, q) by {
            if holds(j, q) {
                assert(on_at(img, q.len() as int));
            }
        }
    }
}

/// Recovery succeeds whichever way it reads torn flags: block `t` ends the log for sure and every block up to it is valid.
pub open spec fn good_to(img: Image, t: int) -> bool {
    &&& 0 <= t < blocks_of(img.len() as int)
    &&& off_at(img, t)
    &&& has_page(0, img[0], magic())
    &&& forall|i: int| 0 <= i <= t ==> valid(place_in(img, i), #[trigger] img[i])
}

pub open spec fn good(img: Image) -> bool {
    exists|t: int| good_to(img, t)
}

/// The log can be read as empty.
pub open spec fn empties(img: Image) -> bool {
    !on_at(img, 0)
}

/// The log can be read as not empty.
pub open spec fn starts(img: Image) -> bool {
    !off_at(img, 0)
}

/// The generation of the log, if it is not empty.
pub open spec fn gen_in(img: Image) -> u32 {
    gen_of(first(img[1]))
}

/// What a crash while the log is made empty leaves, where one before could have left `was`: a log is as it was, but there may be none.
pub open spec fn fades(was: Image, img: Image) -> bool {
    &&& good(img)
    &&& starts(img) ==> {
        &&& starts(was)
        &&& gen_in(img) == gen_in(was)
        &&& forall|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && ps.len() > 0 ==> holds(was, ps)
    }
}

/// Recovery that succeeds yields something; if the log starts, it can be something not empty, if it need not, nothing.
pub proof fn lemma_good_holds(img: Image) -> (pages: Seq<Seq<u8>>)
    requires
        good(img),
    ensures
        holds(img, pages),
        starts(img) ==> pages.len() > 0,
{
    hide(body);
    let t = choose|t: int| good_to(img, t);
    let n = lemma_first_off(img, t);
    let pages = Seq::new(n as nat, |i: int| choose|p: Seq<u8>| #[trigger] has_page(place_in(img, i + 1), img[i + 1], p));
    if n > 0 {
        assert(valid(place_in(img, 1), img[1]));
        lemma_first(img[1], pages[0]);
    }
    assert forall|i: int| 0 <= i <= pages.len() implies has_page(place(pages, i), #[trigger] img[i], page_at(pages, i)) by {
        assert(valid(place_in(img, i), img[i]));
    }
    pages
}

/// Which readings of the first flag give what.
pub proof fn lemma_begins(img: Image, pages: Seq<Seq<u8>>)
    requires
        holds(img, pages),
    ensures
        pages.len() == 0 ==> empties(img),
        pages.len() > 0 ==> starts(img) && gen_in(img) == gen_of(pages[0]),
{
    if pages.len() > 0 {
        assert(!off_at(img, 0));
        assert(has_page(place(pages, 1), img[1], page_at(pages, 1)));
        lemma_first(img[1], pages[0]);
    }
}

pub proof fn lemma_empties(img: Image)
    requires
        good(img),
        empties(img),
    ensures
        holds(img, Seq::empty()),
{
}

proof fn lemma_first_off(img: Image, t: int) -> (n: int)
    requires
        0 <= t,
        off_at(img, t),
    ensures
        0 <= n <= t,
        off_at(img, n),
        forall|i: int| 0 <= i < n ==> !#[trigger] off_at(img, i),
    decreases t,
{
    if exists|i: int| 0 <= i < t && #[trigger] off_at(img, i) {
        let i = choose|i: int| 0 <= i < t && #[trigger] off_at(img, i);
        lemma_first_off(img, i)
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
    hide(body);
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(has_page(place(a, 1), img[1], page_at(a, 1)));
        assert(has_page(place(b, 1), img[1], page_at(b, 1)));
        lemma_body_inj(1, a[0], b[0]);
        let x = img[i + 1];
        assert(has_page(place(a, i + 1), x, page_at(a, i + 1)));
        assert(has_page(place(b, i + 1), x, page_at(b, i + 1)));
        lemma_body_inj(place(a, i + 1), a[i], b[i]);
    }
    assert(a =~= b);
}

/// A log is the only one of its image that is as long as the first `from` blocks are flagged for sure.
proof fn lemma_unique(img: Image, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, from: int)
    requires
        holds(img, a),
        holds(img, b),
        0 <= from <= b.len(),
        forall|i: int| from <= i < a.len() ==> #[trigger] on_at(img, i),
        off_at(img, a.len() as int),
    ensures
        a == b,
{
    if b.len() < a.len() {
        assert(on_at(img, b.len() as int));
    } else if b.len() > a.len() {
        assert(!off_at(img, a.len() as int));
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

/// The log holds `pages`, all of it durable; blocks after it can be anything, but no mirror says the log goes on there.
pub closed spec fn clean(m: Media, pages: Seq<Seq<u8>>) -> bool {
    &&& m.wf()
    &&& 3 <= m.cur.len()
    &&& pages.len() < blocks_of(m.cur.len() as int)
    &&& forall|i: int| 0 <= i < pages.len() ==> (#[trigger] pages[i]).len() <= DATA
    &&& forall|i: int| 0 <= i <= pages.len() ==> m.solid(i)
    &&& forall|i: int| 0 <= i <= pages.len() ==> #[trigger] m.cur[i] == block_of(place(pages, i), page_at(pages, i), i < pages.len())
    &&& m.solid(blocks_of(m.cur.len() as int))
    &&& pages.len() == 0 ==> munset(m.cur, 0)
    &&& pages.len() > 0 ==> cleared(m, pages.len() as int)
}

/// No mirror says the log goes on after block `n` or a later one, for sure.
spec fn cleared(m: Media, n: int) -> bool {
    &&& forall|j: int| blocks_of(m.cur.len() as int) < j < m.cur.len() ==> m.solid(j)
    &&& forall|i: int| n <= i < blocks_of(m.cur.len() as int) ==> #[trigger] munset(m.cur, i)
}

/// `img` holds the blocks of `b`, but only the payload of block `n`; and no mirror says the log goes on after them.
spec fn nearly(img: Image, b: Seq<Seq<u8>>, n: int) -> bool {
    &&& b.len() < blocks_of(img.len() as int)
    &&& forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).len() <= DATA
    &&& forall|i: int| 0 <= i <= b.len() && i != n ==> #[trigger] img[i] == block_of(place(b, i), page_at(b, i), i < b.len())
    &&& 0 <= n <= b.len() ==> has_page(place(b, n), img[n], page_at(b, n))
    &&& n == b.len() ==> unset(img[n])
    &&& munset(img, b.len() as int)
}

/// What `nearly` tells of each block.
proof fn lemma_nearly(img: Image, b: Seq<Seq<u8>>, n: int)
    requires
        nearly(img, b, n),
    ensures
        forall|i: int| 0 <= i <= b.len() ==> has_page(place(b, i), #[trigger] img[i], page_at(b, i)),
        forall|i: int| 0 <= i < b.len() && i != n ==> #[trigger] on_at(img, i),
        good_to(img, b.len() as int),
        b.len() > 0 ==> gen_in(img) == gen_of(b[0]),
{
    hide(body);
    assert forall|i: int| 0 <= i <= b.len() implies has_page(place(b, i), #[trigger] img[i], page_at(b, i)) && (i < b.len() && i != n
        ==> set(img[i])) && (i == b.len() ==> unset(img[i])) by {
        if i != n {
            lemma_block_of(place(b, i), page_at(b, i), i < b.len());
        }
    }
    assert(has_page(place(b, 0), img[0], page_at(b, 0)));
    if b.len() > 0 {
        assert(has_page(place(b, 1), img[1], page_at(b, 1)));
        lemma_first(img[1], b[0]);
    }
    assert forall|i: int| 0 <= i <= b.len() implies valid(place_in(img, i), #[trigger] img[i]) by {
        assert(has_page(place(b, i), img[i], page_at(b, i)));
    }
}

/// The image has exactly this log, even if the flag of block `n` is not as it should be, if its mirror is.
proof fn lemma_exact(img: Image, b: Seq<Seq<u8>>, n: int)
    requires
        nearly(img, b, n),
        0 <= n < b.len() ==> on_at(img, n),
    ensures
        holds(img, b),
        yields(img, b, b),
{
    hide(body);
    hide(block_of);
    lemma_nearly(img, b, n);
    assert forall|i: int| 0 <= i < b.len() implies !#[trigger] off_at(img, i) by {
        assert(on_at(img, i));
    }
    assert forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) implies q == b by {
        lemma_unique(img, b, q, 0);
    }
}

/// The image of a clean log is that of the log.
proof fn lemma_clean_nearly(m: Media, pages: Seq<Seq<u8>>, img: Image)
    requires
        clean(m, pages),
        m.crash_image(img),
    ensures
        nearly(img, pages, -1),
        img[blocks_of(m.cur.len() as int)] == m.cur[blocks_of(m.cur.len() as int)],
        pages.len() > 0 ==> forall|j: int| blocks_of(m.cur.len() as int) <= j < m.cur.len() ==> #[trigger] img[j] == m.cur[j],
{
    lemma_layout(m.cur.len() as int);
    assert forall|i: int| 0 <= i <= pages.len() implies #[trigger] img[i] == block_of(place(pages, i), page_at(pages, i), i < pages.len()) by {
        assert(m.solid(i));
        lemma_solid(m, i, img);
        assert(m.cur[i] == block_of(place(pages, i), page_at(pages, i), i < pages.len()));
    }
    lemma_solid(m, blocks_of(m.cur.len() as int), img);
    if pages.len() > 0 {
        assert forall|j: int| blocks_of(m.cur.len() as int) <= j < m.cur.len() implies #[trigger] img[j] == m.cur[j] by {
            assert(m.solid(j));
            lemma_solid(m, j, img);
        }
        assert(munset(m.cur, pages.len() as int));
    }
}

pub proof fn lemma_clean(m: Media, pages: Seq<Seq<u8>>, img: Image)
    requires
        clean(m, pages),
        m.crash_image(img),
    ensures
        yields(img, pages, pages),
        holds(img, pages),
        pages.len() == 0 ==> off_at(img, 0),
        pages.len() > 0 ==> on_at(img, 0) && gen_in(img) == gen_of(pages[0]),
{
    lemma_clean_nearly(m, pages, img);
    lemma_exact(img, pages, -1);
    lemma_nearly(img, pages, -1);
}

/// The two writes that decide: block `n` of a log of `b` gets its flag, and the flag its mirror. The log was `a`, which ends there.
/// Whichever way the writes are torn, recovery yields one of the two.
proof fn lemma_flip(img: Image, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    requires
        a.len() < b.len(),
        a == b.take(a.len() as int),
        nearly(img, b, a.len() as int),
    ensures
        yields(img, a, b),
{
    hide(body);
    let n = a.len() as int;
    lemma_nearly(img, b, n);
    assert forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) implies q == a || q == b by {
        if q.len() < n {
            assert(on_at(img, q.len() as int));
        } else if q.len() == n {
            assert forall|i: int| 0 <= i <= n implies has_page(place(a, i), #[trigger] img[i], page_at(a, i)) by {
                assert(has_page(place(b, i), img[i], page_at(b, i)));
                assert(page_at(a, i) == page_at(b, i));
                assert(place(a, i) == place(b, i));
            }
            assert forall|i: int| 0 <= i < n implies !#[trigger] off_at(img, i) by {
                assert(on_at(img, i));
            }
            assert(holds(img, a));
            lemma_same(img, a, q);
        } else {
            assert(!off_at(img, n));
            assert forall|i: int| 0 <= i < b.len() implies !#[trigger] off_at(img, i) by {
                assert(i != n ==> on_at(img, i));
            }
            assert(holds(img, b));
            lemma_unique(img, b, q, n + 1);
        }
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
    /// The generation, if the log is not empty.
    gen: u32,
    pages: Ghost<Seq<Seq<u8>>>,
    /// The block whose flag was set last.
    flip: Ghost<int>,
}

fn magic_exec() -> (r: Vec<u8>)
    ensures
        r@ == magic(),
{
    let r = vec![0x76, 0x64, 0x62, 0x6c, 0x6f, 0x67, 0x30, 0x34];
    assert(r@ =~= magic());
    r
}

/// Bytes `b` at the end, up to `n` bytes in all.
fn grow(x: &mut Vec<u8>, n: usize, b: u8)
    requires
        old(x)@.len() <= n,
    ensures
        final(x)@ == old(x)@ + Seq::new((n - old(x)@.len()) as nat, |i: int| b),
{
    let ghost h = x@;
    x.resize(n, b);
    proof {
        let z = h + Seq::new((n - h.len()) as nat, |i: int| b);
        assert(x@.len() == n);
        assert forall|i: int| 0 <= i < n implies x@[i] == z[i] by {
            if i < h.len() {
                assert(x@.take(h.len() as int)[i] == h[i]);
            } else {
                assert(cloned::<u8>(b, x@[i]));
            }
        }
        assert(x@ =~= z);
    }
}

/// Zeros at the end, up to `n` bytes in all.
fn pad(x: &mut Vec<u8>, n: usize)
    requires
        old(x)@.len() <= n,
    ensures
        final(x)@ == old(x)@ + Seq::new((n - old(x)@.len()) as nat, |i: int| 0u8),
{
    grow(x, n, 0);
    assert(x@ =~= old(x)@ + Seq::new((n - old(x)@.len()) as nat, |i: int| 0u8));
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
    crate::wal::push_range(&mut x, d, from, to);
    assert(x@ =~= le32(p.len() as u32) + p);
    pad(&mut x, BODY - 4);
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

/// The flag at byte `c` of `x`, as most of its three copies in what was read, `gap` bytes apart, say.
fn vote(got: &[u8], c: usize, gap: usize, Ghost(x): Ghost<Seq<u8>>) -> (next: bool)
    requires
        x.len() == BLOCK,
        near(x, got@),
        gap >= 4,
        c + 2 * gap < BLOCK,
    ensures
        next ==> x[c as int] == 1 || x[c + gap] == 1 || x[c + 2 * gap] == 1,
        !next ==> x[c as int] != 1 || x[c + gap] != 1 || x[c + 2 * gap] != 1,
{
    let ghost k = choose|k: int| #[trigger] near_at(x, got@, k);
    let (d, e) = (c + gap, c + 2 * gap);
    let (p, q, r) = (got[c] == 1, got[d] == 1, got[e] == 1);
    proof {
        assert(!(k <= c < k + 4) ==> got@[c as int] == x[c as int]);
        assert(!(k <= d < k + 4) ==> got@[d as int] == x[d as int]);
        assert(!(k <= e < k + 4) ==> got@[e as int] == x[e as int]);
    }
    (p && q) || (p && r) || (q && r)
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
    Some((payload(got, n), vote(got, BODY, 4, Ghost(x))))
}

pub fn gen_exec(p: &[u8]) -> (g: u32)
    ensures
        g == gen_of(p@),
{
    if p.len() >= 8 {
        let w = read_le32(p, 4);
        proof {
            lemma_num4(w);
        }
        w
    } else {
        0
    }
}

/// What is under the checksum of block `i`.
fn place_exec(gen: u32, i: u64, Ghost(ps): Ghost<Seq<Seq<u8>>>) -> (at: u64)
    requires
        i <= u32::MAX,
        i > 1 ==> ps.len() > 0 && gen == gen_of(ps[0]),
    ensures
        at == place(ps, i as int),
{
    if i <= 1 {
        i
    } else {
        tag_of(gen, i)
    }
}

// --- recovery ---

/// The first `i` blocks of `base`, which a crash at `m` leaves, hold the pages `ps` and go on.
spec fn scanned(m: Media, base: Image, ps: Seq<Seq<u8>>, i: int) -> bool {
    &&& m.wf()
    &&& m.crash_image(base)
    &&& 0 <= i <= blocks_of(base.len() as int)
    &&& ps.len() == (if i == 0 { 0 } else { i - 1 })
    &&& forall|j: int| 0 <= j < i ==> has_page(place(ps, j), #[trigger] base[j], page_at(ps, j)) && !off_at(base, j)
}

/// When recovery is sure to succeed, the block after those that go on is valid.
proof fn lemma_goes_on(m: Media, base: Image, ps: Seq<Seq<u8>>, i: int)
    requires
        sure(m),
        scanned(m, base, ps, i),
        m.cur.len() >= 3,
    ensures
        i < blocks_of(m.cur.len() as int),
        forall|y: Seq<u8>| #[trigger] block_image(m.may[i], y) ==> valid(place(ps, i), y) && (i == 0 ==> has_page(0, y, magic())),
{
    hide(body);
    lemma_layout(m.cur.len() as int);
    assert(good(base));
    let t = choose|t: int| good_to(base, t);
    if t < i {
        assert(!off_at(base, t));
    }
    assert forall|y: Seq<u8>| #[trigger] block_image(m.may[i], y) implies valid(place(ps, i), y) && (i == 0 ==> has_page(0, y, magic())) by {
        let c = base.update(i, y);
        assert(m.crash_image(c)) by {
            assert forall|j: int| 0 <= j < c.len() implies block_image(m.may[j], #[trigger] c[j]) by {
                assert(block_image(m.may[j], base[j]));
            }
        }
        assert(good(c));
        let t = choose|t: int| good_to(c, t);
        if t < i {
            assert(!off_at(base, t));
            assert(c[t] == base[t]);
            assert(off_at(base, t));
        }
        assert(valid(place_in(c, i), c[i]));
        if i >= 2 {
            assert(has_page(place(ps, 1), base[1], page_at(ps, 1)));
            lemma_first(c[1], ps[0]);
        }
    }
}

/// `base` with block `i` as it was read, `x`, and its mirror as it was read in `y`.
spec fn seen(base: Image, i: int, x: Seq<u8>, y: Seq<u8>) -> Image {
    let k = mirror_at(base.len() as int, i);
    base.update(i, x).update(
        k,
        Seq::new(
            BLOCK as nat,
            |c: int|
                if c < 4080 && c % 1360 == i % 1360 {
                    y[c]
                } else {
                    base[k][c]
                },
        ),
    )
}

/// The pages with that of block `i`; block 0 holds none.
spec fn with(ps: Seq<Seq<u8>>, i: int, p: Seq<u8>) -> Seq<Seq<u8>> {
    if i == 0 {
        ps
    } else {
        ps.push(p)
    }
}

/// One more block was read.
proof fn lemma_seen(m: Media, base: Image, ps: Seq<Seq<u8>>, i: int, x: Seq<u8>, y: Seq<u8>, p: Seq<u8>)
    requires
        scanned(m, base, ps, i),
        m.cur.len() >= 3,
        i < blocks_of(m.cur.len() as int),
        block_image(m.may[i], x),
        block_image(m.may[mirror_at(m.cur.len() as int, i)], y),
        has_page(place(ps, i), x, p),
        i == 0 ==> p == magic(),
    ensures
        !off_at(seen(base, i, x, y), i) ==> scanned(m, seen(base, i, x, y), with(ps, i, p), i + 1),
        !on_at(seen(base, i, x, y), i) ==> could(m, with(ps, i, p)),
{
    hide(body);
    let n = m.cur.len() as int;
    let k = mirror_at(n, i);
    lemma_layout(n);
    let c = seen(base, i, x, y);
    let ps1 = with(ps, i, p);
    assert(m.crash_image(c)) by {
        assert forall|j: int| 0 <= j < c.len() implies block_image(m.may[j], #[trigger] c[j]) by {
            assert(block_image(m.may[j], base[j]));
            if j == k {
                assert forall|b: int| 0 <= b < BLOCK implies (#[trigger] m.may[k][b]).contains(c[k][b]) by {
                    assert(m.may[k][b].contains(base[k][b]));
                    assert(m.may[k][b].contains(y[b]));
                }
            }
        }
    }
    assert(c[i] == x);
    assert forall|j: int| 0 <= j < i implies has_page(place(ps1, j), #[trigger] c[j], page_at(ps1, j)) && !off_at(c, j) by {
        assert(c[j] == base[j]);
        assert(has_page(place(ps, j), base[j], page_at(ps, j)));
        assert(!off_at(base, j));
        assert(page_at(ps1, j) == page_at(ps, j));
        assert(place(ps1, j) == place(ps, j));
        let l = mirror_at(n, j);
        if l == k {
            assert(0 < j && j % 1360 != i % 1360);
            assert(c[l][j % 1360] == base[l][j % 1360]);
            assert(c[l][1360 + j % 1360] == base[l][1360 + j % 1360]);
            assert(c[l][2720 + j % 1360] == base[l][2720 + j % 1360]);
        } else {
            assert(c[l] == base[l]);
        }
        assert(!off_at(c, j));
    }
    assert(place(ps1, i) == place(ps, i));
    assert(page_at(ps1, i) == p);
    if !on_at(c, i) {
        assert(holds(c, ps1));
    }
}

/// The same, with what was made of its flag: `own` is what the block itself says, `next` what it or the mirror does.
proof fn lemma_looked(m: Media, base: Image, ps: Seq<Seq<u8>>, i: int, x: Seq<u8>, y: Seq<u8>, p: Seq<u8>, own: bool, next: bool) -> (c: Image)
    requires
        scanned(m, base, ps, i),
        m.cur.len() >= 3,
        i < blocks_of(m.cur.len() as int),
        block_image(m.may[i], x),
        block_image(m.may[mirror_at(m.cur.len() as int, i)], y),
        has_page(place(ps, i), x, p),
        i == 0 ==> p == magic(),
        own ==> next && !unset(x),
        !own ==> !set(x),
        !own && next ==> y[i % 1360] == 1 || y[1360 + i % 1360] == 1 || y[2720 + i % 1360] == 1,
        !next ==> y[i % 1360] != 1 || y[1360 + i % 1360] != 1 || y[2720 + i % 1360] != 1,
    ensures
        next ==> scanned(m, c, with(ps, i, p), i + 1),
        !next ==> could(m, with(ps, i, p)),
{
    let n = m.cur.len() as int;
    lemma_layout(n);
    let r = mirror_at(n, i);
    let c = seen(base, i, x, y);
    lemma_seen(m, base, ps, i, x, y, p);
    assert(c[i] == x);
    let j = i % 1360;
    assert(c[r][j] == y[j] && c[r][1360 + j] == y[1360 + j] && c[r][2720 + j] == y[2720 + j]);
    assert(next ==> !off_at(c, i));
    assert(!next ==> !on_at(c, i));
    c
}

// --- emptying ---

/// Of `m0` only block 0, where `d` was written, and its mirror, where zeros were if `off`, are no longer as they were.
spec fn wiping(m0: Media, m: Media, d: Seq<u8>, off: bool) -> bool {
    &&& m.wf()
    &&& m.cur.len() == m0.cur.len()
    &&& forall|j: int, k: int, v: u8|
        0 <= j < m.cur.len() && 0 <= k < BLOCK && #[trigger] m.may[j][k].contains(v) ==> m0.may[j][k].contains(v) || (j == 0 && v == d[k])
            || (off && j == blocks_of(m.cur.len() as int) && v == 0)
}

proof fn lemma_wiping_write(m0: Media, m: Media, d: Seq<u8>, off: bool, j: int, x: Seq<u8>)
    requires
        wiping(m0, m, d, off),
        0 <= j < m.cur.len(),
        x.len() == BLOCK,
        j == 0 && x == d || off && j == blocks_of(m.cur.len() as int) && x == Seq::new(BLOCK as nat, |k: int| 0u8),
    ensures
        wiping(m0, m.write(j, x), d, off),
{
    lemma_write_wf(m, j, x);
}

proof fn lemma_wiping_flush(m0: Media, m: Media, d: Seq<u8>, off: bool)
    requires
        wiping(m0, m, d, off),
    ensures
        wiping(m0, m.flushed(), d, off),
{
    lemma_flushed(m);
    let f = m.flushed();
    assert forall|j: int, k: int, v: u8| 0 <= j < f.cur.len() && 0 <= k < BLOCK && #[trigger] f.may[j][k].contains(v) implies m0.may[j][k].contains(
        v,
    ) || (j == 0 && v == d[k]) || (off && j == blocks_of(f.cur.len() as int) && v == 0) by {
        assert(m.may[j][k].contains(m.cur[j][k]));
        assert(m.may[j][k].contains(v));
    }
}

/// `img` with every byte a crash at `m0` could not have left as it is there.
spec fn undone(m0: Media, img: Image) -> Image {
    Seq::new(
        m0.cur.len(),
        |j: int|
            Seq::new(
                BLOCK as nat,
                |k: int|
                    if m0.may[j][k].contains(img[j][k]) {
                        img[j][k]
                    } else {
                        m0.cur[j][k]
                    },
            ),
    )
}

/// Block 0 is always the head, and the others are as they were.
proof fn lemma_undone(m0: Media, m: Media, d: Seq<u8>, off: bool, next: bool, img: Image)
    requires
        m0.wf(),
        m0.cur.len() >= 3,
        sure(m0),
        wiping(m0, m, d, off),
        d == block_of(0, magic(), next),
        m.crash_image(img),
    ensures
        m0.crash_image(undone(m0, img)),
        good(undone(m0, img)),
        has_page(0, img[0], magic()),
        forall|j: int| 1 <= j < m0.cur.len() && (j == blocks_of(m0.cur.len() as int) ==> !off) ==> #[trigger] img[j] == undone(m0, img)[j],
        forall|k: int| 0 <= k < BLOCK && undone(m0, img)[0][k] != #[trigger] img[0][k] ==> img[0][k] == d[k],
        forall|k: int|
            0 <= k < BLOCK && undone(m0, img)[blocks_of(m0.cur.len() as int)][k] != #[trigger] img[blocks_of(m0.cur.len() as int)][k]
                ==> img[blocks_of(m0.cur.len() as int)][k] == 0,
{
    hide(body);
    let n = m0.cur.len() as int;
    lemma_layout(n);
    lemma_block_of(0, magic(), next);
    let b = undone(m0, img);
    assert(m0.crash_image(b)) by {
        assert forall|j: int| 0 <= j < b.len() implies block_image(m0.may[j], #[trigger] b[j]) by {
            assert forall|k: int| 0 <= k < BLOCK implies (#[trigger] m0.may[j][k]).contains(b[j][k]) by {}
        }
    }
    assert(good(b));
    assert forall|j: int, k: int| 0 <= j < n && 0 <= k < BLOCK implies m.may[j][k].contains(#[trigger] img[j][k]) by {
        assert(block_image(m.may[j], img[j]));
    }
    assert forall|j: int| 1 <= j < n && (j == blocks_of(n) ==> !off) implies #[trigger] img[j] == b[j] by {
        assert(block_image(m.may[j], img[j]));
        assert(img[j] =~= b[j]);
    }
    assert(img[0].take(BODY as int) =~= body(0, magic())) by {
        assert(d.take(BODY as int) == body(0, magic()));
        lemma_body(0, magic());
        assert(block_image(m.may[0], img[0]));
        assert forall|k: int| 0 <= k < BODY implies img[0][k] == #[trigger] body(0, magic())[k] by {
            assert(d.take(BODY as int)[k] == d[k]);
            assert(b[0].take(BODY as int)[k] == b[0][k]);
        }
    }
}

/// Logs in images that differ only in block 0's flag and its mirror are the same, if there are any.
proof fn lemma_same_logs(b: Image, img: Image)
    requires
        good(b),
        b.len() == img.len() >= 3,
        has_page(0, img[0], magic()),
        forall|j: int| 1 <= j < b.len() && j != blocks_of(b.len() as int) ==> #[trigger] img[j] == b[j],
        starts(img) ==> starts(b),
    ensures
        good(img),
        starts(img) ==> gen_in(img) == gen_in(b) && forall|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && ps.len() > 0 ==> holds(b, ps),
{
    hide(body);
    let n = b.len() as int;
    lemma_layout(n);
    let t = choose|t: int| good_to(b, t);
    assert forall|i: int| 1 <= i < blocks_of(n) implies #[trigger] off_at(img, i) == off_at(b, i) && on_at(img, i) == on_at(b, i) by {
        assert(img[mirror_at(n, i)] == b[mirror_at(n, i)]);
    }
    if starts(img) {
        assert(t >= 1);
        assert(img[1] == b[1]);
        assert(off_at(img, t));
        assert forall|i: int| 0 <= i <= t implies valid(place_in(img, i), #[trigger] img[i]) by {
            assert(valid(place_in(b, i), b[i]));
        }
        assert(good_to(img, t));
        assert forall|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && ps.len() > 0 implies holds(b, ps) by {
            assert(has_page(0, b[0], magic())) by {
                assert(valid(place_in(b, 0), b[0]));
            }
            assert forall|i: int| 0 <= i <= ps.len() implies has_page(place(ps, i), #[trigger] b[i], page_at(ps, i)) by {
                assert(has_page(place(ps, i), img[i], page_at(ps, i)));
            }
            assert forall|i: int| 0 <= i < ps.len() implies !#[trigger] off_at(b, i) by {
                assert(!off_at(img, i));
            }
        }
    } else {
        assert(good_to(img, 0)) by {
            assert(valid(0, img[0]));
        }
    }
}

/// Where a crash could only leave logs, one while the log is emptied leaves the same log or none.
proof fn lemma_wiping(m0: Media, m: Media, d: Seq<u8>, img: Image)
    requires
        m0.wf(),
        m0.cur.len() >= 3,
        sure(m0),
        wiping(m0, m, d, true),
        d == block_of(0, magic(), false),
        m.crash_image(img),
    ensures
        wanes(m0)(img),
{
    hide(body);
    hide(good);
    let b = undone(m0, img);
    lemma_undone(m0, m, d, true, false, img);
    lemma_block_of(0, magic(), false);
    lemma_layout(m0.cur.len() as int);
    if off_at(b, 0) {
        let r = blocks_of(m0.cur.len() as int);
        assert(img[0][4084] == b[0][4084] || img[0][4084] == d[4084]);
        assert(img[0][4088] == b[0][4088] || img[0][4088] == d[4088]);
        assert(img[0][4092] == b[0][4092] || img[0][4092] == d[4092]);
        assert(img[r][0] == b[r][0] || img[r][0] == 0);
        assert(img[r][1360] == b[r][1360] || img[r][1360] == 0);
        assert(img[r][2720] == b[r][2720] || img[r][2720] == 0);
        assert(off_at(img, 0));
    }
    lemma_same_logs(b, img);
    assert(fades(b, img));
}

/// What a crash leaves while the log on `m` is made empty: what one at `m` could have, but perhaps empty.
pub open spec fn wanes(m: Media) -> spec_fn(Image) -> bool {
    |img: Image| exists|was: Image| #[trigger] m.crash_image(was) && fades(was, img)
}

/// What a crash leaves while the log on `m`, which can be read as not empty, is made to be read so for sure.
pub open spec fn pins(m: Media) -> spec_fn(Image) -> bool {
    |img: Image|
        {
            &&& exists|was: Image| #[trigger] m.crash_image(was) && fades(was, img)
            &&& empties(img) ==> exists|was: Image| #[trigger] m.crash_image(was) && empties(was)
        }
}

proof fn lemma_pinning(m0: Media, m: Media, d: Seq<u8>, img: Image, w: Image)
    requires
        m0.wf(),
        m0.cur.len() >= 3,
        sure(m0),
        wiping(m0, m, d, false),
        d == block_of(0, magic(), true),
        m.crash_image(img),
        m0.crash_image(w),
        starts(w),
    ensures
        pins(m0)(img),
{
    hide(body);
    hide(good);
    let n = m0.cur.len() as int;
    let r = blocks_of(n);
    let b = undone(m0, img);
    lemma_undone(m0, m, d, false, true, img);
    lemma_block_of(0, magic(), true);
    lemma_layout(n);
    if empties(img) {
        assert(img[0][4084] == b[0][4084] || img[0][4084] == d[4084]);
        assert(img[0][4088] == b[0][4088] || img[0][4088] == d[4088]);
        assert(img[0][4092] == b[0][4092] || img[0][4092] == d[4092]);
        assert(img[r] == b[r]);
        assert(empties(b));
    }
    // the first flag as `w` has it
    let c = b.update(0, w[0]).update(r, w[r]);
    assert(m0.crash_image(c)) by {
        assert forall|j: int| 0 <= j < c.len() implies block_image(m0.may[j], #[trigger] c[j]) by {
            assert(block_image(m0.may[j], b[j]));
            assert(block_image(m0.may[j], w[j]));
        }
    }
    assert(good(c));
    assert(starts(c));
    lemma_same_logs(c, img);
    assert(fades(c, img));
}

/// Whatever a crash left, a log that starts is of one generation, if recovery is sure to succeed.
pub proof fn lemma_one_gen(m: Media, v: Image, w: Image)
    requires
        m.wf(),
        m.cur.len() >= 3,
        sure(m),
        m.crash_image(v),
        m.crash_image(w),
        starts(v),
        starts(w),
    ensures
        gen_in(v) == gen_in(w),
{
    hide(body);
    let n = m.cur.len() as int;
    lemma_layout(n);
    assert forall|z: Seq<u8>| #[trigger] block_image(m.may[1], z) implies valid(1, z) by {
        let c = v.update(1, z);
        assert(m.crash_image(c)) by {
            assert forall|j: int| 0 <= j < c.len() implies block_image(m.may[j], #[trigger] c[j]) by {
                assert(block_image(m.may[j], v[j]));
            }
        }
        assert(good(c));
        let t = choose|t: int| good_to(c, t);
        if t == 0 {
            assert(off_at(c, 0));
            assert(blocks_of(n) > 1 ==> off_at(v, 0));
            let u = choose|u: int| good_to(v, u);
            assert(off_at(v, u));
            assert(u > 0);
        }
        assert(valid(place_in(c, 1), c[1]));
    }
    assert(good(v));
    let t = choose|t: int| good_to(v, t);
    assert(t >= 1);
    assert(valid(place_in(v, 1), v[1]));
    let p = choose|p: Seq<u8>| has_page(1, v[1], p);
    assert(block_image(m.may[1], v[1]) && block_image(m.may[1], w[1]));
    lemma_one_page(1, m.may[1], v[1], w[1], p);
    lemma_first(v[1], p);
    lemma_first(w[1], p);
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

// --- appending ---

/// The mirror that says of the first `j + 1` blocks it has the flags of that the log goes on.
spec fn mirror_block(j: int) -> Seq<u8> {
    Seq::new(BLOCK as nat, |c: int| if c < 4080 && c % 1360 <= j { 1u8 } else { 0u8 })
}

fn make_mirror(j: usize) -> (x: Vec<u8>)
    requires
        j < 1360,
    ensures
        x@ == mirror_block(j as int),
        x@.len() == BLOCK,
{
    let mut x: Vec<u8> = Vec::with_capacity(BLOCK);
    let ghost m = mirror_block(j as int);
    grow(&mut x, j + 1, 1);
    pad(&mut x, 1360);
    assert(x@ =~= m.take(1360));
    grow(&mut x, 1360 + j + 1, 1);
    pad(&mut x, 2720);
    assert(x@ =~= m.take(2720));
    grow(&mut x, 2720 + j + 1, 1);
    pad(&mut x, BLOCK);
    assert(x@ =~= m);
    x
}

fn zeros() -> (x: Vec<u8>)
    ensures
        x@ == Seq::new(BLOCK as nat, |k: int| 0u8),
{
    let mut x: Vec<u8> = Vec::with_capacity(BLOCK);
    pad(&mut x, BLOCK);
    assert(x@ =~= Seq::new(BLOCK as nat, |k: int| 0u8));
    x
}

/// All of a log of `b` is durable, but block `n` is `x` or `y`, or torn between them, and the mirrors of the blocks up to it may say
/// anything.
spec fn joins(m: Media, b: Seq<Seq<u8>>, n: int, x: Seq<u8>, y: Seq<u8>) -> bool {
    &&& m.wf()
    &&& 3 <= m.cur.len()
    &&& 0 <= n < b.len() < blocks_of(m.cur.len() as int)
    &&& forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).len() <= DATA
    &&& forall|i: int| 0 <= i <= b.len() && i != n ==> m.solid(i) && #[trigger] m.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len())
    &&& forall|k: int, v: u8| 0 <= k < BLOCK && #[trigger] m.may[n][k].contains(v) ==> v == x[k] || v == y[k]
    &&& forall|i: int, c: int, v: u8|
        n < i < blocks_of(m.cur.len() as int) && (c == i % 1360 || c == 1360 + i % 1360 || c == 2720 + i % 1360) && #[trigger] m.may[mirror_at(
            m.cur.len() as int,
            i,
        )][c].contains(v) ==> v != 1
}

proof fn joins_len(m: Media, b: Seq<Seq<u8>>, n: int, x: Seq<u8>, y: Seq<u8>)
    requires
        joins(m, b, n, x, y),
    ensures
        m.wf(),
        b.len() < blocks_of(m.cur.len() as int),
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).len() <= DATA,
{
}

proof fn lemma_joins(m: Media, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, x: Seq<u8>, y: Seq<u8>, img: Image)
    requires
        joins(m, b, a.len() as int, x, y),
        a == b.take(a.len() as int),
        has_page(place(b, a.len() as int), x, page_at(b, a.len() as int)),
        has_page(place(b, a.len() as int), y, page_at(b, a.len() as int)),
        m.crash_image(img),
    ensures
        yields(img, a, b),
{
    hide(body);
    let n = a.len() as int;
    let l = m.cur.len() as int;
    lemma_layout(l);
    assert forall|i: int| 0 <= i <= b.len() && i != n implies #[trigger] img[i] == block_of(place(b, i), page_at(b, i), i < b.len()) by {
        assert(m.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()));
        assert(m.solid(i));
        lemma_solid(m, i, img);
    }
    assert(block_image(m.may[n], img[n]));
    assert forall|k: int| 0 <= k < BLOCK implies #[trigger] img[n][k] == x[k] || img[n][k] == y[k] by {
        assert(m.may[n][k].contains(img[n][k]));
    }
    lemma_mix(place(b, n), x, y, img[n], page_at(b, n));
    let e = b.len() as int;
    let r = mirror_at(l, e);
    assert(block_image(m.may[r], img[r]));
    assert(munset(img, e)) by {
        assert(m.may[r][e % 1360].contains(img[r][e % 1360]));
        assert(m.may[r][1360 + e % 1360].contains(img[r][1360 + e % 1360]));
        assert(m.may[r][2720 + e % 1360].contains(img[r][2720 + e % 1360]));
    }
    lemma_flip(img, a, b);
}

proof fn lemma_joins_flush(m: Media, b: Seq<Seq<u8>>, n: int, x: Seq<u8>, y: Seq<u8>)
    requires
        joins(m, b, n, x, y),
    ensures
        joins(m.flushed(), b, n, x, y),
{
    let f = m.flushed();
    let l = m.cur.len() as int;
    lemma_layout(l);
    lemma_flushed(m);
    assert forall|j: int, k: int, v: u8| 0 <= j < l && 0 <= k < BLOCK && #[trigger] f.may[j][k].contains(v) implies m.may[j][k].contains(v) by {
        assert(m.may[j][k].contains(m.cur[j][k]));
    }
    assert forall|i: int| 0 <= i <= b.len() && i != n implies f.solid(i) && #[trigger] f.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()) by {
        assert(m.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()));
        assert(m.solid(i));
        assert(m.firm(i));
    }
}

/// Block `n` was written with its flag set, or the mirror that says so.
proof fn lemma_joins_write(m: Media, b: Seq<Seq<u8>>, n: int, x: Seq<u8>, y: Seq<u8>)
    requires
        joins(m, b, n, x, y),
        y.len() == BLOCK,
    ensures
        joins(m.write(n, y), b, n, x, y),
        joins(m.write(mirror_at(m.cur.len() as int, n), mirror_block(n % 1360)), b, n, x, y),
{
    let l = m.cur.len() as int;
    let r = mirror_at(l, n);
    let z = mirror_block(n % 1360);
    lemma_layout(l);
    lemma_write_wf(m, n, y);
    lemma_write_wf(m, r, z);
    let (w, u) = (m.write(n, y), m.write(r, z));
    assert forall|i: int| 0 <= i <= b.len() && i != n implies w.solid(i) && #[trigger] w.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()) by {
        assert(m.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()));
        assert(m.solid(i));
    }
    assert forall|i: int| 0 <= i <= b.len() && i != n implies u.solid(i) && #[trigger] u.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()) by {
        assert(m.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()));
        assert(m.solid(i));
    }
    assert forall|i: int, c: int, v: u8|
        n < i < blocks_of(l) && (c == i % 1360 || c == 1360 + i % 1360 || c == 2720 + i % 1360) && #[trigger] u.may[mirror_at(l, i)][c].contains(v) implies v
        != 1 by {
        if mirror_at(l, i) == r {
            assert(i % 1360 > n % 1360);
            assert(z[c] == 0);
            assert(m.may[mirror_at(l, i)][c].contains(v) || v == z[c]);
        }
    }
}

proof fn lemma_laid_joined(m: Media, a: Seq<Seq<u8>>, done: Seq<Seq<u8>>, b: Seq<Seq<u8>>, y: Seq<u8>)
    requires
        clean(m, a),
        forall|i: int| a.len() < i < blocks_of(m.cur.len() as int) ==> #[trigger] munset(m.cur, i),
        forall|j: int| blocks_of(m.cur.len() as int) < j < m.cur.len() ==> m.firm(j),
        done.len() > 0,
        b == a + done,
        b.len() < blocks_of(m.cur.len() as int),
        y.len() == BLOCK,
        laid(m, a.len() as int, b, done, false),
    ensures
        a == b.take(a.len() as int),
        joins(m.flushed(), b, a.len() as int, m.cur[a.len() as int], y),
        page_at(b, a.len() as int) == page_at(a, a.len() as int),
        place(b, a.len() as int) == place(a, a.len() as int),
        forall|j: int| blocks_of(m.cur.len() as int) <= j < m.cur.len() ==> m.flushed().solid(j),
{
    hide(block_of);
    hide(place);
    hide(clean);
    hide(joins);
    reveal(laid);
    lemma_joined(m, a, done, b, y);
}

/// `done` stands in the blocks after the `n`-th, not yet moved by a flush; `more`: the last of them says that another follows.
#[verifier::opaque]
spec fn laid(m: Media, n: int, b: Seq<Seq<u8>>, done: Seq<Seq<u8>>, more: bool) -> bool {
    &&& forall|j: int| 0 <= j < done.len() ==> (#[trigger] done[j]).len() <= DATA
    &&& forall|j: int| 0 <= j < done.len() ==> #[trigger] m.cur[n + 1 + j] == block_of(place(b, n + 1 + j), done[j], more || j + 1 < done.len())
        && !m.loose[n + 1 + j]
}

/// One block more.
proof fn lemma_laid(m: Media, n: int, b: Seq<Seq<u8>>, done: Seq<Seq<u8>>, p: Seq<u8>, next: bool, x: Seq<u8>)
    requires
        m.wf(),
        laid(m, n, b, done, true),
        0 <= n,
        n + 1 + done.len() < m.cur.len(),
        p.len() <= DATA,
        x == block_of(place(b, n + 1 + done.len()), p, next),
    ensures
        laid(m.write(n + 1 + done.len(), x), n, b, done.push(p), next),
{
    hide(block_of);
    hide(place);
    reveal(laid);
    let w = m.write(n + 1 + done.len(), x);
    let d = done.push(p);
    assert forall|j: int| 0 <= j < d.len() implies #[trigger] w.cur[n + 1 + j] == block_of(place(b, n + 1 + j), d[j], next || j + 1 < d.len())
        && !w.loose[n + 1 + j] by {
        if j < done.len() {
            assert(m.cur[n + 1 + j] == block_of(place(b, n + 1 + j), done[j], true) && !m.loose[n + 1 + j]);
        }
    }
}

/// The new blocks `done` written after a clean log `a` make, but for the flag of its last block, the log `b`.
proof fn lemma_joined(m: Media, a: Seq<Seq<u8>>, done: Seq<Seq<u8>>, b: Seq<Seq<u8>>, y: Seq<u8>)
    requires
        clean(m, a),
        forall|i: int| a.len() < i < blocks_of(m.cur.len() as int) ==> #[trigger] munset(m.cur, i),
        forall|j: int| blocks_of(m.cur.len() as int) < j < m.cur.len() ==> m.firm(j),
        done.len() > 0,
        b == a + done,
        b.len() < blocks_of(m.cur.len() as int),
        y.len() == BLOCK,
        forall|j: int| 0 <= j < done.len() ==> (#[trigger] done[j]).len() <= DATA,
        forall|j: int| 0 <= j < done.len() ==> #[trigger] m.cur[a.len() + 1 + j] == block_of(
            place(b, a.len() + 1 + j),
            done[j],
            j + 1 < done.len(),
        ) && !m.loose[a.len() + 1 + j],
    ensures
        a == b.take(a.len() as int),
        joins(m.flushed(), b, a.len() as int, m.cur[a.len() as int], y),
        page_at(b, a.len() as int) == page_at(a, a.len() as int),
        place(b, a.len() as int) == place(a, a.len() as int),
        forall|j: int| blocks_of(m.cur.len() as int) <= j < m.cur.len() ==> m.flushed().solid(j),
{
    hide(body);
    hide(block_of);
    let n = a.len() as int;
    let l = m.cur.len() as int;
    let f = m.flushed();
    lemma_layout(l);
    lemma_flushed(m);
    assert(b.take(n) =~= a);
    assert forall|j: int| blocks_of(l) <= j < l implies f.solid(j) by {
        assert(m.firm(j));
    }
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]).len() <= DATA by {
        if i < n {
            assert(b[i] == a[i]);
        } else {
            assert(b[i] == done[i - n]);
        }
    }
    assert forall|i: int| 0 <= i <= b.len() && i != n implies f.solid(i) && #[trigger] f.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()) by {
        if i < n {
            assert(m.cur[i] == block_of(place(a, i), page_at(a, i), i < a.len()));
            assert(m.solid(i));
        } else {
            let j = i - n - 1;
            assert(m.cur[a.len() + 1 + j] == block_of(place(b, a.len() + 1 + j), done[j], j + 1 < done.len()));
        }
        assert(m.firm(i));
    }
    assert(m.solid(n));
    assert forall|i: int, c: int, v: u8|
        n < i < blocks_of(l) && (c == i % 1360 || c == 1360 + i % 1360 || c == 2720 + i % 1360) && #[trigger] f.may[mirror_at(l, i)][c].contains(v) implies v
        != 1 by {
        assert(munset(m.cur, i));
        assert(f.solid(mirror_at(l, i)));
    }
}

/// The flag and its mirror are durable: the log is `b`.
proof fn lemma_entered(m: Media, b: Seq<Seq<u8>>, n: int, x: Seq<u8>)
    requires
        joins(m, b, n, x, block_of(place(b, n), page_at(b, n), true)),
        forall|j: int| blocks_of(m.cur.len() as int) <= j < m.cur.len() ==> m.solid(j),
    ensures
        clean(
            m.write(n, block_of(place(b, n), page_at(b, n), true)).write(mirror_at(m.cur.len() as int, n), mirror_block(n % 1360)).flushed(),
            b,
        ),
        mset(
            m.write(n, block_of(place(b, n), page_at(b, n), true)).write(mirror_at(m.cur.len() as int, n), mirror_block(n % 1360)).cur,
            n,
        ),
{
    hide(body);
    hide(block_of);
    let y = block_of(place(b, n), page_at(b, n), true);
    let l = m.cur.len() as int;
    let r = mirror_at(l, n);
    let z = mirror_block(n % 1360);
    lemma_layout(l);
    assert(y.len() == BLOCK) by {
        reveal(block_of);
        lemma_block_of(place(b, n), page_at(b, n), true);
    }
    lemma_write_wf(m, n, y);
    let w = m.write(n, y);
    lemma_write_wf(w, r, z);
    let u = w.write(r, z);
    lemma_flushed(u);
    let f = u.flushed();
    assert forall|i: int| 0 <= i <= b.len() implies f.solid(i) && #[trigger] f.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()) by {
        if i != n {
            assert(m.cur[i] == block_of(place(b, i), page_at(b, i), i < b.len()));
            assert(m.solid(i));
        }
        assert(u.firm(i));
    }
    assert forall|j: int| blocks_of(l) <= j < l implies f.solid(j) by {
        assert(m.solid(j));
        assert(u.firm(j));
    }
    assert forall|i: int| b.len() <= i < blocks_of(l) implies #[trigger] munset(f.cur, i) by {
        let q = mirror_at(l, i);
        if q == r {
            assert(i % 1360 > n % 1360);
        } else {
            assert(m.solid(q));
            assert(m.may[q][i % 1360].contains(m.cur[q][i % 1360]));
            assert(m.may[q][1360 + i % 1360].contains(m.cur[q][1360 + i % 1360]));
            assert(m.may[q][2720 + i % 1360].contains(m.cur[q][2720 + i % 1360]));
        }
    }
}

impl Log {
    /// The log is what `part` of a device in state `d` holds.
    pub closed spec fn inv(&self, d: DiskState) -> bool {
        &&& self.crc.inv()
        &&& self.n == self.pages@.len()
        &&& 3 <= self.part.n <= u32::MAX
        &&& self.n < blocks_of(self.part.n as int)
        &&& self.n > 0 ==> self.gen == gen_of(self.pages@[0]) && 0 <= self.flip@ < self.n
        &&& !d.dead ==> {
            &&& self.part.ready(d)
            &&& clean(self.part.on(d), self.pages@)
            &&& self.last@ == self.part.on(d).cur[self.n as int]
            &&& self.n > 0 ==> mset(self.part.on(d).cur, self.flip@)
        }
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
        blocks_of(self.part().n as int) - 1 - self@.len()
    }

    pub proof fn lemma_part(&self, d: DiskState)
        requires
            self.inv(d),
        ensures
            3 <= self.part().n <= u32::MAX,
    {
    }

    pub proof fn lemma_dead(&self, a: DiskState, b: DiskState)
        requires
            self.inv(a),
            b.dead,
        ensures
            self.inv(b),
    {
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
            lemma_layout(self.part.n as int);
        }
    }

    /// The block whose flag let in the last thing appended.
    pub closed spec fn hinge(&self) -> int {
        self.flip@
    }

    /// If the last write of that block was lost, so that it still says the log ends there, recovery nevertheless finds all of the log.
    pub proof fn lemma_lost(&self, d: DiskState, img: Image, x: Seq<u8>)
        requires
            self.inv(d),
            !d.dead,
            self@.len() > 0,
            self.part().on(d).crash_image(img),
            has_page(place(self@, self.hinge()), x, page_at(self@, self.hinge())),
        ensures
            0 <= self.hinge() < self@.len(),
            self@.len() < self.part().n,
            holds(img.update(self.hinge(), x), self@),
            yields(img.update(self.hinge(), x), self@, self@),
    {
        let (m, b, n) = (self.part.on(d), self@, self.flip@);
        lemma_layout(m.cur.len() as int);
        lemma_clean_nearly(m, b, img);
        let c = img.update(n, x);
        let r = mirror_at(m.cur.len() as int, n);
        assert(img[r] == m.cur[r]);
        assert(munset(m.cur, b.len() as int));
        assert(img[mirror_at(m.cur.len() as int, b.len() as int)] == m.cur[mirror_at(m.cur.len() as int, b.len() as int)]);
        assert(c[r] == img[r]);
        assert(mset(c, n));
        assert(munset(img, b.len() as int));
        assert(c[mirror_at(m.cur.len() as int, b.len() as int)] == img[mirror_at(m.cur.len() as int, b.len() as int)]);
        lemma_exact(c, b, n);
    }

    pub fn room_exec(&self) -> (r: u64)
        requires
            exists|d: DiskState| #[trigger] self.inv(d),
        ensures
            r == self.room(),
    {
        self.part.n - self.part.n / 1361 - 2 - 1 - self.n
    }

    /// Makes the part an empty log. A crash before it returns can leave the log that was there; if there was none, no log at all.
    pub fn create<D: Disk>(part: Part, dev: &mut D) -> (r: Result<Log, IoError>)
        requires
            part.ready(old(dev)@),
            3 <= part.n <= u32::MAX,
        ensures
            r matches Ok(l) ==> l.inv(final(dev)@) && l@.len() == 0 && l.part() == part,
            final(dev)@.dead == (r is Err),
            r is Err ==> old(dev)@.faulty,
            calls(old(dev)@, final(dev)@) <= 3,
            part.steps(old(dev)@, final(dev)@, any()),
            sure(part.on(old(dev)@)) ==> part.steps(old(dev)@, final(dev)@, wanes(part.on(old(dev)@))),
    {
        hide(wanes);
        hide(body);
        let ghost d0 = dev@;
        let ghost m0 = part.on(d0);
        let ghost q = if sure(m0) { wanes(m0) } else { any() };
        let crc = Crc::new();
        let head = magic_exec();
        assert(head@.subrange(0, 8) =~= magic());
        let last = make_block(&crc, 0, head.as_slice(), 0, 8, false);
        let ghost d = last@;
        let blank = zeros();
        let lo = part.n - part.n / 1361 - 2;
        let ghost m1 = m0.write(0, d);
        let ghost m2 = m1.write(lo as int, blank@);
        proof {
            part.lemma_wf(d0);
            lemma_layout(part.n as int);
            lemma_wiping_write(m0, m0, d, true, 0, d);
            lemma_wiping_write(m0, m1, d, true, lo as int, blank@);
            lemma_wiping_flush(m0, m2, d, true);
        }
        let r = part.write(dev, 0, last.as_slice());
        proof {
            Self::lemma_wipe_step(part, d0, d0, dev@, m1, d, q);
            part.lemma_steps_weaken(d0, dev@, q, any());
        }
        if let Err(e) = r {
            return Err(e);
        }
        let ghost d1 = dev@;
        let r = part.write(dev, lo, blank.as_slice());
        proof {
            Self::lemma_wipe_step(part, d0, d1, dev@, m2, d, q);
            part.lemma_steps_trans(d0, d1, dev@, q);
            part.lemma_steps_weaken(d0, dev@, q, any());
        }
        if let Err(e) = r {
            return Err(e);
        }
        let ghost d2 = dev@;
        let r = part.flush(dev);
        proof {
            lemma_flushed(m2);
            Self::lemma_wipe_step(part, d0, d2, dev@, if r is Ok { m2.flushed() } else { m2 }, d, q);
            part.lemma_steps_trans(d0, d2, dev@, q);
            part.lemma_steps_weaken(d0, dev@, q, any());
            assert(clean(m2.flushed(), Seq::empty())) by {
                assert(m2.firm(0));
                assert(m2.firm(lo as int));
                lemma_block_of(0, magic(), false);
            }
        }
        if let Err(e) = r {
            return Err(e);
        }
        Ok(Log { part, crc, n: 0, last, gen: 0, pages: Ghost(Seq::empty()), flip: Ghost(0) })
    }

    /// One call while the log is emptied, after which a crash leaves an image of `m`.
    proof fn lemma_wipe_step(part: Part, d0: DiskState, a: DiskState, b: DiskState, m: Media, d: Seq<u8>, q: spec_fn(Image) -> bool)
        requires
            part.ready(d0),
            part.n >= 3,
            part.ready(a),
            part.moved(a, b),
            !b.dead ==> b.media.wf(),
            part.on(b).may == m.may,
            wiping(part.on(d0), m, d, true),
            d == block_of(0, magic(), false),
            q == if sure(part.on(d0)) { wanes(part.on(d0)) } else { any() },
        ensures
            part.steps(a, b, q),
    {
        hide(wanes);
        part.lemma_wf(d0);
        assert forall|img: Image| #[trigger] part.on(b).crash_image(img) implies q(img) by {
            if sure(part.on(d0)) {
                assert(m.crash_image(img));
                lemma_wiping(part.on(d0), m, d, img);
            }
        }
        part.lemma_steps_one(a, b, q);
    }

    /// Makes a log that was read as not empty one that is read so for sure: a crash may have torn its first flag.
    pub fn pin<D: Disk>(part: Part, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            part.ready(old(dev)@),
            3 <= part.n <= u32::MAX,
        ensures
            final(dev)@.dead == (r is Err),
            r is Err ==> old(dev)@.faulty,
            part.steps(old(dev)@, final(dev)@, any()),
            final(dev)@.trace.len() > old(dev)@.trace.len(),
            calls(old(dev)@, final(dev)@) <= 2,
            sure(part.on(old(dev)@)) && (exists|w: Image| #[trigger] part.on(old(dev)@).crash_image(w) && starts(w)) ==> part.steps(
                old(dev)@,
                final(dev)@,
                pins(part.on(old(dev)@)),
            ),
            r is Ok ==> part.ready(final(dev)@) && forall|img: Image| #[trigger] part.on(final(dev)@).crash_image(img) ==> on_at(img, 0),
    {
        hide(pins);
        hide(body);
        let ghost d0 = dev@;
        let ghost m0 = part.on(d0);
        let ghost all = sure(m0) && exists|w: Image| #[trigger] m0.crash_image(w) && starts(w);
        let ghost q = if all { pins(m0) } else { any() };
        let crc = Crc::new();
        let head = magic_exec();
        assert(head@.subrange(0, 8) =~= magic());
        let x = make_block(&crc, 0, head.as_slice(), 0, 8, true);
        let ghost d = x@;
        let ghost m1 = m0.write(0, d);
        proof {
            part.lemma_wf(d0);
            lemma_wiping_write(m0, m0, d, false, 0, d);
            lemma_wiping_flush(m0, m1, d, false);
        }
        let r = part.write(dev, 0, x.as_slice());
        proof {
            Self::lemma_pin_step(part, d0, d0, dev@, m1, d, q);
            part.lemma_steps_weaken(d0, dev@, q, any());
        }
        r?;
        let ghost d1 = dev@;
        let r = part.flush(dev);
        proof {
            lemma_flushed(m1);
            Self::lemma_pin_step(part, d0, d1, dev@, if r is Ok { m1.flushed() } else { m1 }, d, q);
            part.lemma_steps_trans(d0, d1, dev@, q);
            part.lemma_steps_weaken(d0, dev@, q, any());
            assert(m1.firm(0));
            lemma_block_of(0, magic(), true);
            if r is Ok {
                assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies on_at(img, 0) by {
                    lemma_solid(m1.flushed(), 0, img);
                }
            }
        }
        r
    }

    proof fn lemma_pin_step(part: Part, d0: DiskState, a: DiskState, b: DiskState, m: Media, d: Seq<u8>, q: spec_fn(Image) -> bool)
        requires
            part.ready(d0),
            part.n >= 3,
            part.ready(a),
            part.moved(a, b),
            !b.dead ==> b.media.wf(),
            part.on(b).may == m.may,
            wiping(part.on(d0), m, d, false),
            d == block_of(0, magic(), true),
            q == if sure(part.on(d0)) && exists|w: Image| #[trigger] part.on(d0).crash_image(w) && starts(w) {
                pins(part.on(d0))
            } else {
                any()
            },
        ensures
            part.steps(a, b, q),
    {
        hide(pins);
        let m0 = part.on(d0);
        part.lemma_wf(d0);
        assert forall|img: Image| #[trigger] part.on(b).crash_image(img) implies q(img) by {
            if sure(m0) && exists|w: Image| #[trigger] m0.crash_image(w) && starts(w) {
                let w = choose|w: Image| #[trigger] m0.crash_image(w) && starts(w);
                assert(m.crash_image(img));
                lemma_pinning(m0, m, d, img, w);
            }
        }
        part.lemma_steps_one(a, b, q);
    }

    /// Recovery: the pages, each in its own vector. The device is only read, so another read may find a torn flag the other way:
    /// whoever goes on with the log copies it.
    pub fn scan<D: Disk>(part: Part, dev: &D) -> (r: Result<Vec<Vec<u8>>, LogError>)
        requires
            part.ready(dev@),
            3 <= part.n <= u32::MAX,
        ensures
            r matches Ok(ps) ==> {
                &&& sure(part.on(dev@)) || !dev@.faulty ==> could(part.on(dev@), ps@.map_values(|v: Vec<u8>| v@))
                &&& ps@.len() < blocks_of(part.n as int)
                &&& forall|i: int| 0 <= i < ps@.len() ==> (#[trigger] ps@[i])@.len() <= DATA
            },
            r matches Err(LogError::Io) ==> dev@.faulty,
            r matches Err(LogError::Corrupt) ==> dev@.faulty || !sure(part.on(dev@)),
    {
        hide(body);
        hide(scanned);
        hide(could);
        hide(good);
        let ghost m = part.on(dev@);
        let ghost known = sure(m) || !dev@.faulty;
        let crc = Crc::new();
        let head = magic_exec();
        let blocks = part.n - part.n / 1361 - 2;
        let mut out: Vec<Vec<u8>> = Vec::new();
        let mut i: u64 = 0;
        let mut gen: u32 = 0;
        let ghost mut pages: Seq<Seq<u8>> = Seq::empty();
        let ghost mut base: Image = m.cur;
        proof {
            part.lemma_wf(dev@);
            lemma_layout(part.n as int);
            lemma_cur_image(m);
            assert(scanned(m, base, pages, 0)) by {
                reveal(scanned);
            }
            assert(pages =~= out@.map_values(|v: Vec<u8>| v@));
        }
        while i < blocks
            invariant
                crc.inv(),
                part.ready(dev@),
                3 <= part.n <= u32::MAX,
                m == part.on(dev@),
                m.wf(),
                m.cur.len() == part.n,
                blocks == blocks_of(part.n as int),
                known == (sure(m) || !dev@.faulty),
                head@ == magic(),
                i <= blocks,
                known ==> scanned(m, base, pages, i as int),
                pages.len() == (if i == 0 { 0 } else { i - 1 }),
                pages == out@.map_values(|v: Vec<u8>| v@),
                pages.len() > 0 ==> gen == gen_of(pages[0]),
                forall|j: int| 0 <= j < out@.len() ==> (#[trigger] out@[j])@.len() <= DATA,
            decreases blocks - i,
        {
            proof {
                lemma_layout(part.n as int);
                if sure(m) {
                    lemma_goes_on(m, base, pages, i as int);
                }
            }
            let got = match part.read(dev, i) {
                Ok(g) => g,
                Err(_) => return Err(LogError::Io),
            };
            let ghost x = lemma_read(m, i as int, dev@.faulty, got@);
            proof {
                lemma_shows(m, i as int, x);
            }
            let at = place_exec(gen, i, Ghost(pages));
            let (p, own) = match parse(&crc, at, got.as_slice(), Ghost(x)) {
                Some(v) => v,
                None => return Err(LogError::Corrupt),
            };
            if i == 0 && !same(p.as_slice(), head.as_slice()) {
                proof {
                    if sure(m) {
                        lemma_body_inj(0, p@, magic());
                    }
                }
                return Err(LogError::Corrupt);
            }
            let ghost r = mirror_at(part.n as int, i as int);
            let ghost mut y: Seq<u8> = base[r];
            let mut next = own;
            if !own {
                let got = match part.read(dev, mirror_exec(part.n, i)) {
                    Ok(g) => g,
                    Err(_) => return Err(LogError::Io),
                };
                proof {
                    y = lemma_read(m, r, dev@.faulty, got@);
                    lemma_shows(m, r, y);
                }
                next = vote(got.as_slice(), (i % 1360) as usize, 1360, Ghost(y));
            }
            let ghost pages0 = pages;
            let ghost pv = p@;
            proof {
                if known {
                    if own {
                        assert(block_image(m.may[r], base[r])) by {
                            reveal(scanned);
                        }
                    }
                    base = lemma_looked(m, base, pages, i as int, x, y, pv, own, next);
                }
            }
            if i == 1 {
                gen = gen_exec(p.as_slice());
            }
            if i > 0 {
                out.push(p);
                proof {
                    pages = pages.push(pv);
                    assert(pages =~= out@.map_values(|v: Vec<u8>| v@));
                }
            }
            assert(pages == with(pages0, i as int, pv));
            if !next {
                return Ok(out);
            }
            i += 1;
        }
        proof {
            if sure(m) {
                lemma_goes_on(m, base, pages, i as int);
            }
        }
        Err(LogError::Corrupt)
    }

    /// Of an empty log, clears the mirrors of all blocks but the first: a longer log may have left some set.
    fn clear<D: Disk>(&self, dev: &mut D, Ghost(b): Ghost<Seq<Seq<u8>>>) -> (r: Result<(), IoError>)
        requires
            self.inv(old(dev)@),
            !old(dev)@.dead,
            self@.len() == 0,
        ensures
            self.inv(final(dev)@),
            final(dev)@.dead == (r is Err),
            r is Err ==> old(dev)@.faulty,
            final(dev)@.faulty == old(dev)@.faulty,
            calls(old(dev)@, final(dev)@) <= self.part().n / 1361 + 1,
            self.part().steps(old(dev)@, final(dev)@, |img: Image| yields(img, self@, b)),
            r is Ok ==> {
                let m = self.part().on(final(dev)@);
                &&& self.part().ready(final(dev)@)
                &&& clean(m, self@)
                &&& m.cur[0] == self.part().on(old(dev)@).cur[0]
                &&& forall|i: int| 0 < i < blocks_of(self.part().n as int) ==> #[trigger] munset(m.cur, i)
                &&& forall|j: int| blocks_of(self.part().n as int) < j < self.part().n ==> m.firm(j)
            },
    {
        hide(yields);
        hide(block_of);
        let part = self.part;
        let ghost d0 = dev@;
        let ghost a = self@;
        let ghost q = |img: Image| yields(img, a, b);
        let blank = zeros();
        let lo = part.n - part.n / 1361 - 2;
        let mut j = lo + 1;
        proof {
            part.lemma_wf(d0);
            part.lemma_steps_refl(d0, q);
            lemma_layout(part.n as int);
        }
        while j < part.n
            invariant
                part == self.part,
                d0 == old(dev)@,
                lo == blocks_of(part.n as int),
                1 <= lo < j <= part.n <= u32::MAX,
                3 <= part.n,
                self.inv(dev@),
                part.ready(dev@),
                !dev@.dead,
                a == self@,
                a.len() == 0,
                clean(part.on(dev@), a),
                part.on(dev@).cur[0] == part.on(d0).cur[0],
                q == (|img: Image| yields(img, a, b)),
                dev@.faulty == d0.faulty,
                calls(d0, dev@) == j - lo - 1,
                part.steps(d0, dev@, q),
                blank@ == Seq::new(BLOCK as nat, |k: int| 0u8),
                forall|i: int| lo < i < j ==> #[trigger] part.on(dev@).cur[i] == blank@ && !part.on(dev@).loose[i],
            decreases part.n - j,
        {
            let ghost d1 = dev@;
            let r = part.write(dev, j, blank.as_slice());
            proof {
                part.lemma_wf(d1);
                let m = part.on(d1);
                let w = m.write(j as int, blank@);
                lemma_write_wf(m, j as int, blank@);
                lemma_layout(part.n as int);
                assert(clean(w, a)) by {
                    assert(m.solid(0) && m.solid(lo as int));
                    assert(m.cur[0] == block_of(place(a, 0), page_at(a, 0), 0 < a.len()));
                    assert(w.solid(0));
                    assert(w.solid(lo as int));
                    assert(munset(m.cur, 0));
                    assert(munset(w.cur, 0));
                }
                assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                    assert(w.crash_image(img));
                    lemma_clean_both(w, a, b, img);
                }
                part.lemma_steps_one(d1, dev@, q);
                part.lemma_steps_trans(d0, d1, dev@, q);
            }
            if r.is_err() {
                return Err(IoError);
            }
            j += 1;
        }
        proof {
            let m = part.on(dev@);
            part.lemma_wf(dev@);
            assert forall|i: int| 0 < i < lo implies #[trigger] munset(m.cur, i) by {
                assert(m.cur[mirror_at(part.n as int, i)] == blank@);
            }
            assert forall|k: int| lo < k < part.n implies m.firm(k) by {
                assert(m.cur[k] == blank@);
            }
        }
        Ok(())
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
            calls(old(dev)@, final(dev)@) <= chunks(data@).len() + 4 + if old(self)@.len() == 0 {
                old(self).part().n / 1361 + 1
            } else {
                0
            },
            r is Ok ==> final(self)@ == old(self)@ + chunks(data@),
            r is Ok ==> final(self).hinge() == old(self)@.len(),
            r is Err ==> old(dev)@.faulty,
            old(self).part().steps(old(dev)@, final(dev)@, |img: Image| yields(img, old(self)@, old(self)@ + chunks(data@))),
    {
        hide(body);
        hide(yields);
        hide(joins);
        hide(Media::some_image);
        let part = self.part;
        let ghost d0 = dev@;
        let ghost a = self.pages@;
        let ghost b = a + chunks(data@);
        let ghost q = |img: Image| yields(img, a, b);
        proof {
            part.lemma_wf(d0);
            part.lemma_steps_refl(d0, q);
            lemma_layout(part.n as int);
        }
        let gen = if self.n > 0 { self.gen } else { gen_first(data) };
        assert(gen == gen_of(b[0])) by {
            if a.len() > 0 {
                assert(b[0] == a[0]);
            } else {
                assert(b[0] == chunks(data@)[0]);
            }
        }
        if self.n == 0 {
            self.clear(dev, Ghost(b))?;
        }
        let ghost extra = calls(d0, dev@);
        let n = self.n;
        let ghost d1 = dev@;
        let (at, last) = match self.lay(dev, data, gen, Ghost(b)) {
            Ok(x) => x,
            Err(e) => {
                proof {
                    part.lemma_steps_trans(d0, d1, dev@, q);
                }
                return Err(e);
            },
        };
        let ghost d2 = dev@;
        proof {
            part.lemma_steps_trans(d0, d1, d2, q);
        }
        assert(b.take(n as int) =~= a);
        assert(part.on(d1).cur[n as int] == block_of(place(a, n as int), page_at(a, n as int), n < a.len()));
        let r = self.enter(dev, Ghost(b));
        proof {
            part.lemma_steps_trans(d0, d2, dev@, q);
        }
        r?;
        self.n = at;
        self.last = last;
        self.gen = gen;
        self.pages = Ghost(b);
        self.flip = Ghost(n as int);
        Ok(())
    }

    /// The blocks of `data` written after the last and flushed: out of the log's reach until then, and after. Returns the number of
    /// the last and what it is.
    #[verifier::spinoff_prover]
    fn lay<D: Disk>(&self, dev: &mut D, data: &[u8], gen: u32, Ghost(b): Ghost<Seq<Seq<u8>>>) -> (r: Result<(u64, Vec<u8>), IoError>)
        requires
            self.inv(old(dev)@),
            !old(dev)@.dead,
            b == self@ + chunks(data@),
            b.len() < blocks_of(self.part().n as int),
            b.len() > 0,
            gen == gen_of(b[0]),
            forall|i: int| self@.len() < i < blocks_of(self.part().n as int) ==> #[trigger] munset(self.part().on(old(dev)@).cur, i),
            forall|j: int| blocks_of(self.part().n as int) < j < self.part().n ==> self.part().on(old(dev)@).firm(j),
        ensures
            final(dev)@.dead == (r is Err),
            r is Err ==> old(dev)@.faulty,
            final(dev)@.faulty == old(dev)@.faulty,
            calls(old(dev)@, final(dev)@) <= chunks(data@).len() + 1,
            self.part().steps(old(dev)@, final(dev)@, |img: Image| yields(img, self@, b)),
            r matches Ok((at, last)) ==> {
                let m = self.part().on(final(dev)@);
                let y = block_of(place(b, self@.len() as int), page_at(b, self@.len() as int), true);
                &&& self.part().ready(final(dev)@)
                &&& at == b.len()
                &&& last@ == m.cur[at as int]
                &&& m.cur[self@.len() as int] == self.part().on(old(dev)@).cur[self@.len() as int]
                &&& joins(m, b, self@.len() as int, m.cur[self@.len() as int], y)
                &&& forall|j: int| blocks_of(self.part().n as int) <= j < self.part().n ==> m.solid(j)
            },
    {
        hide(body);
        hide(block_of);
        hide(place);
        hide(yields);
        hide(joins);
        hide(clean);
        hide(Media::some_image);
        let part = self.part;
        let ghost d0 = dev@;
        let ghost a = self.pages@;
        let ghost q = |img: Image| yields(img, a, b);
        proof {
            part.lemma_wf(d0);
            part.lemma_steps_refl(d0, q);
            lemma_layout(part.n as int);
        }
        let mut off: usize = 0;
        let mut at: u64 = self.n;
        let mut last: Vec<u8> = Vec::new();
        let ghost mut done: Seq<Seq<u8>> = Seq::empty();
        let mut more = true;
        assert(laid(part.on(dev@), a.len() as int, b, done, more)) by {
            reveal(laid);
        }
        assert(data@.skip(0) =~= data@);
        assert(done + chunks(data@) =~= chunks(data@));
        while more
            invariant
                d0 == old(dev)@,
                part == self.part(),
                part == self.part,
                3 <= part.n <= u32::MAX,
                a == self@,
                self.crc.inv(),
                part.ready(dev@),
                self.n < blocks_of(part.n as int),
                self.n > 0 ==> self.gen == gen_of(a[0]) && 0 <= self.flip@ < self.n,
                self.n == a.len(),
                self.pages@ == a,
                self.last@ == part.on(d0).cur[a.len() as int],
                dev@.faulty == d0.faulty,
                b == a + chunks(data@),
                b.len() < blocks_of(part.n as int),
                b.len() > 0,
                gen == gen_of(b[0]),
                q == (|img: Image| yields(img, a, b)),
                clean(part.on(dev@), a),
                part.on(dev@).cur[a.len() as int] == part.on(d0).cur[a.len() as int],
                part.steps(d0, dev@, q),
                calls(d0, dev@) == done.len(),
                forall|i: int| a.len() < i < blocks_of(part.n as int) ==> #[trigger] munset(part.on(dev@).cur, i),
                forall|j: int| blocks_of(part.n as int) < j < part.n ==> part.on(dev@).firm(j),
                done.len() <= chunks(data@).len(),
                off <= data@.len(),
                at == a.len() + done.len(),
                more ==> done + chunks(data@.skip(off as int)) == chunks(data@),
                !more ==> done == chunks(data@) && last@ == part.on(dev@).cur[at as int] && done.len() > 0,
                laid(part.on(dev@), a.len() as int, b, done, more),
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
                lemma_layout(part.n as int);
                part.lemma_wf(d1);
            }
            let num = place_exec(gen, at + 1, Ghost(b));
            let x = make_block(&self.crc, num, data, off, to, next);
            proof {
                lemma_write_wf(part.on(d1), at + 1, x@);
            }
            let r = part.write(dev, at + 1, x.as_slice());
            proof {
                Self::lemma_lay_step(part, d1, dev@, a, b, at + 1, x@);
                part.lemma_steps_trans(d0, d1, dev@, q);
            }
            if r.is_err() {
                return Err(IoError);
            }
            proof {
                done = done.push(p);
                lemma_laid(part.on(d1), a.len() as int, b, done0, p, next, x@);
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
            Self::lemma_lay_flushed(part, d2, dev@, a, b);
            part.lemma_steps_trans(d0, d2, dev@, q);
        }
        if r.is_err() {
            return Err(IoError);
        }
        proof {
            let n = a.len() as int;
            let y = block_of(place(b, n), page_at(b, n), true);
            assert(page_at(b, n).len() <= DATA) by {
                reveal(clean);
                if n > 0 {
                    assert(b[n - 1] == a[n - 1]);
                }
            }
            lemma_block_of(place(b, n), page_at(b, n), true);
            lemma_laid_joined(part.on(d2), a, done, b, y);
        }
        Ok((at, last))
    }

    /// The flush after them.
    proof fn lemma_lay_flushed(part: Part, d: DiskState, e: DiskState, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
        requires
            part.ready(d),
            3 <= part.n,
            part.moved(d, e),
            !e.dead ==> e.media.wf(),
            e.dead ==> part.on(e).may == part.on(d).may,
            !e.dead ==> part.on(e) == part.on(d).flushed(),
            clean(part.on(d), a),
        ensures
            part.steps(d, e, |img: Image| yields(img, a, b)),
    {
        hide(yields);
        hide(clean);
        let m = part.on(d);
        let q = |img: Image| yields(img, a, b);
        part.lemma_wf(d);
        assert forall|img: Image| #[trigger] part.on(e).crash_image(img) implies q(img) by {
            if !e.dead {
                lemma_flushed_image(m, img);
            }
            assert(m.crash_image(img));
            lemma_clean_both(m, a, b, img);
        }
        part.lemma_steps_one(d, e, q);
    }

    /// One block written after the last.
    proof fn lemma_lay_step(part: Part, d: DiskState, e: DiskState, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, at: int, x: Seq<u8>)
        requires
            part.ready(d),
            3 <= part.n,
            part.moved(d, e),
            !e.dead ==> e.media.wf(),
            part.on(e).may == part.on(d).write(at, x).may,
            !e.dead ==> part.on(e) == part.on(d).write(at, x),
            clean(part.on(d), a),
            a.len() < at < blocks_of(part.n as int),
            x.len() == BLOCK,
            forall|i: int| a.len() < i < blocks_of(part.n as int) ==> #[trigger] munset(part.on(d).cur, i),
            forall|j: int| blocks_of(part.n as int) < j < part.n ==> part.on(d).firm(j),
        ensures
            part.steps(d, e, |img: Image| yields(img, a, b)),
            !e.dead ==> {
                &&& clean(part.on(e), a)
                &&& forall|i: int| a.len() < i < blocks_of(part.n as int) ==> #[trigger] munset(part.on(e).cur, i)
                &&& forall|j: int| blocks_of(part.n as int) < j < part.n ==> part.on(e).firm(j)
            },
    {
        hide(yields);
        hide(clean);
        let m = part.on(d);
        let w = m.write(at, x);
        let q = |img: Image| yields(img, a, b);
        part.lemma_wf(d);
        lemma_layout(part.n as int);
        lemma_write_wf(m, at, x);
        lemma_clean_beyond(m, a, at, x);
        assert forall|i: int| a.len() < i < blocks_of(part.n as int) implies #[trigger] munset(w.cur, i) by {
            assert(munset(m.cur, i));
        }
        assert forall|j: int| blocks_of(part.n as int) < j < part.n implies w.firm(j) by {
            assert(m.firm(j));
        }
        assert forall|img: Image| #[trigger] part.on(e).crash_image(img) implies q(img) by {
            assert(w.crash_image(img));
            lemma_clean_both(w, a, b, img);
        }
        part.lemma_steps_one(d, e, q);
    }

    /// The flag that lets the blocks after the last in, and its mirror.
    #[verifier::spinoff_prover]
    fn enter<D: Disk>(&mut self, dev: &mut D, Ghost(b): Ghost<Seq<Seq<u8>>>) -> (r: Result<(), IoError>)
        requires
            !old(dev)@.dead,
            old(self).part().ready(old(dev)@),
            3 <= old(self).part().n <= u32::MAX,
            old(self).n == old(self)@.len() < b.len(),
            old(self)@ == b.take(old(self)@.len() as int),
            old(self).last@ == old(self).part().on(old(dev)@).cur[old(self).n as int],
            old(self).last@ == block_of(place(old(self)@, old(self).n as int), page_at(old(self)@, old(self).n as int), false),
            joins(
                old(self).part().on(old(dev)@),
                b,
                old(self).n as int,
                old(self).last@,
                block_of(place(b, old(self).n as int), page_at(b, old(self).n as int), true),
            ),
            forall|j: int|
                blocks_of(old(self).part().n as int) <= j < old(self).part().n ==> old(self).part().on(old(dev)@).solid(j),
        ensures
            final(dev)@.dead == (r is Err),
            r is Err ==> old(dev)@.faulty,
            calls(old(dev)@, final(dev)@) <= 3,
            final(self).part == old(self).part,
            final(self).crc == old(self).crc,
            final(self).n == old(self).n,
            final(self).gen == old(self).gen,
            final(self).pages == old(self).pages,
            final(self).flip == old(self).flip,
            old(self).part().steps(old(dev)@, final(dev)@, |img: Image| yields(img, old(self)@, b)),
            r is Ok ==> {
                let m = old(self).part().on(final(dev)@);
                &&& old(self).part().ready(final(dev)@)
                &&& clean(m, b)
                &&& mset(m.cur, old(self).n as int)
                &&& m.cur[b.len() as int] == old(self).part().on(old(dev)@).cur[b.len() as int]
            },
    {
        hide(body);
        hide(yields);
        hide(joins);
        hide(clean);
        hide(Media::some_image);
        let part = self.part;
        let ghost a = self.pages@;
        let ghost q = |img: Image| yields(img, a, b);
        // now the flag that lets them in, and its mirror
        let ghost d3 = dev@;
        let n = self.n;
        let ghost x = self.last@;
        let ghost y = block_of(place(b, n as int), page_at(b, n as int), true);
        proof {
            part.lemma_wf(d3);
            lemma_layout(part.n as int);
            joins_len(part.on(d3), b, n as int, x, y);
            assert(page_at(a, n as int) == page_at(b, n as int));
            assert(place(a, n as int) == place(b, n as int));
            lemma_block_of(place(a, n as int), page_at(a, n as int), false);
            lemma_block_of(place(b, n as int), page_at(b, n as int), true);
        }
        set_flag(&mut self.last, BODY, true);
        assert(self.last@ =~= y);
        proof {
            lemma_joins_write(part.on(d3), b, n as int, x, y);
            lemma_write_wf(part.on(d3), n as int, y);
        }
        let ghost w = part.on(d3).write(n as int, y);
        let r = part.write(dev, n, self.last.as_slice());
        proof {
            Self::lemma_join_step(part, d3, dev@, w, a, b, x, y);
        }
        if r.is_err() {
            return Err(IoError);
        }
        let ghost d4 = dev@;
        let mirror = make_mirror((n % 1360) as usize);
        let ghost l = mirror_at(part.n as int, n as int);
        proof {
            lemma_joins_write(w, b, n as int, x, y);
            lemma_write_wf(w, l, mirror@);
        }
        let ghost u = w.write(l, mirror@);
        let r = part.write(dev, mirror_exec(part.n, n), mirror.as_slice());
        proof {
            Self::lemma_join_step(part, d4, dev@, u, a, b, x, y);
            part.lemma_steps_trans(d3, d4, dev@, q);
        }
        if r.is_err() {
            return Err(IoError);
        }
        let ghost d5 = dev@;
        let r = part.flush(dev);
        proof {
            lemma_joins_flush(u, b, n as int, x, y);
            lemma_flushed(u);
            Self::lemma_join_step(part, d5, dev@, if r is Ok { u.flushed() } else { u }, a, b, x, y);
            part.lemma_steps_trans(d3, d5, dev@, q);
            lemma_entered(part.on(d3), b, n as int, x);
        }
        if r.is_err() {
            return Err(IoError);
        }
        Ok(())
    }

    /// One call while the flag and its mirror are written, after which a crash leaves an image of `m`.
    proof fn lemma_join_step(part: Part, d: DiskState, e: DiskState, m: Media, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, x: Seq<u8>, y: Seq<u8>)
        requires
            part.ready(d),
            part.moved(d, e),
            !e.dead ==> e.media.wf(),
            part.on(e).may == m.may,
            joins(m, b, a.len() as int, x, y),
            a == b.take(a.len() as int),
            has_page(place(b, a.len() as int), x, page_at(b, a.len() as int)),
            has_page(place(b, a.len() as int), y, page_at(b, a.len() as int)),
        ensures
            part.steps(d, e, |img: Image| yields(img, a, b)),
    {
        hide(yields);
        hide(joins);
        let q = |img: Image| yields(img, a, b);
        assert forall|img: Image| #[trigger] part.on(e).crash_image(img) implies q(img) by {
            assert(m.crash_image(img));
            lemma_joins(m, a, b, x, y, img);
        }
        part.lemma_steps_one(d, e, q);
    }
}

/// The generation the first page of `d` names.
fn gen_first(d: &[u8]) -> (g: u32)
    ensures
        g == gen_of(chunks(d@)[0]),
{
    let ghost p = chunks(d@)[0];
    proof {
        if d@.len() <= DATA {
            assert(p == d@);
        } else {
            assert(p =~= d@.take(DATA as int));
        }
        if d@.len() >= 8 {
            assert(p.subrange(4, 8) =~= d@.subrange(4, 8));
        }
    }
    gen_exec(d)
}

proof fn lemma_clean_both(m: Media, a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, img: Image)
    requires
        clean(m, a),
        m.crash_image(img),
    ensures
        yields(img, a, b),
{
    lemma_clean(m, a, img);
}

/// A block written after the log's last changes nothing.
proof fn lemma_clean_beyond(m: Media, a: Seq<Seq<u8>>, i: int, x: Seq<u8>)
    requires
        clean(m, a),
        a.len() < i < blocks_of(m.cur.len() as int),
        x.len() == BLOCK,
    ensures
        clean(m.write(i, x), a),
{
    hide(block_of);
    let w = m.write(i, x);
    let l = m.cur.len() as int;
    lemma_layout(l);
    lemma_write_wf(m, i, x);
    assert forall|j: int| 0 <= j <= a.len() implies #[trigger] w.cur[j] == block_of(place(a, j), page_at(a, j), j < a.len()) && w.solid(j) by {
        assert(m.cur[j] == block_of(place(a, j), page_at(a, j), j < a.len()));
        assert(m.solid(j));
    }
    assert(m.solid(blocks_of(l)));
    assert(w.solid(blocks_of(l)));
    if a.len() > 0 {
        assert forall|j: int| blocks_of(l) < j < l implies w.solid(j) by {
            assert(m.solid(j));
        }
        assert forall|j: int| a.len() <= j < blocks_of(l) implies #[trigger] munset(w.cur, j) by {
            assert(munset(m.cur, j));
        }
    } else {
        assert(munset(m.cur, 0));
        assert(munset(w.cur, 0));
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
