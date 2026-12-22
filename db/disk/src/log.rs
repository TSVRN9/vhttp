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
pub open spec fn body(p: Seq<u8>) -> Seq<u8> {
    seal(le32(p.len() as u32) + p + Seq::new((DATA - p.len()) as nat, |i: int| 0u8))
}

pub open spec fn block_of(p: Seq<u8>, next: bool) -> Seq<u8> {
    body(p) + Seq::new(12, |i: int| if next { 1u8 } else { 0u8 })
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
pub open spec fn has_page(x: Seq<u8>, p: Seq<u8>) -> bool {
    x.len() == BLOCK && p.len() <= DATA && x.take(BODY as int) == body(p)
}

/// Block `x` has some payload.
pub open spec fn valid(x: Seq<u8>) -> bool {
    exists|p: Seq<u8>| has_page(x, p)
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
    &&& forall|i: int| 0 <= i <= pages.len() ==> has_page(#[trigger] img[i], page_at(pages, i))
    &&& forall|i: int| 0 <= i < pages.len() ==> !unset(#[trigger] img[i])
    &&& !set(img[pages.len() as int])
}

/// Recovery succeeds whichever way it reads torn flags: block `t` ends the log for sure and every block up to it is valid.
pub open spec fn good_to(img: Image, t: int) -> bool {
    &&& 0 <= t < img.len()
    &&& unset(img[t])
    &&& has_page(img[0], magic())
    &&& forall|i: int| 0 <= i <= t ==> valid(#[trigger] img[i])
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
    let t = choose|t: int| good_to(img, t);
    let n = lemma_first_unset(img, t);
    let pages = Seq::new(n as nat, |i: int| choose|p: Seq<u8>| #[trigger] has_page(img[i + 1], p));
    assert forall|i: int| 0 <= i <= pages.len() implies has_page(#[trigger] img[i], page_at(pages, i)) by {
        assert(valid(img[i]));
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

/// Recovery of `img` succeeds and yields only what recovery of `base` can.
pub open spec fn refines(img: Image, base: Image) -> bool {
    &&& good(img)
    &&& forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) ==> holds(base, q)
}

/// What a crash during recovery of `m` leaves: what the first crash could have left, or what recovery reads the same way.
pub open spec fn reopens(m: Media) -> spec_fn(Image) -> bool {
    |img: Image| m.crash_image(img) || refines(img, m.cur)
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

proof fn lemma_body(p: Seq<u8>)
    requires
        p.len() <= DATA,
    ensures
        body(p).len() == BODY,
        is_sealed(body(p)),
        body(p).subrange(0, 4) == le32(p.len() as u32),
        body(p).subrange(4, 4 + p.len() as int) == p,
{
    let d = le32(p.len() as u32) + p + Seq::new((DATA - p.len()) as nat, |i: int| 0u8);
    lemma_seal_is_sealed(d);
    assert(body(p).subrange(0, 4) =~= le32(p.len() as u32));
    assert(body(p).subrange(4, 4 + p.len() as int) =~= p);
}

proof fn lemma_body_inj(p: Seq<u8>, q: Seq<u8>)
    requires
        p.len() <= DATA,
        q.len() <= DATA,
        body(p) == body(q),
    ensures
        p == q,
{
    lemma_body(p);
    lemma_body(q);
    lemma_le32_inj(p.len() as u32, q.len() as u32);
}

proof fn lemma_block_of(p: Seq<u8>, next: bool)
    requires
        p.len() <= DATA,
    ensures
        has_page(block_of(p, next), p),
        next ==> set(block_of(p, next)),
        !next ==> unset(block_of(p, next)),
        forall|i: int| BODY <= i < BLOCK ==> #[trigger] block_of(p, next)[i] == (if next { 1u8 } else { 0u8 }),
{
    lemma_body(p);
    assert(block_of(p, next).take(BODY as int) =~= body(p));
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
        assert(has_page(x, page_at(a, i + 1)));
        assert(has_page(x, page_at(b, i + 1)));
        lemma_body_inj(a[i], b[i]);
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
proof fn lemma_mix(x: Seq<u8>, y: Seq<u8>, z: Seq<u8>, p: Seq<u8>)
    requires
        has_page(x, p),
        has_page(y, p),
        z.len() == BLOCK,
        forall|i: int| 0 <= i < BLOCK ==> #[trigger] z[i] == x[i] || z[i] == y[i],
    ensures
        has_page(z, p),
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
    &&& forall|i: int| 0 <= i <= pages.len() ==> #[trigger] m.cur[i] == block_of(page_at(pages, i), i < pages.len())
}

/// The image has exactly this log: every flag of it whole.
proof fn lemma_exact(img: Image, pages: Seq<Seq<u8>>)
    requires
        pages.len() < img.len(),
        forall|i: int| 0 <= i < pages.len() ==> (#[trigger] pages[i]).len() <= DATA,
        forall|i: int| 0 <= i <= pages.len() ==> #[trigger] img[i] == block_of(page_at(pages, i), i < pages.len()),
    ensures
        holds(img, pages),
        good_to(img, pages.len() as int),
        yields(img, pages, pages),
        forall|i: int| 0 <= i < pages.len() ==> set(#[trigger] img[i]),
{
    assert forall|i: int| 0 <= i <= pages.len() implies has_page(#[trigger] img[i], page_at(pages, i)) && (i < pages.len()
        ==> set(img[i])) && (i == pages.len() ==> unset(img[i])) by {
        lemma_block_of(page_at(pages, i), i < pages.len());
    }
    assert(has_page(img[0], page_at(pages, 0)));
    assert forall|i: int| 0 <= i <= pages.len() implies valid(#[trigger] img[i]) by {
        assert(has_page(img[i], page_at(pages, i)));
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
    assert forall|i: int| 0 <= i <= pages.len() implies #[trigger] img[i] == block_of(page_at(pages, i), i < pages.len()) by {
        assert(m.solid(i));
        lemma_solid(m, i, img);
        assert(m.cur[i] == block_of(page_at(pages, i), i < pages.len()));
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
        forall|i: int| 0 <= i <= b.len() && i != a.len() ==> #[trigger] img[i] == block_of(page_at(b, i), i < b.len()),
        has_page(img[a.len() as int], page_at(b, a.len() as int)),
    ensures
        yields(img, a, b),
{
    let n = a.len() as int;
    assert forall|i: int| 0 <= i <= b.len() implies has_page(#[trigger] img[i], page_at(b, i)) && (i < b.len() && i != n
        ==> set(img[i])) && (i == b.len() ==> unset(img[i])) by {
        if i != n {
            lemma_block_of(page_at(b, i), i < b.len());
        }
    }
    assert(has_page(img[0], page_at(b, 0)));
    assert forall|i: int| 0 <= i <= b.len() implies valid(#[trigger] img[i]) by {
        assert(has_page(img[i], page_at(b, i)));
    }
    assert(good_to(img, b.len() as int));
    assert forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) implies q == a || q == b by {
        if q.len() < n {
            assert(set(img[q.len() as int]));
        } else if q.len() == n {
            assert forall|i: int| 0 <= i <= n implies has_page(#[trigger] img[i], page_at(a, i)) by {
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

/// `y`, a crash image of block `x` rewritten during recovery, can be read only in ways `x` can.
pub open spec fn block_refines(y: Seq<u8>, x: Seq<u8>) -> bool {
    &&& y.len() == x.len() == BLOCK
    &&& y.take(BODY as int) == x.take(BODY as int)
    &&& unset(x) ==> unset(y)
    &&& set(x) ==> set(y)
}

proof fn lemma_refines(img: Image, base: Image)
    requires
        good(base),
        img.len() == base.len(),
        forall|i: int| 0 <= i < img.len() ==> block_refines(#[trigger] img[i], base[i]),
    ensures
        refines(img, base),
{
    let t = choose|t: int| good_to(base, t);
    assert(block_refines(img[0], base[0]));
    assert(block_refines(img[t], base[t]));
    assert forall|i: int| 0 <= i <= t implies valid(#[trigger] img[i]) by {
        assert(block_refines(img[i], base[i]));
        assert(valid(base[i]));
        let p = choose|p: Seq<u8>| has_page(base[i], p);
        assert(has_page(img[i], p));
    }
    assert(good_to(img, t));
    assert forall|q: Seq<Seq<u8>>| #[trigger] holds(img, q) implies holds(base, q) by {
        assert forall|i: int| 0 <= i <= q.len() implies has_page(#[trigger] base[i], page_at(q, i)) && (i < q.len() ==>
            !unset(base[i])) by {
            assert(block_refines(img[i], base[i]));
            assert(has_page(img[i], page_at(q, i)));
        }
        assert(block_refines(img[q.len() as int], base[q.len() as int]));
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
fn make_block(crc: &Crc, d: &[u8], from: usize, to: usize, next: bool) -> (r: Vec<u8>)
    requires
        crc.inv(),
        from <= to <= d@.len(),
        to - from <= DATA,
    ensures
        r@ == block_of(d@.subrange(from as int, to as int), next),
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
    crc.seal(&mut x);
    proof {
        lemma_body(p);
        assert(x@ == body(p));
    }
    set_flag(&mut x, BODY, next);
    assert(x@ =~= block_of(p, next));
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

/// What a read of block `x` tells: the payload and a way to read its flag, `None` if damaged.
fn parse(crc: &Crc, got: &[u8], Ghost(x): Ghost<Seq<u8>>) -> (r: Option<(Vec<u8>, bool)>)
    requires
        crc.inv(),
        x.len() == BLOCK,
        near(x, got@),
    ensures
        r matches Some((p, next)) ==> {
            &&& p@.len() <= DATA
            &&& valid(x) || got@ == x ==> has_page(x, p@)
            &&& next ==> !unset(x)
            &&& !next ==> !set(x)
        },
        r is None ==> got@ != x || !valid(x),
{
    let ghost k = choose|k: int| #[trigger] near_at(x, got@, k);
    let sealed = crc.check(got, BODY);
    let ghost g = got@.take(BODY as int);
    let ghost y = x.take(BODY as int);
    proof {
        if valid(x) {
            let q = choose|q: Seq<u8>| has_page(x, q);
            lemma_body(q);
            if sealed {
                assert forall|i: int| 0 <= i < y.len() && !(k <= i < k + 4) implies #[trigger] g[i] == y[i] by {
                    assert(got@[i] == x[i]);
                }
                lemma_burst(y, g, k);
            }
        }
    }
    if !sealed {
        return None;
    }
    let n = read_le32(got, 0) as usize;
    proof {
        if valid(x) {
            let q = choose|q: Seq<u8>| has_page(x, q);
            assert(got@.subrange(0, 4) =~= g.subrange(0, 4));
            lemma_body(q);
            lemma_le32_inj(n as u32, q.len() as u32);
            assert(got@.subrange(4, 4 + n as int) =~= g.subrange(4, 4 + n as int));
        }
    }
    if n > DATA {
        return None;
    }
    if !padded(got, n) {
        proof {
            if valid(x) {
                let q = choose|q: Seq<u8>| q.len() == n && has_page(x, q);
                assert forall|m: int| 4 + n <= m < BODY - 4 implies got@[m] == 0 by {
                    assert(body(q)[m] == 0);
                    assert(g[m] == got@[m]);
                }
            }
        }
        return None;
    }
    proof {
        let q = got@.subrange(4, 4 + n as int);
        let d = le32(n as u32) + q + Seq::new((DATA - n) as nat, |i: int| 0u8);
        assert(got@.subrange(0, 4) =~= g.subrange(0, 4));
        assert forall|m: int| 0 <= m < 4080 implies g[m] == d[m] by {
            if m < 4 {
                assert(got@.subrange(0, 4)[m] == g[m]);
            }
        }
        assert(g.take(BODY - 4) =~= d);
        assert(g == body(q));
    }
    Some((payload(got, n), flag_of(got, Ghost(x))))
}

/// State of recovery about to look at block `i`: earlier blocks are being rewritten as read, the rest is untouched.
spec fn scanning(m: Media, base: Image, i: int) -> bool {
    &&& m.wf()
    &&& m.cur.len() == base.len()
    &&& forall|j: int| i <= j < base.len() ==> m.solid(j) && #[trigger] m.cur[j] == base[j]
    &&& forall|j: int, y: Seq<u8>|
        0 <= j < i && #[trigger] block_image(m.may[j], y) ==> block_refines(y, base[j])
}

proof fn lemma_scanning(m: Media, base: Image, i: int, img: Image)
    requires
        scanning(m, base, i),
        good(base),
        m.crash_image(img),
    ensures
        refines(img, base),
{
    assert forall|j: int| 0 <= j < img.len() implies block_refines(#[trigger] img[j], base[j]) by {
        assert(block_image(m.may[j], img[j]));
        if j >= i {
            assert(m.cur[j] == base[j]);
            lemma_solid(m, j, img);
        }
    }
    lemma_refines(img, base);
}

proof fn lemma_scan_write(m: Media, base: Image, i: int, p: Seq<u8>, next: bool)
    requires
        scanning(m, base, i),
        0 <= i < base.len(),
        has_page(base[i], p),
        next ==> !unset(base[i]),
        !next ==> !set(base[i]),
    ensures
        scanning(m.write(i, block_of(p, next)), base, i + 1),
{
    let d = block_of(p, next);
    let w = m.write(i, d);
    lemma_block_of(p, next);
    lemma_write_wf(m, i, d);
    assert(m.cur[i] == base[i]);
    assert forall|j: int| i + 1 <= j < base.len() implies w.solid(j) && #[trigger] w.cur[j] == base[j] by {
        assert(m.cur[j] == base[j]);
        assert(m.solid(j));
    }
    assert forall|j: int, y: Seq<u8>| 0 <= j < i + 1 && #[trigger] block_image(w.may[j], y) implies block_refines(y, base[j]) by {
        if j == i {
            assert forall|k: int| 0 <= k < BLOCK implies #[trigger] y[k] == base[i][k] || y[k] == d[k] by {
                assert(w.may[i][k].contains(y[k]));
                assert(m.may[i][k] == set![m.cur[i][k]]);
            }
            lemma_mix(base[i], d, y, p);
            assert(d[4084] == d[4088] == d[4092]);
        } else {
            assert(block_image(m.may[j], y));
        }
    }
}

/// The first `i` blocks of `base` read as going on, with these pages.
spec fn scanned(base: Image, pages: Seq<Seq<u8>>, i: int) -> bool {
    forall|j: int| 0 <= j < i ==> has_page(#[trigger] base[j], page_at(pages, j)) && !unset(base[j])
}

/// The first `i` blocks were written back with these pages and whole flags.
spec fn rewritten(m: Media, pages: Seq<Seq<u8>>, i: int) -> bool {
    &&& forall|j: int| 0 <= j < pages.len() ==> (#[trigger] pages[j]).len() <= DATA
    &&& forall|j: int| 0 <= j < i ==> #[trigger] m.cur[j] == block_of(page_at(pages, j), true)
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
        rewritten(m, pages, i),
        0 <= i < m.cur.len(),
        grown(pages, pages1, i, p),
    ensures
        rewritten(m.write(i, block_of(p, true)), pages1, i + 1),
{
    let w = m.write(i, block_of(p, true));
    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] w.cur[j] == block_of(page_at(pages1, j), true) by {
        if j < i {
            assert(m.cur[j] == block_of(page_at(pages, j), true));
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
        clean(m.write(i, block_of(p, false)).flushed(), pages1),
{
    let w = m.write(i, block_of(p, false));
    lemma_block_of(p, false);
    lemma_write_wf(m, i, block_of(p, false));
    lemma_flushed(w);
    assert forall|j: int| 0 <= j <= pages1.len() implies #[trigger] w.flushed().cur[j] == block_of(
        page_at(pages1, j),
        j < pages1.len(),
    ) by {
        if j < i {
            assert(m.cur[j] == block_of(page_at(pages, j), true));
        }
    }
}

proof fn lemma_scanned_next(base: Image, pages: Seq<Seq<u8>>, pages1: Seq<Seq<u8>>, i: int, p: Seq<u8>)
    requires
        scanned(base, pages, i),
        0 <= i < base.len(),
        grown(pages, pages1, i, p),
        has_page(base[i], p),
        !unset(base[i]),
    ensures
        scanned(base, pages1, i + 1),
{
    assert forall|j: int| 0 <= j < i + 1 implies has_page(#[trigger] base[j], page_at(pages1, j)) && !unset(base[j]) by {
        if j < i {
            assert(has_page(base[j], page_at(pages, j)));
        }
    }
}

proof fn lemma_scanned_last(base: Image, pages: Seq<Seq<u8>>, pages1: Seq<Seq<u8>>, i: int, p: Seq<u8>)
    requires
        scanned(base, pages, i),
        0 <= i < base.len(),
        grown(pages, pages1, i, p),
        has_page(base[i], p),
        !set(base[i]),
    ensures
        holds(base, pages1),
{
    assert forall|j: int| 0 <= j <= pages1.len() implies has_page(#[trigger] base[j], page_at(pages1, j)) by {
        if j < i {
            assert(has_page(base[j], page_at(pages, j)));
        }
    }
}

/// Recovery's step at block `i`: reads it, decides its flag and writes it back whole.
fn visit<D: Disk>(part: Part, dev: &mut D, crc: &Crc, head: &Vec<u8>, i: u64, Ghost(m0): Ghost<Media>) -> (r: Result<
    (Vec<u8>, bool, Vec<u8>),
    LogError,
>)
    requires
        crc.inv(),
        head@ == magic(),
        part.ready(old(dev)@),
        i < part.n,
        part.n == m0.cur.len(),
        good(m0.cur) ==> scanning(part.on(old(dev)@), m0.cur, i as int) && (forall|j: int|
            0 <= j < i ==> !unset(#[trigger] m0.cur[j])),
    ensures
        part.steps(old(dev)@, final(dev)@, any()),
        good(m0.cur) ==> part.steps(old(dev)@, final(dev)@, reopens(m0)),
        r matches Ok((p, next, x)) ==> {
            &&& p@.len() <= DATA
            &&& i == 0 ==> p@ == magic()
            &&& x@ == block_of(p@, next)
            &&& part.ready(final(dev)@)
            &&& final(dev)@.faulty == old(dev)@.faulty
            &&& part.on(final(dev)@) == part.on(old(dev)@).write(i as int, x@)
            &&& !old(dev)@.faulty ==> {
                let was = part.on(old(dev)@).cur[i as int];
                has_page(was, p@) && (next ==> !unset(was)) && (!next ==> !set(was))
            }
            &&& good(m0.cur) ==> {
                &&& scanning(part.on(final(dev)@), m0.cur, i + 1)
                &&& has_page(m0.cur[i as int], p@)
                &&& next ==> !unset(m0.cur[i as int])
                &&& !next ==> !set(m0.cur[i as int])
            }
        },
        r matches Err(LogError::Io) ==> old(dev)@.faulty,
        r matches Err(LogError::Corrupt) ==> old(dev)@.faulty || !good(m0.cur),
{
    let ghost d1 = dev@;
    let ghost base = m0.cur;
    let ghost q = reopens(m0);
    let ghost x = part.on(dev@).cur[i as int];
    proof {
        part.lemma_wf(d1);
        part.lemma_steps_refl(d1, q);
        part.lemma_steps_refl(d1, any());
        assert(x.len() == BLOCK);
        if good(base) {
            let t = choose|t: int| good_to(base, t);
            if t < i {
                assert(!unset(base[t]));
            }
            assert(x == base[i as int]);
            assert(valid(base[i as int]));
        }
    }
    let got = match part.read(dev, i) {
        Ok(g) => g,
        Err(_) => return Err(LogError::Io),
    };
    let (p, next) = match parse(crc, got.as_slice(), Ghost(x)) {
        Some(v) => v,
        None => return Err(LogError::Corrupt),
    };
    if i == 0 && !same(p.as_slice(), head.as_slice()) {
        proof {
            if good(base) {
                lemma_body_inj(p@, magic());
            }
        }
        return Err(LogError::Corrupt);
    }
    let last = make_block(crc, p.as_slice(), 0, p.len(), next);
    assert(p@.subrange(0, p@.len() as int) =~= p@);
    let r = part.write(dev, i, last.as_slice());
    proof {
        let w = part.on(d1).write(i as int, last@);
        lemma_write_wf(part.on(d1), i as int, last@);
        part.lemma_steps_one(d1, dev@, any());
        if good(base) {
            lemma_scan_write(part.on(d1), base, i as int, p@, next);
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                assert(w.crash_image(img));
                lemma_scanning(w, base, i + 1, img);
            }
            part.lemma_steps_one(d1, dev@, q);
        }
    }
    if r.is_err() {
        return Err(LogError::Io);
    }
    Ok((p, next, last))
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
        let last = make_block(&crc, head.as_slice(), 0, 8, false);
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
            good(part.on(old(dev)@).cur) ==> part.steps(old(dev)@, final(dev)@, reopens(part.on(old(dev)@))),
            r matches Ok((l, ps)) ==> {
                &&& l.inv(final(dev)@)
                &&& !final(dev)@.dead
                &&& l.part() == part
                &&& l@ == ps@.map_values(|v: Vec<u8>| v@)
                &&& good(part.on(old(dev)@).cur) ==> holds(part.on(old(dev)@).cur, l@)
                &&& final(dev)@.faulty == old(dev)@.faulty
                &&& !old(dev)@.faulty ==> holds(part.on(old(dev)@).cur, l@)
            },
            r matches Err(LogError::Io) ==> old(dev)@.faulty,
            r matches Err(LogError::Corrupt) ==> old(dev)@.faulty || !good(part.on(old(dev)@).cur),
    {
        let ghost d0 = dev@;
        let ghost m0 = part.on(d0);
        let ghost base = m0.cur;
        let ghost q = reopens(m0);
        let r = part.flush(dev);
        proof {
            part.lemma_wf(d0);
            assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                if r is Ok {
                    lemma_flushed_image(m0, img);
                    lemma_cur_image(m0);
                }
            }
            part.lemma_steps_one(d0, dev@, q);
            part.lemma_steps_one(d0, dev@, any());
            lemma_flushed(m0);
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
        proof {
            lemma_rewritten_none(part.on(dev@), pages);
        }
        while i < blocks
            invariant
                crc.inv(),
                part.ready(dev@),
                part.n == blocks == base.len(),
                dev@.faulty == d0.faulty,
                d0 == old(dev)@,
                m0 == part.on(d0),
                base == m0.cur,
                head@ == magic(),
                part.steps(d0, dev@, any()),
                good(base) ==> part.steps(d0, dev@, q),
                q == reopens(m0),
                good(base) ==> scanning(part.on(dev@), base, i as int) && scanned(base, pages, i as int),
                !d0.faulty ==> scanned(base, pages, i as int),
                forall|j: int| i <= j < base.len() ==> #[trigger] part.on(dev@).cur[j] == base[j],
                pages.len() == (if i == 0 { 0 } else { i - 1 }),
                pages == out@.map_values(|v: Vec<u8>| v@),
                i <= blocks,
                rewritten(part.on(dev@), pages, i as int),
            decreases blocks - i,
        {
            let ghost d1 = dev@;
            let ghost pages0 = pages;
            let (p, next, last) = match visit(part, dev, &crc, &head, i, Ghost(m0)) {
                Ok(v) => v,
                Err(e) => {
                    proof {
                        part.lemma_steps_trans(d0, d1, dev@, any());
                        if good(base) {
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
                if good(base) {
                    part.lemma_steps_trans(d0, d1, dev@, q);
                }
                assert(page_at(pages, i as int) == pv);
            }
            if !next {
                let ghost d2 = dev@;
                let r = part.flush(dev);
                proof {
                    part.lemma_wf(d1);
                    part.lemma_wf(d2);
                    lemma_rewritten_last(part.on(d1), pages0, pages, i as int, pv);
                    lemma_flushed(part.on(d2));
                    part.lemma_steps_one(d2, dev@, any());
                    part.lemma_steps_trans(d0, d2, dev@, any());
                    if good(base) {
                        assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies q(img) by {
                            if r is Ok {
                                lemma_flushed_image(part.on(d2), img);
                                lemma_cur_image(part.on(d2));
                            }
                            assert(part.on(d2).crash_image(img));
                            lemma_scanning(part.on(d2), base, i + 1, img);
                        }
                        part.lemma_steps_one(d2, dev@, q);
                        part.lemma_steps_trans(d0, d2, dev@, q);
                    }
                    if good(base) || !d0.faulty {
                        lemma_scanned_last(base, pages0, pages, i as int, pv);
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
                if good(base) || !d0.faulty {
                    lemma_scanned_next(base, pages0, pages, i as int, pv);
                }
            }
            i += 1;
        }
        proof {
            if good(base) {
                let t = choose|t: int| good_to(base, t);
                assert(!unset(base[t]));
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
                    done[j],
                    more || j + 1 < done.len(),
                ),
            decreases data@.len() - off, (if more { 1int } else { 0 }),
        {
            let ghost d1 = dev@;
            let ghost done0 = done;
            let ghost rest = data@.skip(off as int);
            let next = data.len() - off > DATA;
            let to = if next { off + DATA } else { data.len() };
            let ghost p = data@.subrange(off as int, to as int);
            let x = make_block(&self.crc, data, off, to, next);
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
                lemma_write_wf(part.on(d1), at + 1, x@);
            }
            let r = part.write(dev, at + 1, x.as_slice());
            proof {
                let w = part.on(d1).write(at + 1, x@);
                assert(clean(w, a)) by {
                    assert forall|i: int| 0 <= i <= a.len() implies #[trigger] w.cur[i] == block_of(page_at(a, i), i < a.len()) by {
                        assert(part.on(d1).cur[i] == block_of(page_at(a, i), i < a.len()));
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
                    done[j],
                    next || j + 1 < done.len(),
                ) by {
                    if j < done0.len() {
                        assert(part.on(d1).cur[a.len() + 1 + j] == block_of(done0[j], true));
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
                    lemma_cur_image(part.on(d2));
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
            assert(part.on(d3).cur[n as int] == block_of(pn, false));
            lemma_block_of(pn, false);
            assert(self.last@ =~= block_of(pn, true));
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
                    lemma_cur_image(part.on(d4));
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
        let x = make_block(&self.crc, head.as_slice(), 0, 8, false);
        let ghost w = part.on(d0).write(0, x@);
        let r = part.write(dev, 0, x.as_slice());
        proof {
            lemma_write_wf(part.on(d0), 0, x@);
            assert(b.take(0) =~= a);
            assert(part.on(d0).solid(0));
            assert forall|i: int| 0 <= i <= b.len() implies part.on(d0).solid(i) && (i != 0 ==> #[trigger] part.on(d0).cur[i]
                == block_of(page_at(b, i), i < b.len())) by {}
            assert(part.on(d0).cur[0] == block_of(magic(), 0 < b.len()));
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
                    lemma_cur_image(part.on(d1));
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
        forall|j: int| 0 <= j < done.len() ==> #[trigger] m.cur[a.len() + 1 + j] == block_of(done[j], j + 1 < done.len()),
    ensures
        a == b.take(a.len() as int),
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).len() <= DATA,
        forall|i: int| 0 <= i <= b.len() && i != a.len() ==> #[trigger] m.cur[i] == block_of(page_at(b, i), i < b.len()),
        page_at(b, a.len() as int) == page_at(a, a.len() as int),
        clean(m.flushed().write(a.len() as int, block_of(page_at(b, a.len() as int), true)).flushed(), b),
{
    let n = a.len() as int;
    assert(b.take(n) =~= a);
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]).len() <= DATA by {
        if i < n {
            assert(b[i] == a[i]);
        } else {
            assert(b[i] == done[i - n]);
        }
    }
    assert forall|i: int| 0 <= i <= b.len() && i != n implies #[trigger] m.cur[i] == block_of(page_at(b, i), i < b.len()) by {
        if i < n {
            assert(m.cur[i] == block_of(page_at(a, i), i < a.len()));
        } else {
            assert(m.cur[a.len() + 1 + (i - n - 1)] == block_of(done[i - n - 1], i - n < done.len()));
        }
    }
    let d = block_of(page_at(b, n), true);
    lemma_block_of(page_at(a, n), true);
    lemma_flushed(m);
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
        forall|i: int| 0 <= i <= b.len() && i != n ==> #[trigger] m.cur[i] == block_of(page_at(b, i), i < b.len()),
        m.cur[n] == block_of(page_at(b, n), !to),
    ensures
        forall|img: Image| #[trigger] m.write(n, block_of(page_at(b, n), to)).crash_image(img) ==> yields(img, a, b),
{
    let pn = page_at(b, n);
    let d = block_of(pn, to);
    let w = m.write(n, d);
    lemma_block_of(pn, to);
    lemma_block_of(pn, !to);
    lemma_write_wf(m, n, d);
    assert forall|img: Image| #[trigger] w.crash_image(img) implies yields(img, a, b) by {
        assert forall|i: int| 0 <= i <= b.len() && i != n implies #[trigger] img[i] == block_of(page_at(b, i), i < b.len()) by {
            assert(m.solid(i));
            assert(w.solid(i));
            lemma_solid(w, i, img);
            assert(m.cur[i] == block_of(page_at(b, i), i < b.len()));
        }
        assert(block_image(w.may[n], img[n]));
        assert(m.solid(n));
        assert forall|k: int| 0 <= k < BLOCK implies #[trigger] img[n][k] == m.cur[n][k] || img[n][k] == d[k] by {
            assert(w.may[n][k].contains(img[n][k]));
            assert(m.may[n][k] == set![m.cur[n][k]]);
        }
        lemma_mix(m.cur[n], d, img[n], pn);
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
