//! What the log's records mean: each is a list of entries, a page number and the page's new contents, and the pages of the
//! database are those of the page file with every entry of every record done over in order.
use db_disk::crc::*;
#[allow(unused_imports)]
use db_disk::page::PAGE;
#[cfg(verus_only)]
use db_disk::wal::encode;
#[allow(unused_imports)]
use db_disk::wal::Records;
use vstd::prelude::*;

verus! {

/// The database's pages; `None`: nothing valid was ever stored there.
pub type Pgs = Seq<Option<Seq<u8>>>;

/// Bytes of an entry: the page number, low word first, and the page.
pub const ENTRY: usize = 4100;

pub open spec fn word(b: Seq<u8>) -> u32 {
    choose|w: u32| le32(w) == b
}

pub open spec fn num(lo: u32, hi: u32) -> u64 {
    (lo as int + 0x1_0000_0000 * hi as int) as u64
}

/// The page number an entry starts with.
pub open spec fn ent_id(e: Seq<u8>) -> u64 {
    num(word(e.subrange(0, 4)), word(e.subrange(4, 8)))
}

pub open spec fn ent_page(e: Seq<u8>) -> Seq<u8> {
    e.subrange(8, ENTRY as int)
}

/// What record `r` leaves on page `b`, if it says; the last entry for `b` wins. Bytes that make no whole entry mean
/// nothing.
pub open spec fn rec_top(r: Seq<u8>, b: int) -> Option<Seq<u8>>
    decreases r.len(),
{
    if r.len() < ENTRY {
        None
    } else {
        match rec_top(r.skip(ENTRY as int), b) {
            Some(d) => Some(d),
            None => if ent_id(r) == b {
                Some(ent_page(r))
            } else {
                None
            },
        }
    }
}

/// What the records leave on page `b`, if they say.
pub open spec fn top(rs: Records, b: int) -> Option<Seq<u8>>
    decreases rs.len(),
{
    if rs.len() == 0 {
        None
    } else {
        match rec_top(rs.last(), b) {
            Some(d) => Some(d),
            None => top(rs.drop_last(), b),
        }
    }
}

pub open spec fn or(a: Option<Seq<u8>>, b: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match a {
        Some(d) => Some(d),
        None => b,
    }
}

pub open spec fn redo(s: Pgs, rs: Records) -> Pgs {
    Seq::new(s.len(), |b: int| or(top(rs, b), s[b]))
}

pub proof fn lemma_word(w: u32)
    ensures
        word(le32(w)) == w,
{
    let v = word(le32(w));
    assert(le32(v) == le32(w));
    lemma_le32_inj(v, w);
}

pub open spec fn entry(id: u64, d: Seq<u8>) -> Seq<u8> {
    le32((id % 0x1_0000_0000) as u32) + le32((id / 0x1_0000_0000) as u32) + d
}

pub proof fn lemma_entry(id: u64, d: Seq<u8>)
    requires
        d.len() == PAGE,
    ensures
        entry(id, d).len() == ENTRY,
        ent_id(entry(id, d)) == id,
        ent_page(entry(id, d)) == d,
{
    let e = entry(id, d);
    let (lo, hi) = ((id % 0x1_0000_0000) as u32, (id / 0x1_0000_0000) as u32);
    assert(e.subrange(0, 4) =~= le32(lo));
    assert(e.subrange(4, 8) =~= le32(hi));
    assert(ent_page(e) =~= d);
    lemma_word(lo);
    lemma_word(hi);
}

/// An entry added to a record overrides what came before.
pub proof fn lemma_rec_push(r: Seq<u8>, id: u64, d: Seq<u8>, b: int)
    requires
        r.len() % ENTRY as nat == 0,
        d.len() == PAGE,
    ensures
        rec_top(r + entry(id, d), b) == if b == id {
            Some(d)
        } else {
            rec_top(r, b)
        },
    decreases r.len(),
{
    lemma_entry(id, d);
    let x = r + entry(id, d);
    if r.len() < ENTRY {
        assert(r.len() == 0) by (nonlinear_arith)
            requires
                r.len() % 4100 == 0,
                r.len() < 4100,
        ;
        assert(x =~= entry(id, d));
        assert(x.skip(ENTRY as int).len() == 0);
        reveal_with_fuel(rec_top, 2);
    } else {
        assert(x.skip(ENTRY as int) =~= r.skip(ENTRY as int) + entry(id, d));
        assert((r.len() - 4100) % 4100 == 0) by (nonlinear_arith)
            requires
                r.len() % 4100 == 0,
        ;
        lemma_rec_push(r.skip(ENTRY as int), id, d, b);
        assert(x.subrange(0, 4) =~= r.subrange(0, 4));
        assert(x.subrange(4, 8) =~= r.subrange(4, 8));
        assert(ent_page(x) =~= ent_page(r));
    }
}

pub proof fn lemma_top_push(rs: Records, r: Seq<u8>, b: int)
    ensures
        top(rs.push(r), b) == or(rec_top(r, b), top(rs, b)),
{
    assert(rs.push(r).drop_last() =~= rs);
}

/// Pages the records cover may hold anything.
pub proof fn lemma_redo_covered(s: Pgs, t: Pgs, rs: Records)
    requires
        s.len() == t.len(),
        forall|b: int| 0 <= b < s.len() && top(rs, b) is None ==> #[trigger] t[b] == s[b],
    ensures
        redo(t, rs) == redo(s, rs),
{
    assert forall|b: int| 0 <= b < s.len() implies redo(t, rs)[b] == redo(s, rs)[b] by {
        if top(rs, b) is None {
            assert(t[b] == s[b]);
        }
    }
    assert(redo(t, rs) =~= redo(s, rs));
}

// --- how many pages the records cover ---

/// How many numbers below `n` satisfy `f`.
pub open spec fn many(f: spec_fn(int) -> bool, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        many(f, (n - 1) as nat) + if f(n - 1) { 1nat } else { 0 }
    }
}

pub proof fn lemma_many_le(f: spec_fn(int) -> bool, n: nat, m: nat)
    requires
        n <= m,
    ensures
        many(f, n) <= many(f, m),
    decreases m,
{
    if n < m {
        lemma_many_le(f, n, (m - 1) as nat);
    }
}

proof fn lemma_many_or(h: spec_fn(int) -> bool, f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, n: nat)
    requires
        forall|b: int| 0 <= b < n && #[trigger] h(b) ==> f(b) || g(b),
    ensures
        many(h, n) <= many(f, n) + many(g, n),
    decreases n,
{
    if n > 0 {
        lemma_many_or(h, f, g, (n - 1) as nat);
    }
}

proof fn lemma_many_one(f: spec_fn(int) -> bool, k: int, n: nat)
    requires
        forall|b: int| #[trigger] f(b) ==> b == k,
    ensures
        many(f, n) <= if k < n { 1nat } else { 0 },
    decreases n,
{
    if n > 0 {
        lemma_many_one(f, k, (n - 1) as nat);
    }
}

/// The pages record `r` covers.
spec fn in_rec(r: Seq<u8>) -> spec_fn(int) -> bool {
    |b: int| rec_top(r, b) is Some
}

/// The pages the records cover.
pub open spec fn covered(rs: Records) -> spec_fn(int) -> bool {
    |b: int| top(rs, b) is Some
}

proof fn lemma_in_rec(r: Seq<u8>, n: nat)
    ensures
        many(in_rec(r), n) * ENTRY <= r.len(),
    decreases r.len(),
{
    if r.len() < ENTRY {
        lemma_many_none(in_rec(r), n);
    } else {
        let t = r.skip(ENTRY as int);
        lemma_in_rec(t, n);
        let one = |b: int| ent_id(r) == b;
        lemma_many_one(one, ent_id(r) as int, n);
        lemma_many_or(in_rec(r), in_rec(t), one, n);
    }
}

proof fn lemma_many_none(f: spec_fn(int) -> bool, n: nat)
    requires
        forall|b: int| !#[trigger] f(b),
    ensures
        many(f, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_many_none(f, (n - 1) as nat);
    }
}

/// Each page covered takes an entry in the log.
pub proof fn lemma_covered_len(rs: Records, n: nat)
    ensures
        many(covered(rs), n) * ENTRY <= encode(rs).len(),
    decreases rs.len(),
{
    if rs.len() == 0 {
        lemma_many_none(covered(rs), n);
    } else {
        lemma_covered_len(rs.drop_last(), n);
        lemma_in_rec(rs.last(), n);
        lemma_many_or(covered(rs), covered(rs.drop_last()), in_rec(rs.last()), n);
    }
}

/// Appends the entry for page `id`.
pub fn push_entry(r: &mut Vec<u8>, id: u64, d: &Vec<u8>)
    requires
        old(r)@.len() % ENTRY as nat == 0,
        d@.len() == PAGE,
    ensures
        final(r)@ == old(r)@ + entry(id, d@),
        final(r)@.len() == old(r)@.len() + ENTRY,
        final(r)@.len() % ENTRY as nat == 0,
        forall|b: int| #[trigger] rec_top(final(r)@, b) == if b == id {
            Some(d@)
        } else {
            rec_top(old(r)@, b)
        },
{
    let ghost r0 = r@;
    push_le32(r, (id % 0x1_0000_0000) as u32);
    push_le32(r, (id / 0x1_0000_0000) as u32);
    let ghost r1 = r@;
    r.extend_from_slice(d.as_slice());
    proof {
        assert(r@ =~= r0 + entry(id, d@));
        lemma_entry(id, d@);
        assert((r0.len() + 4100) % 4100 == 0) by (nonlinear_arith)
            requires
                r0.len() % 4100 == 0,
        ;
        assert forall|b: int| #[trigger] rec_top(r@, b) == if b == id {
            Some(d@)
        } else {
            rec_top(r0, b)
        } by {
            lemma_rec_push(r0, id, d@, b);
        }
    }
}

} // verus!
