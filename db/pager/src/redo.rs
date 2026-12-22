//! What the log's records mean: each is a list of entries, a page number and the page's new contents, and the pages of the
//! database are those of the page file with every entry of every record done over in order.
use db_disk::crc::*;
#[allow(unused_imports)]
use db_disk::page::PAGE;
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

// --- the pages that count ---

/// The high-water mark page 0 names (bytes 8 to 16; see `pager`): pages from there on were never used, so what lies in them, or
/// that a crash left them undecided, means nothing. Page 0 always counts.
pub open spec fn mark(s: Pgs) -> int {
    if s.len() > 0 && s[0] is Some && s[0]->0.len() == PAGE {
        let n = num(word(s[0]->0.subrange(8, 12)), word(s[0]->0.subrange(12, 16)));
        if n == 0 {
            1
        } else {
            n as int
        }
    } else {
        1
    }
}

/// `s` without the pages that do not count.
pub open spec fn trim(s: Pgs) -> Pgs {
    Seq::new(
        s.len(),
        |b: int|
            if b < mark(s) {
                s[b]
            } else {
                None
            },
    )
}

/// Every page that counts holds something.
pub open spec fn whole(s: Pgs) -> bool {
    forall|b: int| 0 <= b < s.len() && b < mark(s) ==> #[trigger] s[b] is Some
}

pub proof fn lemma_mark(s: Pgs, d: Seq<u8>, x: u64)
    requires
        s.len() > 0,
        s[0] == Some(d),
        d.len() == PAGE,
        d.subrange(8, 16) == le32((x % 0x1_0000_0000) as u32) + le32((x / 0x1_0000_0000) as u32),
    ensures
        x > 0 ==> mark(s) == x,
{
    let (lo, hi) = ((x % 0x1_0000_0000) as u32, (x / 0x1_0000_0000) as u32);
    let e = d.subrange(8, 16);
    assert(d.subrange(8, 12) =~= e.subrange(0, 4));
    assert(d.subrange(12, 16) =~= e.subrange(4, 8));
    assert(e.subrange(0, 4) =~= le32(lo));
    assert(e.subrange(4, 8) =~= le32(hi));
    lemma_word(lo);
    lemma_word(hi);
}

pub proof fn lemma_trim(s: Pgs)
    ensures
        trim(s).len() == s.len(),
        mark(trim(s)) == mark(s),
        trim(trim(s)) == trim(s),
        whole(trim(s)) == whole(s),
{
    let t = trim(s);
    assert(s.len() > 0 ==> t[0] == s[0]);
    assert(trim(t) =~= t);
    assert forall|b: int| 0 <= b < s.len() && b < mark(s) implies t[b] == s[b] by {}
    if whole(t) {
        assert forall|b: int| 0 <= b < s.len() && b < mark(s) implies #[trigger] s[b] is Some by {
            assert(t[b] is Some);
        }
    }
}

/// Only the pages that count make a difference.
pub proof fn lemma_trim_same(s: Pgs, t: Pgs)
    requires
        s.len() == t.len(),
        forall|b: int| 0 <= b < s.len() && b < mark(s) ==> #[trigger] t[b] == s[b],
    ensures
        trim(t) == trim(s),
{
    if s.len() > 0 {
        assert(t[0] == s[0]);
    }
    assert(trim(t) =~= trim(s));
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
