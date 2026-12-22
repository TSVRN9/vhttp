//! What the log's records mean: each is a list of entries, a page number and the page's new contents or what makes them of those the log has
//! for it already (`patch`), and the pages of the database are those of the page file with every entry of every record done over in order.
//! What is done over never comes from the page file: a page is whole in the log the first time after a checkpoint, since a crash
//! in the next one can leave it torn in the file.
use crate::patch::*;
use db_disk::crc::*;
#[allow(unused_imports)]
use db_disk::page::PAGE;
#[allow(unused_imports)]
use db_disk::wal::Records;
use vstd::prelude::*;

verus! {

/// The database's pages; `None`: nothing valid was ever stored there.
pub type Pgs = Seq<Option<Seq<u8>>>;

/// Bytes before what an entry says: the page number, low word first, and the length of what follows.
pub const HEAD: usize = 12;

/// Bytes of an entry with a whole page, the most one has.
pub const ENTRY: usize = 4104;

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

/// Bytes of the first entry.
pub open spec fn ent_len(e: Seq<u8>) -> int {
    HEAD + word(e.subrange(8, 12)) as int
}

/// The first entry of `r` is all there.
pub open spec fn starts(r: Seq<u8>) -> bool {
    r.len() >= HEAD && r.len() >= ent_len(r)
}

/// The page that `x` leaves where `was` was: `x` itself if it is one, else what it makes of `was`. With nothing there, or if it makes no page,
/// it changes nothing.
pub open spec fn becomes(was: Option<Seq<u8>>, x: Seq<u8>) -> Option<Seq<u8>> {
    if x.len() == PAGE {
        Some(x)
    } else if was is Some && patched(was->0, x).len() == PAGE {
        Some(patched(was->0, x))
    } else {
        was
    }
}

/// What the first entry of `r` leaves on page `b` where `was` was.
pub open spec fn ent_on(r: Seq<u8>, b: int, was: Option<Seq<u8>>) -> Option<Seq<u8>> {
    if ent_id(r) == b {
        becomes(was, r.subrange(HEAD as int, ent_len(r)))
    } else {
        was
    }
}

/// What record `r` leaves on page `b` where `was` was, entry by entry. Bytes that make no whole entry mean nothing.
pub open spec fn rec_on(r: Seq<u8>, b: int, was: Option<Seq<u8>>) -> Option<Seq<u8>>
    decreases r.len(),
{
    if starts(r) {
        rec_on(r.skip(ent_len(r)), b, ent_on(r, b, was))
    } else {
        was
    }
}

/// What the records leave on page `b`, if they say.
pub open spec fn top(rs: Records, b: int) -> Option<Seq<u8>>
    decreases rs.len(),
{
    if rs.len() == 0 {
        None
    } else {
        rec_on(rs.last(), b, top(rs.drop_last(), b))
    }
}

/// `r` has whole entries only.
pub open spec fn ents(r: Seq<u8>) -> bool
    decreases r.len(),
{
    r.len() == 0 || starts(r) && ents(r.skip(ent_len(r)))
}

/// What is there stays, or another page comes in its place.
pub proof fn lemma_rec_some(r: Seq<u8>, b: int, was: Option<Seq<u8>>)
    ensures
        was is Some ==> rec_on(r, b, was) is Some,
    decreases r.len(),
{
    if starts(r) {
        lemma_rec_some(r.skip(ent_len(r)), b, ent_on(r, b, was));
    }
}

/// One record after the other in one.
proof fn lemma_rec_more(r: Seq<u8>, e: Seq<u8>, b: int, was: Option<Seq<u8>>)
    requires
        ents(r),
    ensures
        rec_on(r + e, b, was) == rec_on(e, b, rec_on(r, b, was)),
        ents(e) ==> ents(r + e),
    decreases r.len(),
{
    let x = r + e;
    if r.len() == 0 {
        assert(x =~= e);
    } else {
        let n = ent_len(r);
        assert(x.subrange(0, 4) =~= r.subrange(0, 4));
        assert(x.subrange(4, 8) =~= r.subrange(4, 8));
        assert(x.subrange(8, 12) =~= r.subrange(8, 12));
        assert(x.subrange(HEAD as int, n) =~= r.subrange(HEAD as int, n));
        assert(x.skip(n) =~= r.skip(n) + e);
        lemma_rec_more(r.skip(n), e, b, ent_on(r, b, was));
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

pub open spec fn entry(id: u64, x: Seq<u8>) -> Seq<u8> {
    le32((id % 0x1_0000_0000) as u32) + le32((id / 0x1_0000_0000) as u32) + le32(x.len() as u32) + x
}

pub proof fn lemma_entry(id: u64, x: Seq<u8>)
    requires
        x.len() <= PAGE,
    ensures
        entry(id, x).len() == HEAD + x.len(),
        ents(entry(id, x)),
        forall|b: int, was: Option<Seq<u8>>| #[trigger] rec_on(entry(id, x), b, was) == if b == id {
            becomes(was, x)
        } else {
            was
        },
{
    let e = entry(id, x);
    let (lo, hi) = ((id % 0x1_0000_0000) as u32, (id / 0x1_0000_0000) as u32);
    assert(e.subrange(0, 4) =~= le32(lo));
    assert(e.subrange(4, 8) =~= le32(hi));
    assert(e.subrange(8, 12) =~= le32(x.len() as u32));
    lemma_word(lo);
    lemma_word(hi);
    lemma_word(x.len() as u32);
    assert(e.subrange(HEAD as int, ent_len(e)) =~= x);
    assert(e.skip(ent_len(e)).len() == 0);
    reveal_with_fuel(rec_on, 2);
    reveal_with_fuel(ents, 2);
}

pub proof fn lemma_top_push(rs: Records, r: Seq<u8>, b: int)
    ensures
        top(rs.push(r), b) == rec_on(r, b, top(rs, b)),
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

/// Appends the entry for page `id` that says `x`.
fn push_entry(r: &mut Vec<u8>, id: u64, x: &Vec<u8>)
    requires
        ents(old(r)@),
        x@.len() <= PAGE,
    ensures
        ents(final(r)@),
        final(r)@.len() == old(r)@.len() + HEAD + x@.len(),
        forall|b: int, was: Option<Seq<u8>>| #[trigger] rec_on(final(r)@, b, was) == if b == id {
            becomes(rec_on(old(r)@, b, was), x@)
        } else {
            rec_on(old(r)@, b, was)
        },
{
    let ghost r0 = r@;
    push_le32(r, (id % 0x1_0000_0000) as u32);
    push_le32(r, (id / 0x1_0000_0000) as u32);
    push_le32(r, x.len() as u32);
    r.extend_from_slice(x.as_slice());
    proof {
        let e = entry(id, x@);
        assert(r@ =~= r0 + e);
        lemma_entry(id, x@);
        assert forall|b: int, was: Option<Seq<u8>>| #[trigger] rec_on(r@, b, was) == if b == id {
            becomes(rec_on(r0, b, was), x@)
        } else {
            rec_on(r0, b, was)
        } by {
            lemma_rec_more(r0, e, b, was);
        }
        lemma_rec_more(r0, e, 0, None);
    }
}

/// Appends an entry that leaves `d` on page `id`, where the log has `was`: what changed, if that is shorter.
pub fn push_page(r: &mut Vec<u8>, id: u64, d: &Vec<u8>, was: Option<&Vec<u8>>)
    requires
        ents(old(r)@),
        d@.len() == PAGE,
        was matches Some(w) ==> w@.len() == PAGE,
    ensures
        ents(final(r)@),
        old(r)@.len() <= final(r)@.len() <= old(r)@.len() + ENTRY,
        was is None ==> final(r)@.len() == old(r)@.len() + ENTRY,
        forall|b: int, x: Option<Seq<u8>>| b != id ==> #[trigger] rec_on(final(r)@, b, x) == rec_on(old(r)@, b, x),
        forall|x: Option<Seq<u8>>| (was matches Some(w) ==> rec_on(old(r)@, id as int, x) == Some(w@)) ==> #[trigger] rec_on(
            final(r)@,
            id as int,
            x,
        ) == Some(d@),
{
    if let Some(w) = was {
        if let Some(p) = diff(w, d) {
            push_entry(r, id, &p);
            return;
        }
    }
    push_entry(r, id, d);
}

} // verus!
