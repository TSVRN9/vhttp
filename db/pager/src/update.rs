//! The tables in memory, reads through them, and the writes of a checkpoint. Of the tables of pages only some are in memory; those
//! above them all are, 4 KB for 2 GB of pages.
use crate::cache::*;
use crate::duo::*;
use crate::redo::*;
use crate::table::*;
use crate::tree::*;
use crate::fmt::copy;
use db_disk::crc::*;
use db_disk::disk::*;
use db_disk::page::*;
use dbspec::seams::{Damage, Harm, Place};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// --- pages seen through the tables ---

/// The first `n` pages in the blocks `v`.
pub open spec fn through(m: Maps, v: PagesView, n: int) -> PagesView {
    PagesView {
        pages: m.data(v.pages, n, n),
        settled: Seq::new(n as nat, |p: int| m.page_ver(p) == 0 || v.settled[page_block(p)]),
        gives: Seq::new(n as nat, |p: int| seen(v.gives[page_block(p)], m.page_ver(p), m.tail(p))),
    }
}

/// What reads of a block can give, as a page.
pub open spec fn seen(g: ISet<Option<Seq<u8>>>, e: u32, tail: u32) -> ISet<Option<Seq<u8>>> {
    ISet::new(|o: Option<Seq<u8>>| exists|y: Option<Seq<u8>>| #[trigger] g.contains(y) && page_in(y, e, tail) == o)
}

/// The tables are in the file, durable.
pub open spec fn rests(m: Maps, v: PagesView, n: int) -> bool {
    &&& 0 <= n <= page_count(v.pages.len() as int)
    &&& v.settled.len() == v.pages.len()
    &&& v.gives.len() == v.pages.len()
    &&& m.held(v.pages, n)
    &&& forall|b: int| #[trigger] m.uses(n, b) ==> v.settled[b]
}

/// What a page is written as.
pub open spec fn stamped_page(d: Seq<u8>, e: u32) -> Seq<u8> {
    with_word(d, 1022, e)
}

pub proof fn lemma_page_back(d: Seq<u8>, e: u32)
    requires
        d.len() == PAGE,
        e != 0,
    ensures
        page_in(Some(stamped_page(d, e)), e, word_at(d, 1022)) == Some(d),
{
    lemma_with_word(d, 1022, e);
    let x = stamped_page(d, e);
    assert(x.take(4088) =~= d.take(4088));
    let t = d.subrange(4088, 4092);
    lemma_le32_of(t);
    assert(d.take(4088) + le32(word_at(d, 1022)) =~= d);
}

/// Any 4 bytes are a number's.
pub proof fn lemma_le32_of(t: Seq<u8>)
    requires
        t.len() == 4,
    ensures
        le32(num4(t)) == t,
{
    let (a, b, c, e) = (t[0] as u32, t[1] as u32, t[2] as u32, t[3] as u32);
    let r = a | (b << 8) | (c << 16) | (e << 24);
    assert(r as u8 == a as u8 && (r >> 8) as u8 == b as u8 && (r >> 16) as u8 == c as u8 && (r >> 24) as u8 == e as u8)
        by (bit_vector)
        requires
            r == a | (b << 8) | (c << 16) | (e << 24),
            a < 256,
            b < 256,
            c < 256,
            e < 256,
    ;
    assert(le32(r) =~= t);
}

// --- words, in code ---

pub fn get_word(d: &Vec<u8>, i: usize) -> (r: u32)
    requires
        d@.len() == PAGE,
        i < 1023,
    ensures
        r == word_at(d@, i as int),
{
    let r = read_le32(d.as_slice(), 4 * i);
    proof {
        lemma_word_at(d@, i as int, r);
    }
    r
}

pub fn set_word(d: &mut Vec<u8>, i: usize, w: u32)
    requires
        old(d)@.len() == PAGE,
        i < 1023,
    ensures
        final(d)@ == with_word(old(d)@, i as int, w),
        final(d)@.len() == PAGE,
{
    let ghost d0 = d@;
    let mut b: Vec<u8> = Vec::with_capacity(4);
    push_le32(&mut b, w);
    assert(b@ =~= le32(w));
    let j = 4 * i;
    d.set(j, b[0]);
    d.set(j + 1, b[1]);
    d.set(j + 2, b[2]);
    d.set(j + 3, b[3]);
    assert(d@ =~= with_word(d0, i as int, w));
}

/// An empty table.
pub fn blank_exec() -> (r: Vec<u8>)
    ensures
        r@ == blank(),
{
    let mut d: Vec<u8> = Vec::with_capacity(PAGE);
    crate::fmt::fill(&mut d);
    assert(d@ =~= blank());
    d
}

pub fn page_block_exec(p: u64) -> (r: u64)
    requires
        p < MOST,
    ensures
        r == page_block(p as int),
{
    p / LOW * GROUP + 4 + p % LOW
}

pub fn low_block_exec(t: u64, e: u32) -> (r: u64)
    requires
        t <= MOST,
    ensures
        r == low_block(t as int, e as int),
{
    t * GROUP + (e % 2) as u64
}

pub fn mid_block_exec(s: u64, e: u32) -> (r: u64)
    requires
        s <= 1020,
    ensures
        r == mid_block(s as int, e as int),
{
    s * 522_240 + 2 + (e % 2) as u64
}

pub fn page_count_exec(f: u64) -> (r: u64)
    ensures
        r == page_count(f as int),
{
    let c = f / GROUP * LOW + if f % GROUP > 4 {
        f % GROUP - 4
    } else {
        0
    };
    if c < MOST {
        c
    } else {
        MOST
    }
}

/// The version a table gets in generation `g`, in the block its version `e` is not in.
pub open spec fn after(e: u32, g: u32) -> int {
    2 * g + 1 - e % 2
}

fn after_exec(e: u32, g: u32) -> (r: u32)
    requires
        1 <= g <= 0x7fff_ffff,
    ensures
        r == after(e, g),
        r != 0,
        r % 2 != e % 2,
{
    2 * g + (1 - e % 2)
}

// --- the tables in memory ---

pub struct Tree {
    /// Pages.
    pub n: u64,
    pub top: Vec<u8>,
    pub mids: Vec<Vec<u8>>,
    pub lows: Ghost<Seq<Seq<u8>>>,
    /// Some of `lows`.
    pub cache: Cache,
}

pub open spec fn bytes_of(v: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    v.map_values(|x: Vec<u8>| x@)
}

pub open spec fn clean_lows(lows: Seq<Seq<u8>>, faulty: bool) -> Clean {
    Clean { pages: lows.map_values(|x: Seq<u8>| Some(x)), faulty }
}

impl Tree {
    pub open spec fn maps(&self) -> Maps {
        Maps { top: self.top@, mids: bytes_of(self.mids@), lows: self.lows@ }
    }

    pub open spec fn inv(&self, v: PagesView, faulty: bool) -> bool {
        &&& self.n == page_count(v.pages.len() as int)
        &&& rests(self.maps(), v, self.n as int)
        &&& self.cache.clean() == clean_lows(self.lows@, faulty)
    }

    /// The table of group `t`.
    pub fn low<D: Disk>(&self, duo: &Duo<D>, t: u64) -> (r: Result<Arc<Vec<u8>>, PageError>)
        requires
            duo.inv(),
            !duo.dead(),
            self.inv(duo.file(), duo.faulty()),
            t < low_count(self.n as int),
        ensures
            r matches Ok(c) ==> c@ == self.lows@[t as int] && c@.len() == PAGE,
            r is Err ==> duo.faulty(),
    {
        let ghost m = self.maps();
        let ghost v = duo.file();
        proof {
            duo.lemma_quiet();
            lemma_inside(v.pages.len() as int, self.n as int);
            assert(is_at(v.pages, low_block(t as int, m.low_ver(t as int) as int), m.low_ver(t as int), m.lows[t as int]));
        }
        let s = (t / MID) as usize;
        assert(is_at(v.pages, mid_block(s as int, m.mid_ver(s as int) as int), m.mid_ver(s as int), m.mids[s as int]));
        assert(m.mids[s as int] == self.mids@[s as int]@);
        let e = get_word(&self.mids[s], (t % MID) as usize);
        if e == 0 {
            return Ok(Arc::new(blank_exec()));
        }
        if let Some(c) = self.cache.get(t) {
            return Ok(c);
        }
        let b = low_block_exec(t, e);
        let c = duo.read(b)?;
        // an old block here would vouch for old pages; an open of a known file does not look at the tables
        if get_word(&c, 1022) != e {
            return Err(PageError::Corrupt);
        }
        let c = Arc::new(c);
        self.cache.take(t, c.clone());
        Ok(c)
    }

    /// Reads the table of group `t` from the device, whatever is in the cache, and compares its version. `Ok`: it is the one that counts, as
    /// it should be, or no page of it was ever written.
    pub fn probe<D: Disk>(&self, duo: &Duo<D>, t: u64) -> (r: Result<(), PageError>)
        requires
            duo.inv(),
            !duo.dead(),
            self.inv(duo.file(), duo.faulty()),
            t < low_count(self.n as int),
        ensures
            r is Err ==> duo.faulty(),
    {
        let ghost m = self.maps();
        let ghost v = duo.file();
        proof {
            duo.lemma_quiet();
            lemma_inside(v.pages.len() as int, self.n as int);
            assert(is_at(v.pages, low_block(t as int, m.low_ver(t as int) as int), m.low_ver(t as int), m.lows[t as int]));
        }
        let s = (t / MID) as usize;
        assert(is_at(v.pages, mid_block(s as int, m.mid_ver(s as int) as int), m.mid_ver(s as int), m.mids[s as int]));
        assert(m.mids[s as int] == self.mids@[s as int]@);
        let e = get_word(&self.mids[s], (t % MID) as usize);
        if e == 0 {
            return Ok(());
        }
        let c = duo.read(low_block_exec(t, e))?;
        if get_word(&c, 1022) != e {
            return Err(PageError::Corrupt);
        }
        Ok(())
    }

    /// Page `p`.
    pub fn read<D: Disk>(&self, duo: &Duo<D>, p: u64) -> (r: Result<Vec<u8>, Damage>)
        requires
            duo.inv(),
            !duo.dead(),
            self.inv(duo.file(), duo.faulty()),
            p < self.n,
        ensures
            ({
                let v = through(self.maps(), duo.file(), self.n as int);
                &&& r matches Ok(d) ==> d@.len() == PAGE && (v.pages[p as int] matches Some(x) ==> d@ == x)
                &&& r matches Ok(d) ==> duo.faulty() || v.gives[p as int].contains(Some(d@))
                &&& r is Err ==> duo.faulty() || v.pages[p as int] is None
                &&& r is Err ==> duo.faulty() || v.gives[p as int].contains(None)
            }),
            r matches Err(e) ==> e.place.is_of(p),
    {
        let ghost m = self.maps();
        let ghost v = duo.file();
        proof {
            duo.lemma_quiet();
            lemma_inside(v.pages.len() as int, self.n as int);
            assert(p as int / 508 < low_count(self.n as int));
        }
        let c = match self.low(duo, p / LOW) {
            Ok(c) => c,
            Err(e) => return Err(Damage { place: Place::Table(p / LOW * LOW), kind: harm(e) }),
        };
        let j = (p % LOW) as usize;
        let e = get_word(&c, j);
        let w = get_word(&c, 508 + j);
        let b = page_block_exec(p);
        let ghost i = page_block(p as int);
        let ghost g = v.gives[i];
        proof {
            assert(0 <= page_block(p as int) < v.pages.len());
            assert(g.contains(v.pages[i]));
        }
        if e == 0 {
            assert(page_in(v.pages[i], e, w) is None);
            return Err(Damage { place: Place::Page(p), kind: Harm::Wrong });
        }
        let mut d = match duo.read(b) {
            Ok(d) => d,
            Err(x) => {
                assert(g.contains(None) ==> page_in(None, e, w) is None);
                return Err(Damage { place: Place::Page(p), kind: harm(x) });
            },
        };
        let ghost y = d@;
        if get_word(&d, 1022) != e {
            assert(page_in(Some(y), e, w) is None);
            return Err(Damage { place: Place::Page(p), kind: Harm::Wrong });
        }
        set_word(&mut d, 1022, w);
        proof {
            assert(d@ =~= y.take(4088) + le32(w));
            assert(page_in(Some(y), e, w) == Some(d@));
        }
        Ok(d)
    }
}

// --- a checkpoint ---

/// `v1` has the blocks of `v0` where `w` does not say otherwise.
pub open spec fn but(v0: PagesView, v1: PagesView, w: spec_fn(int) -> bool) -> bool {
    &&& v1.pages.len() == v0.pages.len()
    &&& v1.gives.len() == v0.gives.len()
    &&& v1.settled.len() == v0.settled.len()
    &&& forall|b: int|
        0 <= b < v0.pages.len() && !#[trigger] w(b) ==> v1.pages[b] == v0.pages[b] && v1.gives[b] == v0.gives[b] && (v0.settled[b]
            && v0.pages[b] is Some ==> v1.settled[b])
}

/// A block in use holds a table.
pub proof fn lemma_used_some(m: Maps, r: Pgs, n: int, b: int)
    requires
        m.held(r, n),
        m.uses(n, b),
        0 <= n <= page_count(r.len() as int),
    ensures
        r[b] is Some,
        0 <= b < r.len(),
{
    lemma_inside(r.len() as int, n);
    if exists|s: int| 0 <= s < mid_count(n) && m.mid_ver(s) != 0 && b == #[trigger] mid_block(s, m.mid_ver(s) as int) {
        let s = choose|s: int| 0 <= s < mid_count(n) && m.mid_ver(s) != 0 && b == #[trigger] mid_block(s, m.mid_ver(s) as int);
        assert(is_at(r, b, m.mid_ver(s), m.mids[s]));
    } else {
        let t = choose|t: int| 0 <= t < low_count(n) && m.low_ver(t) != 0 && b == #[trigger] low_block(t, m.low_ver(t) as int);
        assert(is_at(r, b, m.low_ver(t), m.lows[t]));
    }
}

/// The tables stay where they are if only blocks they do not use change.
pub proof fn lemma_rests(m: Maps, v0: PagesView, v1: PagesView, n: int, w: spec_fn(int) -> bool)
    requires
        rests(m, v0, n),
        but(v0, v1, w),
        forall|b: int| #[trigger] w(b) ==> !m.uses(n, b),
    ensures
        rests(m, v1, n),
{
    lemma_inside(v0.pages.len() as int, n);
    let (r, q) = (v0.pages, v1.pages);
    assert forall|b: int| #[trigger] m.uses(n, b) implies v1.settled[b] && v1.pages[b] == v0.pages[b] by {
        assert(!w(b));
        assert(v0.settled[b]);
        lemma_used_some(m, r, n, b);
    }
    assert forall|s: int| 0 <= s < mid_count(n) implies is_at(q, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), #[trigger] m.mids[s]) by {
        assert(is_at(r, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), m.mids[s]));
        if m.mid_ver(s) != 0 {
            assert(m.uses(n, mid_block(s, m.mid_ver(s) as int)));
        }
    }
    assert forall|t: int| 0 <= t < low_count(n) implies is_at(q, low_block(t, m.low_ver(t) as int), m.low_ver(t), #[trigger] m.lows[t]) by {
        assert(is_at(r, low_block(t, m.low_ver(t) as int), m.low_ver(t), m.lows[t]));
        if m.low_ver(t) != 0 {
            assert(m.uses(n, low_block(t, m.low_ver(t) as int)));
        }
    }
}


/// Blocks that are written before a new root counts: those of the pages `over`, and those of tables where the root does not look.
pub open spec fn spare(m: Maps, n: int, over: Map<u64, Seq<u8>>) -> spec_fn(int) -> bool {
    |b: int| (exists|p: u64| #[trigger] over.contains_key(p) && b == page_block(p as int)) || b % 512 < 4 && !m.uses(n, b)
}

/// `q` says nothing of those, for tables of `n` pages where the root has `n0`.
pub open spec fn open_to(q: spec_fn(Image) -> bool, base: int, m: Maps, n0: int, n: int, over: Map<u64, Seq<u8>>) -> bool {
    &&& forall|p: u64| #[trigger] over.contains_key(p) ==> blind(q, base + page_block(p as int))
    &&& forall|t: int, e: int| 0 <= t < low_count(n) && 0 <= e && !m.uses(n0, #[trigger] low_block(t, e)) ==> blind(q, base + low_block(t, e))
    &&& forall|s: int, e: int| 0 <= s < mid_count(n) && 0 <= e && !m.uses(n0, #[trigger] mid_block(s, e)) ==> blind(q, base + mid_block(s, e))
}

/// Everything a crash could leave since `d0` satisfies `q`, and only blocks of the file were written since `o`.
pub open spec fn along<D: Disk>(o: Duo<D>, duo: Duo<D>, d0: DiskState, q: spec_fn(Image) -> bool) -> bool {
    &&& duo.inv()
    &&& duo.kept(o)
    &&& steps(d0, duo.dev(), q)
    &&& all_sat(duo.dev().media, q)
}

/// Only block `z` changed.
pub open spec fn sole(v0: PagesView, v1: PagesView, z: int) -> bool {
    &&& lens(v1, v0.pages.len())
    &&& lens(v0, v0.pages.len())
    &&& forall|b: int| 0 <= b < v0.pages.len() && b != z ==> #[trigger] v1.pages[b] == v0.pages[b]
    &&& forall|b: int| 0 <= b < v0.pages.len() && b != z ==> #[trigger] v1.gives[b] == v0.gives[b]
    &&& forall|b: int| 0 <= b < v0.pages.len() && b != z && v0.settled[b] ==> #[trigger] v1.settled[b]
}

/// The file is full size and what a call needs of it is known.
pub open spec fn lens(v: PagesView, c: nat) -> bool {
    v.pages.len() == c && v.settled.len() == c && v.gives.len() == c
}

pub proof fn lemma_but_trans(a: PagesView, b: PagesView, c: PagesView, w: spec_fn(int) -> bool)
    requires
        but(a, b, w),
        but(b, c, w),
    ensures
        but(a, c, w),
{
    assert forall|x: int| 0 <= x < a.pages.len() && !#[trigger] w(x) implies c.pages[x] == a.pages[x] && c.gives[x] == a.gives[x] && (
    a.settled[x] && a.pages[x] is Some ==> c.settled[x]) by {
        assert(b.pages[x] == a.pages[x]);
    }
}

/// The block for the next version of a table is not in use.
pub proof fn lemma_next_block(m: Maps, n: int, t: int, s: int, g: u32)
    requires
        0 <= n,
        0 <= t,
        0 <= s,
        1 <= g <= 0x7fff_ffff,
    ensures
        ({
            let e = if t < low_count(n) { m.low_ver(t) } else { 0 };
            !m.uses(n, low_block(t, after(e, g)))
        }),
        ({
            let e = if s < mid_count(n) { m.mid_ver(s) } else { 0 };
            !m.uses(n, mid_block(s, after(e, g)))
        }),
{
}

pub proof fn lemma_page_free(m: Maps, n: int, p: int)
    requires
        0 <= n,
        0 <= p,
    ensures
        !m.uses(n, page_block(p)),
{
}

// --- the tables of pages ---

/// While tables of pages are written: `nl` are they, `vl` their versions, and `dm` the tables that name those, where they differ from
/// those of `b`.
pub open spec fn drafted(b: Maps, n: int, r: Pgs, vl: Seq<u32>, nl: Seq<Seq<u8>>, dm: Map<u64, Seq<u8>>) -> bool {
    &&& vl.len() == low_count(n)
    &&& nl.len() == low_count(n)
    &&& paged(dm, mid_count(n) as nat)
    &&& forall|t: int| 0 <= t < low_count(n) ==> is_at(r, low_block(t, vl[t] as int), vl[t], #[trigger] nl[t])
    &&& forall|t: int| 0 <= t < low_count(n) ==> #[trigger] vl[t] == drafted_ver(b, dm, t)
}

pub open spec fn drafted_ver(b: Maps, dm: Map<u64, Seq<u8>>, t: int) -> u32 {
    if dm.contains_key((t / 1020) as u64) {
        word_at(dm[(t / 1020) as u64], t % 1020)
    } else {
        b.low_ver(t)
    }
}

/// Tables of the right size.
pub open spec fn sized(b: Maps, n: int) -> bool {
    &&& 0 <= n <= MOST
    &&& b.top.len() == PAGE
    &&& b.mids.len() == mid_count(n)
    &&& forall|s: int| 0 <= s < mid_count(n) ==> (#[trigger] b.mids[s]).len() == PAGE
}

/// Writes table `t`, whose version was `e`.
fn put_low<D: Disk>(
    duo: &mut Duo<D>,
    b: &Tree,
    t: u64,
    c: Vec<u8>,
    e: u32,
    g: u32,
    dm: &mut Table,
    Ghost(vl): Ghost<Seq<u32>>,
    Ghost(nl): Ghost<Seq<Seq<u8>>>,
    Ghost(d0): Ghost<DiskState>,
    Ghost(q): Ghost<spec_fn(Image) -> bool>,
) -> (r: Result<(), IoError>)
    requires
        !old(duo).dead(),
        along(*old(duo), *old(duo), d0, q),
        sized(b.maps(), b.n as int),
        b.n <= page_count(old(duo).count() as int),
        t < low_count(b.n as int),
        c@.len() == PAGE,
        1 <= g <= 0x7fff_ffff,
        blind(q, 1 + old(duo).n() + low_block(t as int, after(e, g))),
        old(dm).inv(),
        old(dm)@.len() < usize::MAX,
        drafted(b.maps(), b.n as int, old(duo).file().pages, vl, nl, old(dm)@),
        b.mids@.len() == mid_count(b.n as int),
    ensures
        along(*old(duo), *final(duo), d0, q),
        final(duo).dead() == (r is Err),
        r is Err ==> old(duo).faulty(),
        calls(old(duo).dev(), final(duo).dev()) == 1,
        r is Ok ==> {
            let x = after(e, g) as u32;
            &&& final(dm).inv()
            &&& final(dm)@.len() <= old(dm)@.len() + 1
            &&& forall|k: u64| #[trigger] old(dm)@.contains_key(k) ==> final(dm)@.contains_key(k)
            &&& drafted(
                b.maps(),
                b.n as int,
                final(duo).file().pages,
                vl.update(t as int, x),
                nl.update(t as int, with_word(c@, 1022, x)),
                final(dm)@,
            )
            &&& sole(old(duo).file(), final(duo).file(), low_block(t as int, x as int))
        },
{
    let ghost n = b.n as int;
    let ghost v0 = duo.file();
    let ghost m0 = dm@;
    proof {
        duo.lemma_quiet();
        lemma_inside(duo.count() as int, n);
    }
    let x = after_exec(e, g);
    let mut c = c;
    let ghost c0 = c@;
    set_word(&mut c, 1022, x);
    proof {
        lemma_with_word(c0, 1022, x);
    }
    let ghost c1 = c@;
    let ghost bl = low_block(t as int, x as int);
    let k = low_block_exec(t, x);
    assert(0 <= bl < duo.count());
    let r = duo.write_sat(k, c, Ghost(d0), Ghost(q));
    r?;
    proof {
        duo.lemma_quiet();
    }
    let s = t / MID;
    let j = (t % MID) as usize;
    let mut d = match dm.get(s) {
        Some(d) => copy(d),
        None => copy(&b.mids[s as usize]),
    };
    let ghost d1 = d@;
    proof {
        assert(b.maps().mids[s as int] == b.mids@[s as int]@);
        lemma_with_word(d1, j as int, x);
    }
    set_word(&mut d, j, x);
    dm.set(s, d);
    proof {
        let r1 = duo.file().pages;
        let (v2, n2) = (vl.update(t as int, x), nl.update(t as int, c1));
        assert forall|u: int| 0 <= u < low_count(n) implies is_at(r1, low_block(u, v2[u] as int), v2[u], #[trigger] n2[u]) by {
            if u != t {
                assert(is_at(v0.pages, low_block(u, vl[u] as int), vl[u], nl[u]));
                lemma_apart(0, 0, u, t as int, 0, 0, vl[u] as int, x as int);
            }
        }
        assert forall|u: int| 0 <= u < low_count(n) implies #[trigger] v2[u] == drafted_ver(b.maps(), dm@, u) by {
            assert(vl[u] == drafted_ver(b.maps(), m0, u));
            if u != t && u / 1020 == s {
                assert(u % 1020 != t % 1020);
            }
        }
    }
    Ok(())
}

// --- the tables of those ---

/// What the tables become.
pub struct Draft {
    pub top: Vec<u8>,
    /// Those that change.
    pub mids: Vec<(u64, Vec<u8>)>,
    pub m: Ghost<Maps>,
}

impl Draft {
    /// They are `b` but for what is in the draft.
    pub open spec fn of(&self, b: Maps, n: int) -> bool {
        &&& self.m@.top == self.top@
        &&& self.m@.mids.len() == mid_count(n)
        &&& forall|j: int| 0 <= j < self.mids@.len() ==> (#[trigger] self.mids@[j]).0 < mid_count(n) && self.mids@[j].1@
            == self.m@.mids[self.mids@[j].0 as int]
        &&& forall|s: int| 0 <= s < mid_count(n) && !listed(self.mids@, s) ==> #[trigger] self.m@.mids[s] == b.mids[s]
    }
}

pub open spec fn listed(ws: Seq<(u64, Vec<u8>)>, s: int) -> bool {
    exists|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == s
}

/// Table `s` is in the file.
pub open spec fn mid_at(r: Pgs, top: Seq<u8>, s: int, c: Seq<u8>) -> bool {
    is_at(r, mid_block(s, word_at(top, s) as int), word_at(top, s), c)
}

/// A block that may be written was.
proof fn lemma_sole_but(f0: PagesView, f1: PagesView, z: int, w: spec_fn(int) -> bool)
    requires
        sole(f0, f1, z),
        w(z),
    ensures
        but(f0, f1, w),
{
    assert forall|b: int| 0 <= b < f0.pages.len() && !#[trigger] w(b) implies b != z by {}
}

/// The block a table goes to next is spare.
proof fn lemma_spare_low(m: Maps, n: int, over: Map<u64, Seq<u8>>, t: int, e: int)
    requires
        !m.uses(n, low_block(t, e)),
    ensures
        spare(m, n, over)(low_block(t, e)),
{
    assert(low_block(t, e) % 512 < 4);
}

proof fn lemma_spare_mid(m: Maps, n: int, over: Map<u64, Seq<u8>>, s: int, e: int)
    requires
        !m.uses(n, mid_block(s, e)),
    ensures
        spare(m, n, over)(mid_block(s, e)),
{
    assert(mid_block(s, e) % 512 < 4);
}

/// Table of tables `w0[i]` was written, `c`, version `x`, to its other block.
proof fn lemma_mid_put(
    n: int,
    bm: Maps,
    md: Map<u64, Seq<u8>>,
    w0: Seq<(u64, Vec<u8>)>,
    i: int,
    f0: PagesView,
    f1: PagesView,
    t0: Seq<u8>,
    t1: Seq<u8>,
    m0: Seq<Seq<u8>>,
    c: Seq<u8>,
    x: u32,
    vl: Seq<u32>,
    nl: Seq<Seq<u8>>,
)
    requires
        0 <= n <= page_count(f0.pages.len() as int),
        0 <= i < w0.len(),
        lists(w0, md),
        paged(md, mid_count(n) as nat),
        t0.len() == PAGE,
        c.len() == PAGE,
        x != 0,
        vers(c) == x,
        t1 == with_word(t0, w0[i].0 as int, x),
        m0.len() == mid_count(n),
        sole(f0, f1, mid_block(w0[i].0 as int, x as int)),
        f1.pages[mid_block(w0[i].0 as int, x as int)] == Some(c),
        forall|k: int| 0 <= k < 1020 ==> #[trigger] word_at(c, k) == word_at(w0[i].1@, k),
        forall|s: int| 0 <= s < mid_count(n) && !md.contains_key(s as u64) ==> #[trigger] m0[s] == bm.mids[s],
        forall|s: int| 0 <= s < mid_count(n) && !md.contains_key(s as u64) ==> #[trigger] mid_at(f0.pages, t0, s, m0[s]),
        forall|j: int| 0 <= j < i ==> mid_at(f0.pages, t0, (#[trigger] w0[j]).0 as int, m0[w0[j].0 as int]),
        forall|j: int, k: int| 0 <= j < i && 0 <= k < 1020 ==> #[trigger] word_at(m0[w0[j].0 as int], k) == word_at(w0[j].1@, k),
        forall|t: int| 0 <= t < low_count(n) ==> is_at(f0.pages, low_block(t, vl[t] as int), vl[t], #[trigger] nl[t]),
    ensures
        ({
            let nm = m0.update(w0[i].0 as int, c);
            &&& forall|s: int| 0 <= s < mid_count(n) && !md.contains_key(s as u64) ==> #[trigger] nm[s] == bm.mids[s]
            &&& forall|s: int| 0 <= s < mid_count(n) && !md.contains_key(s as u64) ==> #[trigger] mid_at(f1.pages, t1, s, nm[s])
            &&& forall|j: int| 0 <= j < i + 1 ==> mid_at(f1.pages, t1, (#[trigger] w0[j]).0 as int, nm[w0[j].0 as int])
            &&& forall|j: int, k: int| 0 <= j < i + 1 && 0 <= k < 1020 ==> #[trigger] word_at(nm[w0[j].0 as int], k) == word_at(w0[j].1@, k)
            &&& forall|t: int| 0 <= t < low_count(n) ==> is_at(f1.pages, low_block(t, vl[t] as int), vl[t], #[trigger] nl[t])
        }),
{
    hide(low_block);
    hide(mid_block);
    let s = w0[i].0 as int;
    let nm = m0.update(s, c);
    assert(md.contains_key(w0[i].0));
    lemma_inside(f0.pages.len() as int, n);
    lemma_with_word(t0, s, x);
    assert forall|u: int| 0 <= u < mid_count(n) && !md.contains_key(u as u64) implies #[trigger] mid_at(f1.pages, t1, u, nm[u]) by {
        assert(mid_at(f0.pages, t0, u, m0[u]));
        assert(u != s);
        lemma_apart(0, 0, 0, 0, u, s, word_at(t0, u) as int, x as int);
        assert(0 <= mid_block(u, word_at(t0, u) as int) < f0.pages.len());
    }
    assert forall|j: int| 0 <= j < i + 1 implies mid_at(f1.pages, t1, (#[trigger] w0[j]).0 as int, nm[w0[j].0 as int]) by {
        if j < i {
            assert(w0[j].0 != w0[i].0);
            assert(md.contains_key(w0[j].0));
            let u = w0[j].0 as int;
            assert(mid_at(f0.pages, t0, u, m0[u]));
            lemma_apart(0, 0, 0, 0, u, s, word_at(t0, u) as int, x as int);
            assert(0 <= mid_block(u, word_at(t0, u) as int) < f0.pages.len());
        }
    }
    assert forall|j: int, k: int| 0 <= j < i + 1 && 0 <= k < 1020 implies #[trigger] word_at(nm[w0[j].0 as int], k) == word_at(w0[j].1@, k) by {
        if j < i {
            assert(w0[j].0 != w0[i].0);
            assert(md.contains_key(w0[j].0));
            assert(word_at(m0[w0[j].0 as int], k) == word_at(w0[j].1@, k));
        }
    }
    assert forall|t: int| 0 <= t < low_count(n) implies is_at(f1.pages, low_block(t, vl[t] as int), vl[t], #[trigger] nl[t]) by {
        assert(is_at(f0.pages, low_block(t, vl[t] as int), vl[t], nl[t]));
        lemma_apart(0, 0, t, 0, s, 0, vl[t] as int, x as int);
        assert(0 <= low_block(t, vl[t] as int) < f0.pages.len());
    }
}

/// Writes the tables `dm`, then flushes. Where they were, `was` says, a tree of `was.n` pages.
fn put_mids<D: Disk>(
    duo: &mut Duo<D>,
    b: &Tree,
    was: &Tree,
    dm: Table,
    g: u32,
    Ghost(vl): Ghost<Seq<u32>>,
    Ghost(nl): Ghost<Seq<Seq<u8>>>,
    Ghost(d0): Ghost<DiskState>,
    Ghost(q): Ghost<spec_fn(Image) -> bool>,
) -> (r: Result<Draft, IoError>)
    requires
        !old(duo).dead(),
        along(*old(duo), *old(duo), d0, q),
        sized(b.maps(), b.n as int),
        was.top@.len() == PAGE,
        was.n <= b.n <= page_count(old(duo).count() as int),
        1 <= g <= 0x7fff_ffff,
        open_to(q, 1 + old(duo).n(), was.maps(), was.n as int, b.n as int, Map::empty()),
        dm.inv(),
        drafted(b.maps(), b.n as int, old(duo).file().pages, vl, nl, dm@),
        forall|s: int|
            0 <= s < mid_count(b.n as int) && !dm@.contains_key(s as u64) ==> #[trigger] mid_at(
                old(duo).file().pages,
                b.top@,
                s,
                b.maps().mids[s],
            ),
    ensures
        along(*old(duo), *final(duo), d0, q),
        final(duo).dead() == (r is Err),
        r is Err ==> old(duo).faulty(),
        calls(old(duo).dev(), final(duo).dev()) <= dm@.len() + 1,
        r matches Ok(d) ==> {
            &&& d.of(b.maps(), b.n as int)
            &&& d.m@.lows == nl
            &&& d.m@.held(final(duo).file().pages, b.n as int)
            &&& forall|y: int| 0 <= y < final(duo).count() && final(duo).file().pages[y] is Some ==> #[trigger] final(duo).file().settled[y]
            &&& but(old(duo).file(), final(duo).file(), spare(was.maps(), was.n as int, Map::empty()))
        },
{
    let ghost n = b.n as int;
    let ghost bm = b.maps();
    let ghost o = *duo;
    let ghost v0 = duo.file();
    let ghost w = spare(was.maps(), was.n as int, Map::empty());
    let ghost md = dm@;
    let ghost om = was.maps();
    proof {
        duo.lemma_quiet();
        lemma_inside(duo.count() as int, n);
        lemma_inside(duo.count() as int, was.n as int);
    }
    let have = (((was.n + 507) / LOW) + 1019) / MID;
    let mut taken = dm;
    let mut ws = taken.drain();
    let ghost w0 = ws@;
    let mut top = copy(&b.top);
    let ghost mut nm: Seq<Seq<u8>> = bm.mids;
    let mut i: usize = 0;
    while i < ws.len()
        invariant
            i <= ws@.len() == w0.len() == md.len(),
            md == dm@,
            have == mid_count(was.n as int),
            n == b.n,
            n == b.n <= page_count(o.count() as int),
            was.n <= n,
            om == was.maps(),
            was.top@.len() == PAGE,
            bm == b.maps(),
            sized(bm, n),
            low_count(n) <= 1_040_400,
            mid_count(n) <= 1020,
            forall|s: int, e: int| 0 <= s < mid_count(n) ==> 0 <= #[trigger] mid_block(s, e) < o.count(),
            v0 == o.file(),
            o == *old(duo),
            lens(v0, o.count()),
            1 <= g <= 0x7fff_ffff,
            open_to(q, 1 + o.n(), om, was.n as int, n, Map::empty()),
            w == spare(om, was.n as int, Map::empty()),
            !duo.dead(),
            along(o, *duo, d0, q),
            calls(o.dev(), duo.dev()) == i,
            lens(duo.file(), o.count()),
            but(v0, duo.file(), w),
            lists(w0, md),
            paged(md, mid_count(n) as nat),
            forall|j: int| i <= j < w0.len() ==> #[trigger] ws@[j] == w0[j],
            forall|j: int| 0 <= j < w0.len() ==> (#[trigger] ws@[j]).0 == w0[j].0,
            forall|j: int| 0 <= j < i ==> (#[trigger] ws@[j]).1@ == nm[ws@[j].0 as int],
            top@.len() == PAGE,
            nm.len() == mid_count(n),
            forall|s: int| 0 <= s < mid_count(n) && !md.contains_key(s as u64) ==> #[trigger] nm[s] == bm.mids[s],
            forall|s: int| 0 <= s < mid_count(n) && !md.contains_key(s as u64) ==> #[trigger] mid_at(duo.file().pages, top@, s, nm[s]),
            forall|j: int| 0 <= j < i ==> mid_at(duo.file().pages, top@, (#[trigger] w0[j]).0 as int, nm[w0[j].0 as int]),
            forall|j: int, k: int| 0 <= j < i && 0 <= k < 1020 ==> #[trigger] word_at(nm[w0[j].0 as int], k) == word_at(w0[j].1@, k),
            forall|t: int| 0 <= t < low_count(n) ==> is_at(duo.file().pages, low_block(t, vl[t] as int), vl[t], #[trigger] nl[t]),
        decreases ws@.len() - i,
    {
        let mut y: (u64, Vec<u8>) = (0, Vec::new());
        ws.set_and_swap(i, &mut y);
        let (s, mut c) = y;
        let ghost c0 = c@;
        proof {
            assert((s, c) == w0[i as int]);
            assert(md.contains_key(w0[i as int].0));
            lemma_next_block(om, was.n as int, 0, s as int, g);
        }
        let e = if s < have {
            get_word(&was.top, s as usize)
        } else {
            0
        };
        let x = after_exec(e, g);
        set_word(&mut c, 1022, x);
        proof {
            lemma_with_word(c0, 1022, x);
            lemma_with_word(top@, s as int, x);
        }
        let ghost bl = mid_block(s as int, x as int);
        let ghost f0 = duo.file();
        let k = mid_block_exec(s, x);
        proof {
            assert(0 <= bl < duo.count());
            assert(!om.uses(was.n as int, mid_block(s as int, x as int)));
            assert(blind(q, 1 + o.n() + mid_block(s as int, x as int)));
            lemma_spare_mid(om, was.n as int, Map::empty(), s as int, x as int);
        }
        let r = duo.write_sat(k, copy(&c), Ghost(d0), Ghost(q));
        r?;
        let ghost t0 = top@;
        let ghost m0 = nm;
        set_word(&mut top, s as usize, x);
        proof {
            duo.lemma_quiet();
            nm = nm.update(s as int, c@);
            let f1 = duo.file();
            lemma_sole_but(f0, f1, bl, w);
            lemma_but_trans(v0, f0, f1, w);
            lemma_mid_put(n, bm, md, w0, i as int, f0, f1, t0, top@, m0, c@, x, vl, nl);
        }
        let ghost w1 = ws@;
        let mut z: (u64, Vec<u8>) = (s, c);
        ws.set_and_swap(i, &mut z);
        proof {
            assert forall|j: int| 0 <= j < i + 1 implies (#[trigger] ws@[j]).1@ == nm[ws@[j].0 as int] by {
                if j < i {
                    assert(ws@[j] == w1[j]);
                    assert(w0[j].0 != w0[i as int].0);
                }
            }
        }
        i += 1;
    }
    let ghost f0 = duo.file();
    let r = duo.flush_sat(Ghost(d0), Ghost(q));
    r?;
    let ghost m = Maps { top: top@, mids: nm, lows: nl };
    proof {
        duo.lemma_quiet();
        lemma_but_trans(v0, f0, duo.file(), w);
        let r1 = duo.file().pages;
        assert forall|s: int| 0 <= s < mid_count(n) implies is_at(r1, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), #[trigger] m.mids[s]) by {
            if md.contains_key(s as u64) {
                let j = choose|j: int| 0 <= j < w0.len() && (#[trigger] w0[j]).0 == s as u64;
                assert(mid_at(r1, top@, w0[j].0 as int, nm[w0[j].0 as int]));
            } else {
                assert(mid_at(r1, top@, s, nm[s]));
            }
        }
        assert forall|t: int| 0 <= t < low_count(n) implies is_at(r1, low_block(t, m.low_ver(t) as int), m.low_ver(t), #[trigger] m.lows[t]) by {
            let s = t / 1020;
            assert(vl[t] == drafted_ver(bm, md, t));
            assert(is_at(r1, low_block(t, vl[t] as int), vl[t], nl[t]));
            if md.contains_key(s as u64) {
                let j = choose|j: int| 0 <= j < w0.len() && (#[trigger] w0[j]).0 == s as u64;
                assert(word_at(nm[w0[j].0 as int], t % 1020) == word_at(w0[j].1@, t % 1020));
            }
        }
        assert forall|s: int| 0 <= s < mid_count(n) && !listed(ws@, s) implies #[trigger] m.mids[s] == bm.mids[s] by {
            if md.contains_key(s as u64) {
                let j = choose|j: int| 0 <= j < w0.len() && (#[trigger] w0[j]).0 == s as u64;
                assert(ws@[j].0 == s);
            }
        }
        assert forall|j: int| 0 <= j < ws@.len() implies (#[trigger] ws@[j]).0 < mid_count(n) && ws@[j].1@ == m.mids[ws@[j].0 as int] by {
            assert(md.contains_key(w0[j].0));
        }
    }
    Ok(Draft { top, mids: ws, m: Ghost(m) })
}

// --- a checkpoint ---

/// What the table of page `p` says after it was written in generation `g`, or was not.
pub open spec fn edit_at(m: Maps, over: Map<u64, Seq<u8>>, done: bool, dl: Map<u64, Seq<u8>>, g: u32, p: int) -> bool {
    let (k, j) = ((p / 508) as u64, p % 508);
    if done {
        &&& dl.contains_key(k)
        &&& word_at(dl[k], j) == 2 * g
        &&& word_at(dl[k], 508 + j) == word_at(over[p as u64], 1022)
    } else {
        dl.contains_key(k) ==> word_at(dl[k], j) == m.page_ver(p) && word_at(dl[k], 508 + j) == m.tail(p)
    }
}

/// What tables of pages say after the pages `done` of `over` were.
pub open spec fn edited(m: Maps, n: int, over: Map<u64, Seq<u8>>, done: spec_fn(int) -> bool, dl: Map<u64, Seq<u8>>, g: u32) -> bool {
    &&& paged(dl, low_count(n) as nat)
    &&& forall|p: int| 0 <= p < n ==> #[trigger] edit_at(m, over, done(p), dl, g, p)
}

/// One of the first `i` of `ks`.
pub open spec fn within(ks: Seq<u64>, i: int) -> spec_fn(int) -> bool {
    |p: int| exists|j: int| 0 <= j < i && #[trigger] ks[j] == p
}

/// Page `p` of the `over` in the file.
pub open spec fn put_at(r: Pgs, over: Map<u64, Seq<u8>>, p: u64, g: u32) -> bool {
    r[page_block(p as int)] == Some(stamped_page(over[p], (2 * g) as u32))
}

/// `dl` has the tables of the pages `over`, as they are.
pub open spec fn gathered(m: Maps, n: int, over: Map<u64, Seq<u8>>, dl: Map<u64, Seq<u8>>) -> bool {
    &&& dl.len() <= over.len()
    &&& paged(dl, low_count(n) as nat)
    &&& forall|t: u64| #[trigger] dl.contains_key(t) ==> dl[t] == m.lows[t as int]
    &&& forall|p: u64| #[trigger] over.contains_key(p) ==> dl.contains_key((p / 508) as u64)
}

pub(crate) fn harm(e: PageError) -> (r: Harm) {
    match e {
        PageError::Io => Harm::Unreadable,
        PageError::Corrupt => Harm::Wrong,
    }
}

/// Reads the tables of the pages `over`. A checkpoint has them before it writes anything, so that a read that fails changes nothing.
pub fn gather<D: Disk>(duo: &Duo<D>, tr: &Tree, over: &Pages) -> (r: Result<Table, Damage>)
    requires
        duo.inv(),
        !duo.dead(),
        tr.inv(duo.file(), duo.faulty()),
        over.inv(),
        paged(over@, tr.n as nat),
    ensures
        r is Err ==> duo.faulty(),
        r matches Ok(dl) ==> dl.inv() && gathered(tr.maps(), tr.n as int, over@, dl@),
{
    let ghost n = tr.n as int;
    let ghost m = tr.maps();
    let ks = over.keys();
    let mut dl = Table::new();
    let mut i: usize = 0;
    while i < ks.len()
        invariant
            i <= ks@.len() == over@.len(),
            n == tr.n,
            m == tr.maps(),
            duo.inv(),
            !duo.dead(),
            tr.inv(duo.file(), duo.faulty()),
            paged(over@, n as nat),
            forall|j: int| 0 <= j < ks@.len() ==> over@.contains_key(#[trigger] ks@[j]),
            forall|k: u64| #[trigger] over@.contains_key(k) ==> ks@.contains(k),
            dl.inv(),
            dl@.len() <= i,
            paged(dl@, low_count(n) as nat),
            forall|t: u64| #[trigger] dl@.contains_key(t) ==> dl@[t] == m.lows[t as int],
            forall|j: int| 0 <= j < i ==> dl@.contains_key((#[trigger] ks@[j] / 508) as u64),
        decreases ks@.len() - i,
    {
        let p = ks[i];
        assert(over@.contains_key(p));
        let t = p / LOW;
        assert(p < n && t < low_count(n));
        if dl.get(t).is_none() {
            let c = match tr.low(duo, t) {
                Ok(c) => c,
                Err(e) => return Err(Damage { place: Place::Table(t * LOW), kind: harm(e) }),
            };
            dl.set(t, copy(&c));
        }
        i += 1;
    }
    proof {
        assert forall|p: u64| #[trigger] over@.contains_key(p) implies dl@.contains_key((p / 508) as u64) by {
            assert(ks@.contains(p));
            let j = choose|j: int| 0 <= j < ks@.len() && ks@[j] == p;
            assert(dl@.contains_key((ks@[j] / 508) as u64));
        }
    }
    Ok(dl)
}

proof fn lemma_gathered(m: Maps, n: int, over: Map<u64, Seq<u8>>, dl: Map<u64, Seq<u8>>, ks: Seq<u64>, g: u32)
    requires
        n <= MOST,
        gathered(m, n, over, dl),
        forall|j: int| 0 <= j < ks.len() ==> over.contains_key(#[trigger] ks[j]),
    ensures
        dl.len() <= over.len(),
        forall|j: int| 0 <= j < ks.len() ==> dl.contains_key((#[trigger] ks[j] / 508) as u64),
        edited(m, n, over, within(ks, 0), dl, g),
{
    assert forall|p: int| 0 <= p < n implies #[trigger] edit_at(m, over, within(ks, 0)(p), dl, g, p) by {
        assert(!within(ks, 0)(p));
    }
}

/// Writes the pages `over`, and says so in `lows`, copies of their tables.
fn put_pages<D: Disk>(
    duo: &mut Duo<D>,
    tr: &Tree,
    over: &Pages,
    lows: Table,
    g: u32,
    Ghost(d0): Ghost<DiskState>,
    Ghost(q): Ghost<spec_fn(Image) -> bool>,
) -> (r: Result<Table, PageError>)
    requires
        lows.inv(),
        gathered(tr.maps(), tr.n as int, over@, lows@),
        !old(duo).dead(),
        along(*old(duo), *old(duo), d0, q),
        tr.inv(old(duo).file(), old(duo).faulty()),
        1 <= g <= 0x7fff_ffff,
        over.inv(),
        paged(over@, tr.n as nat),
        open_to(q, 1 + old(duo).n(), tr.maps(), tr.n as int, tr.n as int, over@),
    ensures
        along(*old(duo), *final(duo), d0, q),
        r is Err ==> old(duo).faulty(),
        final(duo).dead() == (r is Err),
        calls(old(duo).dev(), final(duo).dev()) <= over@.len(),
        r matches Ok(dl) ==> {
            &&& dl.inv()
            &&& dl@.len() <= over@.len()
            &&& edited(tr.maps(), tr.n as int, over@, |p: int| over@.contains_key(p as u64), dl@, g)
            &&& but(old(duo).file(), final(duo).file(), spare(tr.maps(), tr.n as int, over@))
            &&& forall|p: u64| #[trigger] over@.contains_key(p) ==> put_at(final(duo).file().pages, over@, p, g)
        },
{
    hide(gathered);
    let ghost o = *duo;
    let ghost v0 = duo.file();
    let ghost n = tr.n as int;
    let ghost m = tr.maps();
    let ghost w = spare(m, n, over@);
    let ks = over.keys();
    let mut dl = lows;
    let mut i: usize = 0;
    proof {
        duo.lemma_quiet();
        lemma_inside(duo.count() as int, n);
        lemma_gathered(m, n, over@, dl@, ks@, g);
        lemma_fewer(over@, n as nat);
    }
    while i < ks.len()
        invariant
            i <= ks@.len() == over@.len(),
            o == *old(duo),
            v0 == o.file(),
            lens(v0, o.count()),
            n == tr.n <= MOST,
            m == tr.maps(),
            w == spare(m, n, over@),
            tr.inv(v0, o.faulty()),
            forall|p: int| 0 <= p < n ==> 0 <= #[trigger] page_block(p) < o.count() && p / 508 < low_count(n) && p % 508 < 508,
            1 <= g <= 0x7fff_ffff,
            over.inv(),
            paged(over@, n as nat),
            forall|j: int| 0 <= j < ks@.len() ==> over@.contains_key(#[trigger] ks@[j]),
            forall|k: u64| #[trigger] over@.contains_key(k) ==> ks@.contains(k),
            open_to(q, 1 + o.n(), m, n, n, over@),
            !duo.dead(),
            along(o, *duo, d0, q),
            calls(o.dev(), duo.dev()) == i,
            lens(duo.file(), o.count()),
            but(v0, duo.file(), w),
            rests(m, duo.file(), n),
            dl.inv(),
            dl@.len() <= over@.len() <= n,
            forall|j: int| 0 <= j < ks@.len() ==> dl@.contains_key((#[trigger] ks@[j] / 508) as u64),
            edited(m, n, over@, within(ks@, i as int), dl@, g),
            forall|j: int| 0 <= j < i ==> put_at(duo.file().pages, over@, #[trigger] ks@[j], g),
        decreases ks@.len() - i,
    {
        let p = ks[i];
        assert(over@.contains_key(p));
        let t = p / LOW;
        let j = (p % LOW) as usize;
        let ghost dl0 = dl@;
        assert(p as int / 508 < low_count(n)) by {
            assert(0 <= page_block(p as int));
        }
        assert(dl@.contains_key(t));
        let mut c = match dl.get(t) {
            Some(c) => copy(c),
            None => blank_exec(),
        };
        let ghost c0 = c@;
        if let Some(d) = over.get(p) {
            let mut d = copy(d.bytes());
            let x = get_word(&d, 1022);
            set_word(&mut c, j, 2 * g);
            let ghost c1 = c@;
            set_word(&mut c, 508 + j, x);
            proof {
                lemma_with_word(c0, j as int, (2 * g) as u32);
                lemma_with_word(c1, 508 + j, x);
            }
            dl.set(t, c);
            assert(dl@.len() == dl0.len());
            let ghost d1 = d@;
            set_word(&mut d, 1022, 2 * g);
            let b = page_block_exec(p);
            let ghost f0 = duo.file();
            proof {
                let z = page_block(p as int);
                assert(0 <= z < duo.count());
                assert(blind(q, 1 + o.n() + z));
                assert(w(z));
                lemma_edited(m, n, over@, ks@, i as int, dl0, c0, dl@, g);
            }
            let r = duo.write_sat(b, d, Ghost(d0), Ghost(q));
            if r.is_err() {
                return Err(PageError::Io);
            }
            proof {
                duo.lemma_quiet();
                let f1 = duo.file();
                assert(but(f0, f1, w));
                lemma_but_trans(v0, f0, f1, w);
                lemma_spare_rests(m, v0, f1, n, over@);
                assert forall|j: int| 0 <= j < i + 1 implies put_at(f1.pages, over@, #[trigger] ks@[j], g) by {
                    assert(over@.contains_key(ks@[j]));
                    assert(0 <= page_block(ks@[j] as int) < o.count());
                    if ks@[j] != p {
                        assert(put_at(f0.pages, over@, ks@[j], g));
                        lemma_apart(ks@[j] as int, p as int, 0, 0, 0, 0, 0, 0);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        let done = |p: int| over@.contains_key(p as u64);
        assert forall|p: int| 0 <= p < n implies done(p) == #[trigger] within(ks@, i as int)(p) by {
            if over@.contains_key(p as u64) {
                assert(ks@.contains(p as u64));
            }
        }
        assert forall|p: int| 0 <= p < n implies #[trigger] edit_at(m, over@, done(p), dl@, g, p) by {
            assert(edit_at(m, over@, within(ks@, i as int)(p), dl@, g, p));
        }
        assert forall|p: u64| #[trigger] over@.contains_key(p) implies put_at(duo.file().pages, over@, p, g) by {
            assert(ks@.contains(p));
            let j = choose|j: int| 0 <= j < ks@.len() && ks@[j] == p;
            assert(put_at(duo.file().pages, over@, ks@[j], g));
        }
    }
    Ok(dl)
}

pub proof fn lemma_spare_rests(m: Maps, v0: PagesView, v1: PagesView, n: int, over: Map<u64, Seq<u8>>)
    requires
        rests(m, v0, n),
        but(v0, v1, spare(m, n, over)),
    ensures
        rests(m, v1, n),
{
    let w = spare(m, n, over);
    assert forall|b: int| #[trigger] w(b) implies !m.uses(n, b) by {
        if exists|p: u64| #[trigger] over.contains_key(p) && b == page_block(p as int) {
            let p = choose|p: u64| #[trigger] over.contains_key(p) && b == page_block(p as int);
            lemma_page_free(m, n, p as int);
        }
    }
    lemma_rests(m, v0, v1, n, w);
}

/// One more page in the copies.
proof fn lemma_edited(m: Maps, n: int, over: Map<u64, Seq<u8>>, ks: Seq<u64>, i: int, dl0: Map<u64, Seq<u8>>, c0: Seq<u8>, dl: Map<u64, Seq<u8>>, g: u32)
    requires
        0 <= i < ks.len(),
        g <= 0x7fff_ffff,
        ks[i] < n <= MOST,
        edited(m, n, over, within(ks, i), dl0, g),
        c0.len() == PAGE,
        ({
            let (k, j) = ((ks[i] / 508) as u64, ks[i] as int % 508);
            &&& c0 == if dl0.contains_key(k) { dl0[k] } else { m.lows[k as int] }
            &&& dl == dl0.insert(k, dl[k])
            &&& dl[k].len() == PAGE
            &&& forall|x: int| 0 <= x < 1023 ==> #[trigger] word_at(dl[k], x) == if x == j {
                (2 * g) as u32
            } else if x == 508 + j {
                word_at(over[ks[i]], 1022)
            } else {
                word_at(c0, x)
            }
        }),
    ensures
        edited(m, n, over, within(ks, i + 1), dl, g),
{
    let (w0, w1) = (within(ks, i), within(ks, i + 1));
    assert forall|p: int| 0 <= p < n implies #[trigger] edit_at(m, over, w1(p), dl, g, p) by {
        let (k, j) = ((p / 508) as u64, p % 508);
        assert(w1(p) == (w0(p) || p == ks[i])) by {
            if p == ks[i] {
                assert(ks[i] == p);
            }
        }
        assert(edit_at(m, over, w0(p), dl0, g, p));
        let t = (ks[i] / 508) as u64;
        if k == t {
            assert(p == ks[i] || j != ks[i] as int % 508);
            let (a, b) = (word_at(dl[t], j), word_at(dl[t], 508 + j));
            assert(p != ks[i] ==> a == word_at(c0, j) && b == word_at(c0, 508 + j));
        } else {
            assert(dl.contains_key(k) == dl0.contains_key(k));
        }
    }
}

/// The tables after the pages `over` were written: what a checkpoint is about to make count.
pub open spec fn renewed(a: Maps, b: Maps, n: int, over: Map<u64, Seq<u8>>, g: u32) -> bool {
    forall|p: int| #![trigger b.page_ver(p)] #![trigger b.tail(p)]
        0 <= p < n ==> if over.contains_key(p as u64) {
            b.page_ver(p) == 2 * g && b.tail(p) == word_at(over[p as u64], 1022)
        } else {
            b.page_ver(p) == a.page_ver(p) && b.tail(p) == a.tail(p)
        }
}

/// Table `t` was written to its other block: pages and tables of tables are where they were.
proof fn lemma_low_put(m: Maps, n: int, over: Map<u64, Seq<u8>>, g: u32, f0: PagesView, f1: PagesView, t: int, x: int)
    requires
        0 <= n <= page_count(f0.pages.len() as int),
        0 <= t < low_count(n),
        0 <= x,
        sole(f0, f1, low_block(t, x)),
        forall|p: u64| #[trigger] over.contains_key(p) ==> p < n && put_at(f0.pages, over, p, g),
        forall|s: int| 0 <= s < mid_count(n) ==> #[trigger] mid_at(f0.pages, m.top, s, m.mids[s]),
    ensures
        forall|p: u64| #[trigger] over.contains_key(p) ==> p < n && put_at(f1.pages, over, p, g),
        forall|s: int| 0 <= s < mid_count(n) ==> #[trigger] mid_at(f1.pages, m.top, s, m.mids[s]),
{
    hide(page_block);
    hide(low_block);
    hide(mid_block);
    lemma_inside(f0.pages.len() as int, n);
    assert forall|p: u64| #[trigger] over.contains_key(p) implies p < n && put_at(f1.pages, over, p, g) by {
        assert(put_at(f0.pages, over, p, g));
        lemma_apart(p as int, 0, t, 0, 0, 0, x, 0);
        assert(0 <= page_block(p as int) < f0.pages.len());
    }
    assert forall|s: int| 0 <= s < mid_count(n) implies #[trigger] mid_at(f1.pages, m.top, s, m.mids[s]) by {
        assert(mid_at(f0.pages, m.top, s, m.mids[s]));
        lemma_apart(0, 0, t, 0, s, 0, x, m.mid_ver(s) as int);
        assert(0 <= mid_block(s, m.mid_ver(s) as int) < f0.pages.len());
    }
}

/// One more of the tables `ws` is in the draft.
proof fn lemma_next_table(m: Maps, n: int, ws: Seq<(u64, Vec<u8>)>, md: Map<u64, Seq<u8>>, i: int, nl0: Seq<Seq<u8>>, nl: Seq<Seq<u8>>, x: u32)
    requires
        0 <= i < ws.len(),
        lists(ws, md),
        paged(md, low_count(n) as nat),
        nl0.len() == low_count(n),
        nl == nl0.update(ws[i].0 as int, with_word(ws[i].1@, 1022, x)),
        forall|t: int| 0 <= t < low_count(n) && !listed(ws.take(i), t) ==> #[trigger] nl0[t] == m.lows[t],
        forall|j: int, x: int| 0 <= j < i && 0 <= x < 1022 ==> #[trigger] word_at(nl0[ws[j].0 as int], x) == word_at(ws[j].1@, x),
    ensures
        forall|t: int| 0 <= t < low_count(n) && !listed(ws.take(i + 1), t) ==> #[trigger] nl[t] == m.lows[t],
        forall|j: int, x: int| 0 <= j < i + 1 && 0 <= x < 1022 ==> #[trigger] word_at(nl[ws[j].0 as int], x) == word_at(ws[j].1@, x),
{
    assert(md.contains_key(ws[i].0));
    lemma_with_word(ws[i].1@, 1022, x);
    let (p0, p1) = (ws.take(i), ws.take(i + 1));
    assert forall|u: int| 0 <= u < low_count(n) && !listed(p1, u) implies #[trigger] nl[u] == m.lows[u] by {
        assert(p1[i].0 == ws[i].0);
        assert(!listed(p0, u)) by {
            if listed(p0, u) {
                let j = choose|j: int| 0 <= j < p0.len() && (#[trigger] p0[j]).0 == u;
                assert(p1[j].0 == u);
            }
        }
        assert(nl0[u] == m.lows[u]);
    }
    assert forall|j: int, y: int| 0 <= j < i + 1 && 0 <= y < 1022 implies #[trigger] word_at(nl[ws[j].0 as int], y) == word_at(ws[j].1@, y) by {
        if j < i {
            assert(ws[j].0 != ws[i].0);
            assert(md.contains_key(ws[j].0));
            assert(word_at(nl0[ws[j].0 as int], y) == word_at(ws[j].1@, y));
        }
    }
}

/// The tables of tables were written: the pages are where they were.
proof fn lemma_mids_put(m: Maps, n: int, over: Map<u64, Seq<u8>>, g: u32, f0: PagesView, f1: PagesView)
    requires
        0 <= n <= page_count(f0.pages.len() as int),
        but(f0, f1, spare(m, n, Map::empty())),
        forall|p: u64| #[trigger] over.contains_key(p) ==> p < n && put_at(f0.pages, over, p, g),
    ensures
        but(f0, f1, spare(m, n, over)),
        forall|p: u64| #[trigger] over.contains_key(p) ==> put_at(f1.pages, over, p, g),
{
    let (w, w1) = (spare(m, n, over), spare(m, n, Map::<u64, Seq<u8>>::empty()));
    assert forall|b: int| 0 <= b < f0.pages.len() && !#[trigger] w(b) implies !w1(b) by {}
    lemma_inside(f0.pages.len() as int, n);
    assert forall|p: u64| #[trigger] over.contains_key(p) implies put_at(f1.pages, over, p, g) by {
        assert(put_at(f0.pages, over, p, g));
        let b = page_block(p as int);
        assert(0 <= b < f0.pages.len());
        assert(b % 512 >= 4);
        assert(!w1(b));
    }
}

/// Writes the pages `over` and the tables that change with them, and flushes. None of it counts before a root says so.
pub fn prepare<D: Disk>(
    duo: &mut Duo<D>,
    tr: &Tree,
    over: &Pages,
    lows: Table,
    g: u32,
    Ghost(d0): Ghost<DiskState>,
    Ghost(q): Ghost<spec_fn(Image) -> bool>,
) -> (r: Result<(Draft, Vec<(u64, Vec<u8>)>), PageError>)
    requires
        lows.inv(),
        gathered(tr.maps(), tr.n as int, over@, lows@),
        !old(duo).dead(),
        along(*old(duo), *old(duo), d0, q),
        tr.inv(old(duo).file(), old(duo).faulty()),
        1 <= g <= 0x7fff_ffff,
        over.inv(),
        paged(over@, tr.n as nat),
        open_to(q, 1 + old(duo).n(), tr.maps(), tr.n as int, tr.n as int, over@),
        tr.n < usize::MAX,
    ensures
        along(*old(duo), *final(duo), d0, q),
        r is Err ==> old(duo).faulty(),
        final(duo).dead() == (r is Err),
        calls(old(duo).dev(), final(duo).dev()) <= 3 * over@.len() + 1,
        r matches Ok((d, ws)) ==> {
            let m = tr.maps();
            let n = tr.n as int;
            &&& d.of(m, n)
            &&& d.m@.held(final(duo).file().pages, n)
            &&& renewed(m, d.m@, n, over@, g)
            &&& forall|y: int| 0 <= y < final(duo).count() && final(duo).file().pages[y] is Some ==> #[trigger] final(duo).file().settled[y]
            &&& but(old(duo).file(), final(duo).file(), spare(m, n, over@))
            &&& forall|p: u64| #[trigger] over@.contains_key(p) ==> put_at(final(duo).file().pages, over@, p, g)
            &&& forall|t: int| 0 <= t < low_count(n) && !listed(ws@, t) ==> #[trigger] d.m@.lows[t] == m.lows[t]
        },
{
    hide(gathered);
    let ghost o = *duo;
    let ghost v0 = duo.file();
    let ghost n = tr.n as int;
    let ghost m = tr.maps();
    let ghost w = spare(m, n, over@);
    proof {
        duo.lemma_quiet();
        lemma_inside(duo.count() as int, n);
    }
    let mut dl = put_pages(duo, tr, over, lows, g, Ghost(d0), Ghost(q))?;
    let ghost f1 = duo.file();
    let ghost md = dl@;
    let ws = dl.drain();
    let mut dm = Table::new();
    let ghost mut vl: Seq<u32> = Seq::new(low_count(n) as nat, |t: int| m.low_ver(t));
    let ghost mut nl: Seq<Seq<u8>> = m.lows;
    proof {
        duo.lemma_quiet();
        lemma_fewer(over@, n as nat);
        lemma_spare_rests(m, v0, f1, n, over@);
        lemma_sized(m, f1.pages, n);
        assert forall|t: int| 0 <= t < low_count(n) implies is_at(f1.pages, low_block(t, vl[t] as int), vl[t], #[trigger] nl[t]) by {
            assert(is_at(f1.pages, low_block(t, m.low_ver(t) as int), m.low_ver(t), m.lows[t]));
        }
    }
    let mut i: usize = 0;
    while i < ws.len()
        invariant
            i <= ws@.len() == md.len() <= over@.len(),
            over@.len() <= usize::MAX,
            o == *old(duo),
            v0 == o.file(),
            lens(v0, o.count()),
            n == tr.n <= MOST,
            n == page_count(o.count() as int),
            m == tr.maps(),
            sized(m, n),
            tr.mids@.len() == mid_count(n),
            w == spare(m, n, over@),
            1 <= g <= 0x7fff_ffff,
            open_to(q, 1 + o.n(), m, n, n, over@),
            !duo.dead(),
            along(o, *duo, d0, q),
            calls(o.dev(), duo.dev()) <= over@.len() + i,
            lens(duo.file(), o.count()),
            but(v0, duo.file(), w),
            forall|p: u64| #[trigger] over@.contains_key(p) ==> p < n && put_at(duo.file().pages, over@, p, g),
            lists(ws@, md),
            paged(md, low_count(n) as nat),
            dm.inv(),
            dm@.len() <= i,
            drafted(m, n, duo.file().pages, vl, nl, dm@),
            forall|s: int| 0 <= s < mid_count(n) ==> #[trigger] mid_at(duo.file().pages, m.top, s, m.mids[s]),
            forall|t: int| 0 <= t < low_count(n) && !listed(ws@.take(i as int), t) ==> #[trigger] nl[t] == m.lows[t],
            forall|j: int, x: int| 0 <= j < i && 0 <= x < 1022 ==> #[trigger] word_at(nl[ws@[j].0 as int], x) == word_at(ws@[j].1@, x),
        decreases ws@.len() - i,
    {
        let t = ws[i].0;
        let c = copy(&ws[i].1);
        let ghost c0 = c@;
        let ghost (nl0, vl0, f0) = (nl, vl, duo.file());
        proof {
            assert(md.contains_key(ws@[i as int].0));
            lemma_next_block(m, n, t as int, 0, g);
            lemma_t_mid(n, t as int);
            assert(m.mids[t as int / 1020] == tr.mids@[t as int / 1020]@);
        }
        let e = get_word(&tr.mids[(t / MID) as usize], (t % MID) as usize);
        let ghost x = after(e, g) as u32;
        let ghost z = low_block(t as int, x as int);
        proof {
            assert(!m.uses(n, low_block(t as int, after(e, g))));
            lemma_spare_low(m, n, over@, t as int, x as int);
        }
        let r = put_low(duo, tr, t, c, e, g, &mut dm, Ghost(vl), Ghost(nl), Ghost(d0), Ghost(q));
        if r.is_err() {
            return Err(PageError::Io);
        }
        proof {
            duo.lemma_quiet();
            lemma_with_word(c0, 1022, x);
            vl = vl.update(t as int, x);
            nl = nl.update(t as int, with_word(c0, 1022, x));
            let f2 = duo.file();
            lemma_sole_but(f0, f2, z, w);
            lemma_but_trans(v0, f0, f2, w);
            lemma_low_put(m, n, over@, g, f0, f2, t as int, x as int);
            lemma_next_table(m, n, ws@, md, i as int, nl0, nl, x);
        }
        i += 1;
    }
    let ghost f2 = duo.file();
    let ghost d2 = *duo;
    let r = put_mids(duo, tr, tr, dm, g, Ghost(vl), Ghost(nl), Ghost(d0), Ghost(q));
    match r {
        Err(_) => Err(PageError::Io),
        Ok(d) => {
            proof {
                duo.lemma_quiet();
                let f3 = duo.file();
                lemma_mids_put(m, n, over@, g, f2, f3);
                lemma_but_trans(v0, f2, f3, w);
                assert(ws@.take(i as int) =~= ws@);
                lemma_renewed(m, d.m@, n, over@, ws@, md, g);
            }
            Ok((d, ws))
        },
    }
}

pub proof fn lemma_t_mid(n: int, t: int)
    requires
        0 <= t < low_count(n),
    ensures
        0 <= t / 1020 < mid_count(n),
        0 <= t % 1020 < 1020,
{
}

pub proof fn lemma_sized(m: Maps, r: Pgs, n: int)
    requires
        m.held(r, n),
        0 <= n <= page_count(r.len() as int),
    ensures
        sized(m, n),
        forall|t: int| 0 <= t < low_count(n) ==> (#[trigger] m.lows[t]).len() == PAGE,
        forall|s: int| 0 <= s < mid_count(n) ==> #[trigger] mid_at(r, m.top, s, m.mids[s]),
{
    assert forall|s: int| 0 <= s < mid_count(n) implies #[trigger] mid_at(r, m.top, s, m.mids[s]) && m.mids[s].len() == PAGE by {
        assert(is_at(r, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), m.mids[s]));
    }
    assert forall|t: int| 0 <= t < low_count(n) implies (#[trigger] m.lows[t]).len() == PAGE by {
        assert(is_at(r, low_block(t, m.low_ver(t) as int), m.low_ver(t), m.lows[t]));
    }
}

proof fn lemma_renewed(a: Maps, b: Maps, n: int, over: Map<u64, Seq<u8>>, ws: Seq<(u64, Vec<u8>)>, md: Map<u64, Seq<u8>>, g: u32)
    requires
        0 <= n <= MOST,
        edited(a, n, over, |p: int| over.contains_key(p as u64), md, g),
        lists(ws, md),
        forall|t: int| 0 <= t < low_count(n) && !listed(ws, t) ==> #[trigger] b.lows[t] == a.lows[t],
        forall|j: int, x: int| 0 <= j < ws.len() && 0 <= x < 1022 ==> #[trigger] word_at(b.lows[ws[j].0 as int], x) == word_at(ws[j].1@, x),
    ensures
        renewed(a, b, n, over, g),
{
    assert forall|p: int| #![trigger b.page_ver(p)] #![trigger b.tail(p)] 0 <= p < n implies if over.contains_key(p as u64) {
        b.page_ver(p) == 2 * g && b.tail(p) == word_at(over[p as u64], 1022)
    } else {
        b.page_ver(p) == a.page_ver(p) && b.tail(p) == a.tail(p)
    } by {
        let (t, x) = (p / 508, p % 508);
        let done = |p: int| over.contains_key(p as u64);
        assert(edit_at(a, over, done(p), md, g, p));
        assert(0 <= t < low_count(n));
        if md.contains_key(t as u64) {
            let j = choose|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == t as u64;
            assert(word_at(b.lows[ws[j].0 as int], x) == word_at(ws[j].1@, x));
            assert(word_at(b.lows[ws[j].0 as int], 508 + x) == word_at(ws[j].1@, 508 + x));
        } else {
            assert(!listed(ws, t)) by {
                if listed(ws, t) {
                    let j = choose|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == t;
                    assert(md.contains_key(ws[j].0));
                }
            }
            assert(b.lows[t] == a.lows[t]);
        }
    }
}

// --- opening ---

/// Table `c` of pages without what it says of its pages from the `k`th on.
fn mask(c: &mut Vec<u8>, k: usize)
    requires
        old(c)@.len() == PAGE,
        k <= 508,
    ensures
        final(c)@.len() == PAGE,
        forall|x: int| 0 <= x < 1023 ==> #[trigger] word_at(final(c)@, x) == if k <= x < 508 {
            0
        } else {
            word_at(old(c)@, x)
        },
{
    let mut i = k;
    while i < 508
        invariant
            k <= i <= 508,
            c@.len() == PAGE,
            forall|x: int| 0 <= x < 1023 ==> #[trigger] word_at(c@, x) == if k <= x < i {
                0
            } else {
                word_at(old(c)@, x)
            },
        decreases 508 - i,
    {
        proof {
            lemma_with_word(c@, i as int, 0);
        }
        set_word(c, i, 0);
        i += 1;
    }
}

impl Tree {
    /// The tables of `n` pages never written.
    pub fn none(n: u64, Ghost(faulty): Ghost<bool>) -> (r: Tree)
        requires
            n <= MOST,
        ensures
            r.n == n,
            r.top@ == blank(),
            r.mids@.len() == mid_count(n as int),
            forall|s: int| 0 <= s < mid_count(n as int) ==> (#[trigger] r.mids@[s])@ == blank(),
            r.lows@ == Seq::new(low_count(n as int) as nat, |t: int| blank()),
            r.cache.clean() == clean_lows(r.lows@, faulty),
    {
        let k = ((n + 507) / LOW + 1019) / MID;
        let mut mids: Vec<Vec<u8>> = Vec::new();
        let mut i: u64 = 0;
        while i < k
            invariant
                i <= k,
                mids@.len() == i,
                forall|s: int| 0 <= s < i ==> (#[trigger] mids@[s])@ == blank(),
            decreases k - i,
        {
            mids.push(blank_exec());
            i += 1;
        }
        let ghost lows = Seq::new(low_count(n as int) as nat, |t: int| blank());
        Tree { n, top: blank_exec(), mids, lows: Ghost(lows), cache: Cache::new(PAGES, Ghost(clean_lows(lows, faulty))) }
    }

    /// The tables become those of `d`; `ws` are the tables of pages that differ.
    pub fn adopt(&mut self, d: Draft, ws: &Vec<(u64, Vec<u8>)>, Ghost(faulty): Ghost<bool>)
        requires
            d.of(old(self).maps(), old(self).n as int),
            old(self).mids@.len() == mid_count(old(self).n as int),
            old(self).lows@.len() == low_count(old(self).n as int),
            d.m@.lows.len() == low_count(old(self).n as int),
            old(self).cache.clean() == clean_lows(old(self).lows@, faulty),
            forall|t: int| 0 <= t < low_count(old(self).n as int) && !listed(ws@, t) ==> #[trigger] d.m@.lows[t] == old(self).lows@[t],
        ensures
            final(self).maps() == d.m@,
            final(self).n == old(self).n,
            final(self).cache.clean() == clean_lows(final(self).lows@, faulty),
    {
        let ghost m = d.m@;
        proof {
            let (c0, c1) = (clean_lows(self.lows@, faulty), clean_lows(m.lows, faulty));
            assert forall|k: u64, x: Seq<u8>| #[trigger] c0.ok(k, x) && !among(ws@, k) implies c1.ok(k, x) by {
                assert(!listed(ws@, k as int)) by {
                    if listed(ws@, k as int) {
                        let j = choose|j: int| 0 <= j < ws@.len() && (#[trigger] ws@[j]).0 == k as int;
                        assert(ws@[j].0 == k);
                    }
                }
                assert(m.lows[k as int] == self.lows@[k as int]);
            }
        }
        self.cache.forget(ws, Ghost(clean_lows(m.lows, faulty)));
        self.take(d);
    }

    fn take(&mut self, d: Draft)
        requires
            d.of(old(self).maps(), old(self).n as int),
            old(self).mids@.len() == mid_count(old(self).n as int),
        ensures
            final(self).maps() == d.m@,
            final(self).mids@.len() == old(self).mids@.len(),
            final(self).n == old(self).n,
            final(self).cache == old(self).cache,
    {
        let ghost n = self.n as int;
        let ghost bm = self.maps();
        let ghost m = d.m@;
        self.lows = Ghost(m.lows);
        let Draft { top, mids: mut ms, m: _ } = d;
        self.top = top;
        let ghost m0 = ms@;
        let mut i: usize = 0;
        while i < ms.len()
            invariant
                i <= ms@.len() == m0.len(),
                forall|j: int| i <= j < ms@.len() ==> #[trigger] ms@[j] == m0[j],
                d.of(bm, n),
                d.m@ == m,
                d.mids@ == m0,
                self.top@ == m.top,
                self.lows@ == m.lows,
                self.n == n,
                self.mids@.len() == mid_count(n),
                bm.mids.len() == mid_count(n),
                self.cache == old(self).cache,
                forall|s: int| 0 <= s < mid_count(n) ==> (#[trigger] self.mids@[s])@ == if listed(m0.take(i as int), s) {
                    m.mids[s]
                } else {
                    bm.mids[s]
                },
            decreases ms@.len() - i,
        {
            let mut x: (u64, Vec<u8>) = (0, Vec::new());
            ms.set_and_swap(i, &mut x);
            let ghost v0 = self.mids@;
            proof {
                assert(x == m0[i as int]);
                assert(d.mids@[i as int].0 < mid_count(n));
            }
            let ghost z = x.0;
            self.mids.set(x.0 as usize, x.1);
            proof {
                let (p0, p1) = (m0.take(i as int), m0.take(i + 1));
                assert forall|s: int| 0 <= s < mid_count(n) implies (#[trigger] self.mids@[s])@ == if listed(p1, s) {
                    m.mids[s]
                } else {
                    bm.mids[s]
                } by {
                    if s == z {
                        assert(p1[i as int].0 == s);
                    } else {
                        assert(v0[s]@ == if listed(p0, s) { m.mids[s] } else { bm.mids[s] });
                        assert(listed(p1, s) == listed(p0, s)) by {
                            if listed(p1, s) {
                                let j = choose|j: int| 0 <= j < p1.len() && (#[trigger] p1[j]).0 == s;
                                assert(p0[j].0 == s);
                            }
                            if listed(p0, s) {
                                let j = choose|j: int| 0 <= j < p0.len() && (#[trigger] p0[j]).0 == s;
                                assert(p1[j].0 == s);
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        proof {
            assert(m0.take(i as int) =~= m0);
            assert(self.maps().mids =~= m.mids) by {
                assert forall|s: int| 0 <= s < mid_count(n) implies #[trigger] self.maps().mids[s] == m.mids[s] by {
                    assert(self.mids@[s]@ == if listed(m0, s) { m.mids[s] } else { bm.mids[s] });
                }
            }
        }
    }

    /// The tables under the root's, `top`, for `n` pages, read. It fails if one is not there.
    pub fn load<D: Disk>(duo: &Duo<D>, n: u64, top: Vec<u8>) -> (r: Result<(Tree, Ghost<Pgs>), PageError>)
        requires
            duo.inv(),
            !duo.dead(),
            n <= page_count(duo.count() as int),
            top@.len() == PAGE,
        ensures
            r matches Ok((t, mr)) ==> {
                &&& t.n == n
                &&& t.top@ == top@
                &&& t.mids@.len() == mid_count(n as int)
                &&& mr@.len() == duo.count()
                &&& forall|b: int| 0 <= b < duo.count() ==> #[trigger] mr@[b] == duo.file().pages[b] || duo.file().pages[b] is None && (
                duo.faulty() || duo.file().gives[b].contains(mr@[b]))
                &&& forall|s: int| 0 <= s < mid_count(n as int) ==> #[trigger] mid_at(mr@, top@, s, t.mids@[s]@)
            },
            r is Err ==> duo.faulty() || exists|s: int| 0 <= s < mid_count(n as int) && #[trigger] lost(duo.file(), mid_block(s, word_at(top@, s) as int), word_at(top@, s)),
    {
        proof {
            duo.lemma_quiet();
            lemma_inside(duo.count() as int, n as int);
        }
        let ghost v = duo.file();
        let k = ((n + 507) / LOW + 1019) / MID;
        let mut mids: Vec<Vec<u8>> = Vec::new();
        let ghost mut mr: Pgs = v.pages;
        let mut i: u64 = 0;
        while i < k
            invariant
                i <= k == mid_count(n as int) <= 1020,
                duo.inv(),
                !duo.dead(),
                v == duo.file(),
                lens(v, duo.count()),
                n <= MOST,
                top@.len() == PAGE,
                forall|s: int, e: int| 0 <= s < k ==> 0 <= #[trigger] mid_block(s, e) < duo.count(),
                mids@.len() == i,
                mr.len() == duo.count(),
                forall|b: int| 0 <= b < duo.count() ==> #[trigger] mr[b] == v.pages[b] || v.pages[b] is None && (duo.faulty() || v.gives[b].contains(
                    mr[b],
                )),
                forall|s: int| 0 <= s < i ==> #[trigger] mid_at(mr, top@, s, mids@[s]@),
            decreases k - i,
        {
            let e = get_word(&top, i as usize);
            let ghost r0 = mr;
            let c = if e == 0 {
                blank_exec()
            } else {
                let b = mid_block_exec(i, e);
                let ghost z = mid_block(i as int, e as int);
                assert(0 <= z < duo.count());
                let c = match duo.read(b) {
                    Ok(c) => c,
                    Err(x) => {
                        assert(duo.faulty() || lost(v, mid_block(i as int, word_at(top@, i as int) as int), word_at(top@, i as int)));
                        return Err(x);
                    },
                };
                if get_word(&c, 1022) != e {
                    assert(duo.faulty() || v.gives[z].contains(Some(c@)));
                    assert(duo.faulty() || lost(v, mid_block(i as int, word_at(top@, i as int) as int), word_at(top@, i as int)));
                    return Err(PageError::Corrupt);
                }
                proof {
                    mr = mr.update(z, Some(c@));
                }
                c
            };
            mids.push(c);
            proof {
                assert forall|s: int| 0 <= s < i + 1 implies #[trigger] mid_at(mr, top@, s, mids@[s]@) by {
                    if s < i {
                        assert(mid_at(r0, top@, s, mids@[s]@));
                        lemma_apart(0, 0, 0, 0, s, i as int, word_at(top@, s) as int, e as int);
                    }
                }
            }
            i += 1;
        }
        Ok((Tree { n, top, mids, lows: Ghost(Seq::empty()), cache: Cache::new(PAGES, Ghost(clean_lows(Seq::empty(), duo.faulty()))) }, Ghost(mr)))
    }
}

/// `r` is what `v` holds, and where that is nothing, what a read found.
pub open spec fn as_read(v: PagesView, r: Pgs, faulty: bool) -> bool {
    &&& r.len() == v.pages.len()
    &&& forall|b: int|
        0 <= b < r.len() ==> #[trigger] r[b] == v.pages[b] || v.pages[b] is None && (faulty || v.gives[b].contains(r[b]))
}

/// The tables `b` of `n` pages say what `a` says of the first `n0`, and of the others that they were never written.
pub open spec fn widened(a: Maps, b: Maps, n0: int, n: int) -> bool {
    forall|p: int| #![trigger b.page_ver(p)] #![trigger b.tail(p)]
        0 <= p < n ==> if p < n0 {
            b.page_ver(p) == a.page_ver(p) && b.tail(p) == a.tail(p)
        } else {
            b.page_ver(p) == 0
        }
}

/// A table of pages is missing.
pub open spec fn lost_low(v: PagesView, m: Maps, n: int) -> bool {
    exists|t: int| 0 <= t < low_count(n) && #[trigger] lost(v, low_block(t, m.low_ver(t) as int), m.low_ver(t))
}

/// Table `t` was read, `c0`, and its copy `c1` without what it says of pages from `n0` on is in the draft.
proof fn lemma_low_read(
    om: Maps,
    n0: int,
    n: int,
    t: int,
    e: u32,
    r0: Pgs,
    r1: Pgs,
    al0: Seq<Seq<u8>>,
    c0: Seq<u8>,
    nl0: Seq<Seq<u8>>,
    c1: Seq<u8>,
    x: u32,
)
    requires
        0 <= n0 <= n,
        n0 <= page_count(r0.len() as int),
        0 <= t < low_count(n0),
        al0.len() == t,
        nl0.len() == low_count(n),
        c0.len() == PAGE,
        c1.len() == PAGE,
        e == om.low_ver(t),
        e != 0,
        vers(c0) == e,
        r1 == r0.update(low_block(t, e as int), Some(c0)),
        forall|y: int| 0 <= y < 1016 ==> #[trigger] word_at(c1, y) == if y < 508 && 508 * t + y >= n0 {
            0
        } else {
            word_at(c0, y)
        },
        forall|s: int| 0 <= s < mid_count(n0) ==> #[trigger] mid_at(r0, om.top, s, om.mids[s]),
        forall|u: int| 0 <= u < t ==> is_at(r0, low_block(u, om.low_ver(u) as int), om.low_ver(u), #[trigger] al0[u]),
        forall|u: int, x: int| 0 <= u < t && 0 <= x < 1016 ==> #[trigger] word_at(nl0[u], x) == if x < 508 && 508 * u + x >= n0 {
            0
        } else {
            word_at(al0[u], x)
        },
    ensures
        ({
            let al = al0.push(c0);
            let nl = nl0.update(t, with_word(c1, 1022, x));
            &&& forall|s: int| 0 <= s < mid_count(n0) ==> #[trigger] mid_at(r1, om.top, s, om.mids[s])
            &&& forall|u: int| 0 <= u < t + 1 ==> is_at(r1, low_block(u, om.low_ver(u) as int), om.low_ver(u), #[trigger] al[u])
            &&& forall|u: int, x: int| 0 <= u < t + 1 && 0 <= x < 1016 ==> #[trigger] word_at(nl[u], x) == if x < 508 && 508 * u + x >= n0 {
                0
            } else {
                word_at(al[u], x)
            }
        }),
{
    hide(low_block);
    hide(mid_block);
    let al = al0.push(c0);
    let nl = nl0.update(t, with_word(c1, 1022, x));
    lemma_with_word(c1, 1022, x);
    lemma_inside(r0.len() as int, n0);
    assert(0 <= low_block(t, e as int) < r0.len());
    assert forall|s: int| 0 <= s < mid_count(n0) implies #[trigger] mid_at(r1, om.top, s, om.mids[s]) by {
        assert(mid_at(r0, om.top, s, om.mids[s]));
        lemma_apart(0, 0, t, 0, s, 0, e as int, om.mid_ver(s) as int);
    }
    assert forall|u: int| 0 <= u < t + 1 implies is_at(r1, low_block(u, om.low_ver(u) as int), om.low_ver(u), #[trigger] al[u]) by {
        if u < t {
            assert(is_at(r0, low_block(u, om.low_ver(u) as int), om.low_ver(u), al0[u]));
            lemma_apart(0, 0, t, u, 0, 0, e as int, om.low_ver(u) as int);
        }
    }
    assert forall|u: int, x: int| 0 <= u < t + 1 && 0 <= x < 1016 implies #[trigger] word_at(nl[u], x) == if x < 508 && 508 * u + x >= n0 {
        0
    } else {
        word_at(al[u], x)
    } by {
        if u < t {
            assert(al[u] == al0[u]);
            assert(nl[u] == nl0[u]);
        }
    }
}

/// Reads every table of `was` once and writes it anew, for `n` pages, so that all that is found there is durable. None of it counts before a
/// root says so.
pub fn renew<D: Disk>(
    duo: &mut Duo<D>,
    was: &Tree,
    n: u64,
    g: u32,
    Ghost(mr): Ghost<Pgs>,
    Ghost(d0): Ghost<DiskState>,
    Ghost(q): Ghost<spec_fn(Image) -> bool>,
) -> (r: Result<(Tree, Ghost<Maps>, Ghost<Pgs>), PageError>)
    requires
        !old(duo).dead(),
        along(*old(duo), *old(duo), d0, q),
        1 <= g <= 0x7fff_ffff,
        was.n <= n <= page_count(old(duo).count() as int),
        was.top@.len() == PAGE,
        was.mids@.len() == mid_count(was.n as int),
        as_read(old(duo).file(), mr, old(duo).faulty()),
        forall|s: int| 0 <= s < mid_count(was.n as int) ==> #[trigger] mid_at(mr, was.top@, s, was.mids@[s]@),
        open_to(q, 1 + old(duo).n(), was.maps(), was.n as int, n as int, Map::empty()),
    ensures
        along(*old(duo), *final(duo), d0, q),
        calls(old(duo).dev(), final(duo).dev()) <= low_count(was.n as int) + mid_count(n as int) + 1,
        r is Err ==> old(duo).faulty() || lost_low(old(duo).file(), was.maps(), was.n as int),
        r is Ok ==> !final(duo).dead(),
        r matches Ok((t, a, r1)) ==> {
            &&& t.n == n
            &&& t.maps().held(final(duo).file().pages, n as int)
            &&& t.cache.clean() == clean_lows(t.lows@, old(duo).faulty())
            &&& forall|y: int| 0 <= y < final(duo).count() && final(duo).file().pages[y] is Some ==> #[trigger] final(duo).file().settled[y]
            &&& but(old(duo).file(), final(duo).file(), spare(was.maps(), was.n as int, Map::empty()))
            &&& as_read(old(duo).file(), r1@, old(duo).faulty())
            &&& a@.top == was.top@
            &&& a@.mids == was.maps().mids
            &&& a@.held(r1@, was.n as int)
            &&& widened(a@, t.maps(), was.n as int, n as int)
        },
{
    let ghost o = *duo;
    let ghost v0 = duo.file();
    let ghost om = was.maps();
    let ghost n0 = was.n as int;
    let ghost w = spare(om, n0, Map::<u64, Seq<u8>>::empty());
    let ghost all = Seq::new(low_count(n as int) as nat, |t: int| blank());
    proof {
        duo.lemma_quiet();
        lemma_inside(duo.count() as int, n as int);
        lemma_inside(duo.count() as int, n0);
        lemma_blank();
    }
    let mut b = Tree::none(n, Ghost(duo.faulty()));
    let mut dm = Table::new();
    let ghost mut vl: Seq<u32> = Seq::new(low_count(n as int) as nat, |t: int| 0u32);
    let ghost mut nl: Seq<Seq<u8>> = all;
    let ghost mut al: Seq<Seq<u8>> = Seq::empty();
    let ghost mut r1 = mr;
    let k = (was.n + 507) / LOW;
    let mut t: u64 = 0;
    proof {
        lemma_none(b, n as int);
        assert forall|s: int| 0 <= s < mid_count(n0) implies (#[trigger] om.mids[s]).len() == PAGE && mid_at(mr, om.top, s, om.mids[s]) by {
            assert(mid_at(mr, was.top@, s, was.mids@[s]@));
        }
    }
    while t < k
        invariant
            t <= k == low_count(n0) <= low_count(n as int) <= 1_040_400,
            o == *old(duo),
            v0 == o.file(),
            lens(v0, o.count()),
            n0 == was.n <= n,
            n <= page_count(o.count() as int),
            om == was.maps(),
            was.mids@.len() == mid_count(n0),
            sized(om, n0),
            w == spare(om, n0, Map::<u64, Seq<u8>>::empty()),
            b.n == n,
            sized(b.maps(), n as int),
            b.mids@.len() == mid_count(n as int),
            forall|u: int| 0 <= u < low_count(n as int) ==> #[trigger] b.maps().low_ver(u) == 0,
            1 <= g <= 0x7fff_ffff,
            open_to(q, 1 + o.n(), om, n0, n as int, Map::empty()),
            !duo.dead(),
            along(o, *duo, d0, q),
            calls(o.dev(), duo.dev()) <= t,
            lens(duo.file(), o.count()),
            but(v0, duo.file(), w),
            dm.inv(),
            dm@.len() <= t,
            drafted(b.maps(), n as int, duo.file().pages, vl, nl, dm@),
            as_read(v0, r1, o.faulty()),
            forall|s: int| 0 <= s < mid_count(n0) ==> #[trigger] mid_at(r1, om.top, s, om.mids[s]),
            al.len() == t,
            forall|u: int| 0 <= u < t ==> is_at(r1, low_block(u, om.low_ver(u) as int), om.low_ver(u), #[trigger] al[u]),
            forall|u: int, x: int| 0 <= u < t && 0 <= x < 1016 ==> #[trigger] word_at(nl[u], x) == if x < 508 && 508 * u + x >= n0 {
                0
            } else {
                word_at(al[u], x)
            },
            forall|u: int| t <= u < low_count(n as int) ==> #[trigger] nl[u] == blank(),
        decreases k - t,
    {
        let s = (t / MID) as usize;
        let ghost (al0, nl0, r0, f0, vl0) = (al, nl, r1, duo.file(), vl);
        proof {
            lemma_t_mid(n0, t as int);
            lemma_next_block(om, n0, t as int, 0, g);
            assert(om.mids[s as int] == was.mids@[s as int]@);
        }
        let e = get_word(&was.mids[s], (t % MID) as usize);
        if e == 0 {
            proof {
                lemma_blank();
                al = al.push(blank());
                assert forall|u: int, x: int| 0 <= u < t + 1 && 0 <= x < 1016 implies #[trigger] word_at(nl[u], x) == if x < 508 && 508 * u + x
                    >= n0 {
                    0
                } else {
                    word_at(al[u], x)
                } by {
                    if u < t {
                        assert(al[u] == al0[u]);
                        assert(word_at(nl0[u], x) == word_at(nl[u], x));
                    }
                }
            }
        } else {
            let z = low_block_exec(t, e);
            let ghost zz = low_block(t as int, e as int);
            proof {
                lemma_inside(o.count() as int, n0);
                assert(0 <= zz < o.count());
                assert(om.uses(n0, zz)) by {
                    assert(om.low_ver(t as int) == e);
                }
                lemma_used_not_spare(om, n0, zz);
                assert(!w(zz));
            }
            let mut c = match duo.read(z) {
                Ok(c) => c,
                Err(x) => {
                    assert(duo.faulty() || lost(v0, low_block(t as int, om.low_ver(t as int) as int), om.low_ver(t as int)));
                    return Err(x);
                },
            };
            let ghost c0 = c@;
            if get_word(&c, 1022) != e {
                assert(duo.faulty() || v0.gives[zz].contains(Some(c@)));
                assert(duo.faulty() || lost(v0, low_block(t as int, om.low_ver(t as int) as int), om.low_ver(t as int)));
                return Err(PageError::Corrupt);
            }
            proof {
                r1 = r1.update(zz, Some(c0));
                al = al.push(c0);
            }
            if was.n - t * LOW < LOW {
                mask(&mut c, (was.n - t * LOW) as usize);
            }
            let ghost c1 = c@;
            let r = put_low(duo, &b, t, c, e, g, &mut dm, Ghost(vl), Ghost(nl), Ghost(d0), Ghost(q));
            if r.is_err() {
                return Err(PageError::Io);
            }
            proof {
                duo.lemma_quiet();
                let x = after(e, g) as u32;
                lemma_with_word(c1, 1022, x);
                vl = vl.update(t as int, x);
                nl = nl.update(t as int, with_word(c1, 1022, x));
                let f2 = duo.file();
                lemma_spare_low(om, n0, Map::empty(), t as int, x as int);
                lemma_sole_but(f0, f2, low_block(t as int, x as int), w);
                lemma_but_trans(v0, f0, f2, w);
                lemma_low_read(om, n0, n as int, t as int, e, r0, r1, al0, c0, nl0, c1, x);
            }
        }
        t += 1;
    }
    let ghost f2 = duo.file();
    let ghost r2 = f2.pages;
    proof {
        assert forall|s: int| 0 <= s < mid_count(n as int) implies #[trigger] mid_at(r2, b.top@, s, b.maps().mids[s]) by {
            assert(b.mids@[s]@ == b.maps().mids[s]);
        }
    }
    proof {
        lemma_fewer(dm@, mid_count(n as int) as nat);
    }
    let r = put_mids(duo, &b, was, dm, g, Ghost(vl), Ghost(nl), Ghost(d0), Ghost(q));
    match r {
        Err(_) => Err(PageError::Io),
        Ok(d) => {
            proof {
                duo.lemma_quiet();
                lemma_but_trans(v0, f2, duo.file(), w);
            }
            b.take(d);
            b.cache = Cache::new(PAGES, Ghost(clean_lows(b.lows@, duo.faulty())));
            let ghost a = Maps { top: om.top, mids: om.mids, lows: al };
            proof {
                assert forall|s: int| 0 <= s < mid_count(n0) implies is_at(r1, mid_block(s, a.mid_ver(s) as int), a.mid_ver(s), #[trigger] a.mids[s]) by {
                    assert(mid_at(r1, om.top, s, om.mids[s]));
                }
                assert forall|t: int| 0 <= t < low_count(n0) implies is_at(r1, low_block(t, a.low_ver(t) as int), a.low_ver(t), #[trigger] a.lows[t]) by {
                    assert(a.low_ver(t) == om.low_ver(t));
                    assert(is_at(r1, low_block(t, om.low_ver(t) as int), om.low_ver(t), al[t]));
                }
                let m = b.maps();
                assert(m.lows == nl);
                lemma_blank();
                assert forall|p: int| #![trigger m.page_ver(p)] #![trigger m.tail(p)] 0 <= p < n implies if p < n0 {
                    m.page_ver(p) == a.page_ver(p) && m.tail(p) == a.tail(p)
                } else {
                    m.page_ver(p) == 0
                } by {
                    let (t, x) = (p / 508, p % 508);
                    assert(0 <= t < low_count(n as int));
                    if t < k {
                        assert(word_at(nl[t], x) == if 508 * t + x >= n0 { 0 } else { word_at(al[t], x) });
                        assert(word_at(nl[t], 508 + x) == word_at(al[t], 508 + x));
                    } else {
                        assert(nl[t] == blank());
                    }
                }
            }
            Ok((b, Ghost(a), Ghost(r1)))
        },
    }
}

proof fn lemma_none(b: Tree, n: int)
    requires
        0 <= n <= MOST,
        b.top@ == blank(),
        b.mids@.len() == mid_count(n),
        forall|s: int| 0 <= s < mid_count(n) ==> (#[trigger] b.mids@[s])@ == blank(),
    ensures
        sized(b.maps(), n),
        forall|u: int| 0 <= u < low_count(n) ==> #[trigger] b.maps().low_ver(u) == 0,
{
    lemma_blank();
    assert forall|s: int| 0 <= s < mid_count(n) implies #[trigger] b.maps().mids[s] == blank() by {
        assert(b.maps().mids[s] == b.mids@[s]@);
    }
    assert forall|u: int| 0 <= u < low_count(n) implies #[trigger] b.maps().low_ver(u) == 0 by {
        lemma_t_mid(n, u);
        assert(b.maps().mids[u / 1020] == blank());
    }
}

proof fn lemma_used_not_spare(m: Maps, n: int, b: int)
    requires
        0 <= n,
        m.uses(n, b),
    ensures
        !spare(m, n, Map::empty())(b),
{
}

/// A read of block `b` may not find version `e`.
pub open spec fn lost(v: PagesView, b: int, e: u32) -> bool {
    e != 0 && exists|y: Option<Seq<u8>>| #[trigger] v.gives[b].contains(y) && !(y matches Some(c) && vers(c) == e)
}

} // verus!
