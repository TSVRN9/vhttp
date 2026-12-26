//! The seams: the traits by which one layer sees the layer below, so each is proved against a trait and composed later.
//! `Kv` (offered by the B-tree on the pager to the transaction layer) and `KvTxn` (one open transaction). Crash safety crosses a seam as a `History`: for every moment, what a crash then recovers to.
#[cfg(verus_only)]
use crate::serial::lookup;
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::bytes::*;

verus! {

/// For each state the devices have been in, oldest first, the abstract states recovery may return after a crash there;
/// `None` is an image recovery rejects.
pub type History<S> = Seq<ISet<Option<S>>>;

/// Recovery has an outcome, as at every moment of a real device. A record of empty sets would meet every "whatever it
/// returns" below and say nothing.
pub open spec fn possible<S>(a: ISet<Option<S>>) -> bool {
    exists|r: Option<S>| #[trigger] a.contains(r)
}

/// A crash now returns `s`, whatever it leaves of the devices.
pub open spec fn durable<S>(h: History<S>, s: S) -> bool {
    h.len() > 0 && h.last().contains(Some(s)) && forall|r: Option<S>| #[trigger] h.last().contains(r) ==> r == Some(s)
}

/// From `h0` to `h1`, a crash at any moment returns `old` or `new`.
pub open spec fn atomic<S>(h0: History<S>, h1: History<S>, old: S, new: S) -> bool {
    &&& h0.len() <= h1.len()
    &&& forall|k: int| 0 <= k < h0.len() ==> #[trigger] h1[k] == h0[k]
    &&& forall|k: int| h0.len() <= k < h1.len() ==> possible(#[trigger] h1[k])
    &&& forall|k: int, r: Option<S>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) ==> r == Some(old) || r == Some(new)
}

/// What is wrong with a block that was read.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Harm {
    /// The device gave nothing.
    Unreadable,
    /// The checksum does not fit, or a sound block is not the version it should be: lost, old, or from elsewhere.
    Wrong,
}

/// Where a file is damaged. A page is numbered as the pager does, not by its block; a table by the first page it speaks of, and all it
/// speaks of are lost with it.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Place {
    Page(u64),
    Table(u64),
    /// The table that says where the tables are, a block for each 2 GB: all pages are lost with it.
    Index,
    /// The layer that failed did not say.
    Unsaid,
}

#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub struct Damage {
    pub place: Place,
    pub kind: Harm,
}

impl Place {
    /// It is page `p` that is damaged, or the table that says where `p` is.
    pub open spec fn is_of(self, p: u64) -> bool {
        self == Place::Page(p) || self == Place::Table((p / 508 * 508) as u64)
    }
}

impl DbError {
    /// If this blames what is stored, then page `p` or its table.
    pub open spec fn blames(self, p: u64) -> bool {
        &&& self matches DbError::Read(w) ==> w.is_of(p)
        &&& self matches DbError::Corrupt(w) ==> w.is_of(p)
    }
}

/// Why an operation did not happen. After `Io` from a mutating call the object is dead (its outcome is unknown until
/// the database is opened again); the others change nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DbError {
    Io,
    /// The device gave nothing for this block; what is stored is as it was.
    Read(Place),
    /// This block is not as it was committed.
    Corrupt(Place),
    Full,
    TooBig,
    Conflict,
    /// The device is lent out for a flush, and what was asked for is not in memory. Ask again when it is back.
    Busy,
}

/// One step of a scrub, a look at what the device holds beside all other work.
pub struct Scrub {
    /// Where the next one begins; `None`: that was the last page in use.
    pub next: Option<u64>,
    /// What is not as it was committed.
    pub bad: Vec<Damage>,
    /// How many of the pages are in the log since the last checkpoint. Of them only what is in memory was looked at: their place in the file does not
    /// count yet, and the log's blocks are not read.
    pub logged: u64,
    /// The pages, as they were found.
    pub got: Ghost<Map<u64, Bytes>>,
}

/// One write as code: `Some(v)` puts, `None` deletes.
pub type WriteV = (Vec<u8>, Option<Vec<u8>>);

pub open spec fn write_view(w: WriteV) -> Write {
    (
        w.0@,
        match w.1 {
            Some(v) => Some(v@),
            None => None,
        },
    )
}

pub open spec fn writes_view(ws: Seq<WriteV>) -> Seq<Write> {
    ws.map_values(|w: WriteV| write_view(w))
}

pub open spec fn pairs_view(s: Seq<(Vec<u8>, Vec<u8>)>) -> Seq<(Bytes, Bytes)> {
    s.map_values(|p: (Vec<u8>, Vec<u8>)| (p.0@, p.1@))
}

/// The value of an entry in a list, or a stand-in for it.
pub trait Shown: Sized {
    /// It may stand for `v`.
    spec fn shows(&self, v: Bytes) -> bool;

    fn of(v: Vec<u8>) -> (r: Self)
        ensures
            r.shows(v@),
    ;
}

impl Shown for Vec<u8> {
    open spec fn shows(&self, v: Bytes) -> bool {
        self@ == v
    }

    fn of(v: Vec<u8>) -> (r: Self) {
        v
    }
}

/// A value that lies with its key, or the word that it is long and lies elsewhere: `get` reads it. So a walk over keys pays for
/// no value that nobody asked for.
pub enum Slot {
    Here(Vec<u8>),
    Long,
}

impl Shown for Slot {
    open spec fn shows(&self, v: Bytes) -> bool {
        self matches Slot::Here(b) ==> b@ == v
    }

    fn of(v: Vec<u8>) -> (r: Self) {
        Slot::Here(v)
    }
}

/// The entries of `m` at the keys listed.
pub open spec fn filled<V>(rows: Seq<(Vec<u8>, V)>, m: KvMap) -> Seq<(Bytes, Bytes)> {
    rows.map_values(|r: (Vec<u8>, V)| (r.0@, m[r.0@]))
}

/// `rows` lists, in key order and each once, exactly the entries of `m` in the range; `is_scan` where values may be left out.
pub open spec fn is_rows<V: Shown>(rows: Seq<(Vec<u8>, V)>, m: KvMap, lo: Bytes, hi: Option<Bytes>) -> bool {
    &&& is_scan(filled(rows, m), m, lo, hi)
    &&& forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).1.shows(m[rows[i].0@])
}

/// With all values there it is `is_scan`.
pub proof fn lemma_rows_scan(rows: Seq<(Vec<u8>, Vec<u8>)>, m: KvMap, lo: Bytes, hi: Option<Bytes>)
    ensures
        is_rows(rows, m, lo, hi) <==> is_scan(pairs_view(rows), m, lo, hi),
{
    let (s, t) = (filled(rows, m), pairs_view(rows));
    if is_rows(rows, m, lo, hi) {
        assert forall|i: int| 0 <= i < rows.len() implies s[i] == t[i] by {
            assert(rows[i].1.shows(m[rows[i].0@]));
        }
        assert(s =~= t);
    }
    if is_scan(t, m, lo, hi) {
        assert forall|i: int| 0 <= i < rows.len() implies s[i] == t[i] && (#[trigger] rows[i]).1.shows(m[rows[i].0@]) by {
            assert(m.contains_pair(t[i].0, t[i].1));
        }
        assert(s =~= t);
    }
}

/// Where a list ends that goes on at `next`, in a read up to `to`.
pub open spec fn ends(next: Option<Vec<u8>>, to: Option<Bytes>) -> Option<Bytes> {
    match next {
        Some(n) => Some(n@),
        None => to,
    }
}

/// `next` is where a read of `[from, to)` goes on: after `from`, and before the end.
pub open spec fn goes_on(next: Option<Vec<u8>>, from: Bytes, to: Option<Bytes>) -> bool {
    next matches Some(n) ==> lex_lt(from, n@) && (to matches Some(t) ==> lex_lt(n@, t))
}

/// Entries from some key on, as many as came at once, and the key to go on from; `None` when these are the last. `pages` counts
/// the pages read to find them, without those of a long value.
pub struct Chunk {
    pub rows: Vec<(Vec<u8>, Vec<u8>)>,
    pub next: Option<Vec<u8>>,
    pub pages: Ghost<nat>,
}

/// The same without the long values, and how many pages were read for it.
pub struct Outline {
    pub rows: Vec<(Vec<u8>, Slot)>,
    pub next: Option<Vec<u8>>,
    pub pages: Ghost<nat>,
}

/// More bytes than the entries `s` take where they are listed.
pub open spec fn heft(s: Seq<(Bytes, Bytes)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        heft(s.drop_last()) + s.last().0.len() + s.last().1.len() + 21
    }
}

/// The least `heft` of a page of entries.
pub const FILL: usize = 1022;

/// The rows up to the `n`-th are those before its key.
pub proof fn lemma_rows_cut<V: Shown>(rows: Seq<(Vec<u8>, V)>, m: KvMap, lo: Bytes, hi: Option<Bytes>, n: int)
    requires
        is_rows(rows, m, lo, hi),
        0 < n < rows.len(),
    ensures
        is_rows(rows.take(n), m, lo, Some(rows[n].0@)),
        in_range(rows[n].0@, lo, hi),
        lex_lt(lo, rows[n].0@),
{
    let s = filled(rows, m);
    let t = filled(rows.take(n), m);
    let k = rows[n].0@;
    assert(t =~= s.take(n));
    assert(s[n].0 == k);
    assert(in_range(s[n].0, lo, hi) && in_range(s[0].0, lo, hi));
    assert(lex_lt(s[0].0, s[n].0));
    if lo != s[0].0 {
        lemma_lex_trans(lo, s[0].0, k);
    }
    assert forall|i: int, j: int| #![trigger t[i], t[j]] 0 <= i < j < t.len() implies lex_lt(t[i].0, t[j].0) by {
        assert(t[i] == s[i] && t[j] == s[j]);
    }
    assert forall|i: int| 0 <= i < t.len() implies in_range((#[trigger] t[i]).0, lo, Some(k)) && m.contains_pair(t[i].0, t[i].1) by {
        assert(t[i] == s[i]);
        assert(lex_lt(s[i].0, s[n].0));
    }
    assert forall|x: Bytes| #[trigger] m.contains_key(x) && in_range(x, lo, Some(k)) implies exists|i: int|
        0 <= i < t.len() && (#[trigger] t[i]).0 == x by {
        if let Some(h) = hi {
            lemma_lex_trans(x, k, h);
        }
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == x;
        lemma_lex_irrefl(x);
        if i > n {
            assert(lex_lt(s[n].0, s[i].0));
            lemma_lex_trans(x, k, x);
        }
        assert(t[i].0 == x);
    }
    assert forall|i: int| 0 <= i < n implies (#[trigger] rows.take(n)[i]).1.shows(m[rows.take(n)[i].0@]) by {
        assert(rows.take(n)[i] == rows[i]);
    }
}

/// What `Kv::append` returns.
pub struct Appended {
    pub flushed: bool,
    /// What each write replaced. Whoever keeps old versions need not look first for what the writes find anyway.
    pub olds: Vec<Option<Vec<u8>>>,
}

pub open spec fn was(o: Option<Vec<u8>>) -> Option<Bytes> {
    match o {
        Some(v) => Some(v@),
        None => None,
    }
}

/// `olds[i]` is what the key of `ws[i]` held just before that write.
pub open spec fn replaced(olds: Seq<Option<Vec<u8>>>, m: KvMap, ws: Seq<Write>) -> bool {
    &&& olds.len() == ws.len()
    &&& forall|i: int| 0 <= i < olds.len() ==> was(#[trigger] olds[i]) == lookup(apply(m, ws.take(i)), ws[i].0)
}

/// An ordered map on disk whose one mutation is an atomic batch. Batches are visible at once and become durable together, with
/// `sync`. Single-threaded; transactions are the layer above.
pub trait Kv: Sized {
    spec fn wf(&self) -> bool;

    spec fn view(&self) -> KvMap;

    /// What a crash returns to: the map after the last batch known durable.
    spec fn synced(&self) -> KvMap;

    spec fn hist(&self) -> History<KvMap>;

    spec fn dead(&self) -> bool;

    /// The device while it is out for a flush, with the batches that wait for it.
    type Loan;

    /// What is lent. Meanwhile everything said here is as when it left: the flush counts from `land` on. What is in memory can be read, and
    /// nothing be appended.
    spec fn lent(&self) -> Option<Self::Loan>;

    /// `l` can be flushed.
    spec fn ready(l: Self::Loan) -> bool;

    /// A `flush` that worked, or did not, made `b` of `a`.
    spec fn flushed(a: Self::Loan, b: Self::Loan, ok: bool) -> bool;

    /// The devices below may fail. They are the only reason for a read to.
    spec fn faulty(&self) -> bool;

    /// What was settled when the store was made or opened and no call changes, for whoever knows what is below: here it is only passed on.
    type Made;

    spec fn made(&self) -> Self::Made;

    /// There is room for the batch `ws` now. `append` refuses no batch that fits.
    spec fn fits(&self, ws: Seq<Write>) -> bool;

    /// Pages that nothing committed uses.
    spec fn spare(&self) -> int;

    /// The most pages that the batch `ws` changes in the map `m`.
    spec fn needs(m: KvMap, ws: Seq<Write>) -> nat;

    proof fn lemma_wf(&self)
        requires
            self.wf(),
            !self.dead(),
        ensures
            durable(self.hist(), self.synced()),
    ;

    fn get(&self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>)
        requires
            self.wf(),
            !self.dead(),
        ensures
            r matches Ok(None) ==> !self.view().contains_key(k@),
            r matches Ok(Some(v)) ==> self.view().contains_pair(k@, v@),
            r is Err ==> self.faulty() || self.lent() is Some,
    ;

    /// The entries with keys in `[lo, hi)`, in order.
    fn scan(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            self.wf(),
            !self.dead(),
        ensures
            r matches Ok(s) ==> is_scan(pairs_view(s@), self.view(), lo@, opt_view(hi)),
            r is Err ==> self.faulty() || self.lent() is Some,
    ;

    /// The most pages that a `chunk` reads: two paths from the root to a leaf.
    spec fn deep(&self) -> nat;

    /// A page of entries begins at `k`.
    spec fn edge(&self, k: Bytes) -> bool;

    /// The entries from `from` up to `to`, at most `most`, those that one search finds: at least one if there is one. It reads
    /// `deep` pages at most, and unless it was `most` that ended it, it goes on at an `edge`; from one edge to the next are
    /// `FILL` bytes of entries at least. So a walk of `n` entries of `w` bytes takes at most `2 + 2 * n / most + w / FILL` calls
    /// (`walk::lemma_walk`). No page is read for a long value.
    fn chunk(&self, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Outline, DbError>)
        requires
            self.wf(),
            !self.dead(),
            most > 0,
        ensures
            r matches Ok(c) ==> {
                &&& is_rows(c.rows@, self.view(), from@, ends(c.next, opt_view(to)))
                &&& goes_on(c.next, from@, opt_view(to))
                &&& c.next is Some ==> c.rows@.len() > 0
                &&& c.rows@.len() <= most
                &&& c.pages@ <= self.deep()
                &&& c.next is Some && c.rows@.len() < most ==> self.edge(c.next->0@) && (self.edge(from@) ==> heft(
                    filled(c.rows@, self.view()),
                ) >= FILL)
            },
            r is Err ==> self.faulty() || self.lent() is Some,
    ;

    /// All of `ws` or none of it. An `Err` that is not `Io` changed nothing. After `Ok` a crash returns to where it did before;
    /// but if there was no room to remember one more batch, all the batches before this one were made durable (`flushed`).
    fn append(&mut self, ws: &Vec<WriteV>) -> (r: Result<Appended, DbError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).wf(),
            final(self).lent() is None,
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            // `Full` and `TooBig` are true whatever the device does, and every other error is the device's
            r matches Err(e) ==> {
                &&& e is Full ==> old(self).spare() <= Self::needs(old(self).view(), writes_view(ws@))
                &&& if e is Full || e is TooBig {
                    !old(self).fits(writes_view(ws@))
                } else {
                    old(self).faulty()
                }
            },
            atomic(old(self).hist(), final(self).hist(), old(self).synced(), old(self).view()),
            r matches Ok(a) ==> {
                &&& !final(self).dead()
                &&& final(self).view() == apply(old(self).view(), writes_view(ws@))
                &&& replaced(a.olds@, old(self).view(), writes_view(ws@))
                &&& a.flushed ==> final(self).synced() == old(self).view()
                &&& !a.flushed ==> final(self).synced() == old(self).synced() && final(self).hist() == old(self).hist()
            },
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead()
                ||| {
                    &&& !(e is Io) && !final(self).dead()
                    &&& final(self).view() == old(self).view()
                    &&& final(self).synced() == old(self).synced()
                    &&& final(self).hist() == old(self).hist()
                    &&& final(self).spare() == old(self).spare()
                    &&& forall|b: Seq<Write>| #[trigger] final(self).fits(b) == old(self).fits(b)
                }
            },
    ;

    /// Makes every batch durable, all at once: a crash meanwhile returns to `synced` or to `view`, to nothing between.
    fn sync(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).wf(),
            final(self).lent() is None,
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            forall|b: Seq<Write>| #[trigger] final(self).fits(b) == old(self).fits(b),
            final(self).spare() == old(self).spare(),
            atomic(old(self).hist(), final(self).hist(), old(self).synced(), old(self).view()),
            r is Ok ==> {
                &&& !final(self).dead()
                &&& final(self).view() == old(self).view()
                &&& final(self).synced() == old(self).view()
            },
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
    ;

    /// What a step of a scrub from `from` on says of what is committed: each page it covers is in the list, or was read as it should be.
    spec fn scrubbed(&self, from: u64, s: Scrub) -> bool;

    /// The next `n` pages in use from `from` on, read from the device and not from memory. Begin with 0, and go on with `next`; between two steps
    /// anything else may be done. A list that is not empty is only of a device that may fail.
    fn check(&self, from: u64, n: u64) -> (r: Scrub)
        requires
            self.wf(),
            !self.dead(),
            self.lent() is None,
        ensures
            self.scrubbed(from, r),
            r.bad@.len() > 0 ==> self.faulty(),
    ;

    /// Keeps about `pages` pages in memory from now on, if it keeps any.
    fn keep(&self, pages: usize);

    fn is_lent(&self) -> (r: bool)
        ensures
            r == (self.lent() is Some),
    ;

    /// `sync` in three parts, so that others can read while the drive flushes. `None`: nothing is lent, and `sync` does it.
    fn lend(&mut self) -> (r: Option<Self::Loan>)
        requires
            old(self).wf(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).wf(),
            !final(self).dead(),
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            final(self).view() == old(self).view(),
            final(self).synced() == old(self).synced(),
            final(self).hist() == old(self).hist(),
            final(self).spare() == old(self).spare(),
            forall|b: Seq<Write>| #[trigger] final(self).fits(b) == old(self).fits(b),
            final(self).lent() == r,
            r matches Some(l) ==> Self::ready(l),
    ;

    fn flush(l: &mut Self::Loan) -> (r: Result<(), DbError>)
        requires
            Self::ready(*old(l)),
        ensures
            Self::flushed(*old(l), *final(l), r is Ok),
            r matches Err(e) ==> e is Io,
    ;

    /// What `sync` promises, from here.
    fn land(&mut self, l: Self::Loan, r: Result<(), DbError>, from: Ghost<Self::Loan>)
        requires
            old(self).wf(),
            old(self).lent() == Some(from@),
            Self::flushed(from@, l, r is Ok),
            r matches Err(e) ==> e is Io,
        ensures
            !old(self).dead(),
            final(self).wf(),
            final(self).lent() is None,
            final(self).faulty() == old(self).faulty(),
            final(self).made() == old(self).made(),
            forall|b: Seq<Write>| #[trigger] final(self).fits(b) == old(self).fits(b),
            final(self).spare() == old(self).spare(),
            atomic(old(self).hist(), final(self).hist(), old(self).synced(), old(self).view()),
            r is Ok ==> {
                &&& !final(self).dead()
                &&& final(self).view() == old(self).view()
                &&& final(self).synced() == old(self).view()
            },
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
    ;
}

pub open spec fn pair_view(o: Option<(Vec<u8>, Vec<u8>)>) -> Option<(Bytes, Bytes)> {
    match o {
        Some((k, v)) => Some((k@, v@)),
        None => None,
    }
}

pub open spec fn opt_view(o: Option<&[u8]>) -> Option<Bytes> {
    match o {
        Some(b) => Some(b@),
        None => None,
    }
}

/// One open transaction as SQL sees it: a private map, read and written.
pub trait KvTxn: Sized {
    spec fn wf(&self) -> bool;

    /// What this transaction sees, its own writes included.
    spec fn view(&self) -> KvMap;

    fn get(&mut self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            r matches Ok(None) ==> !old(self).view().contains_key(k@),
            r matches Ok(Some(v)) ==> old(self).view().contains_pair(k@, v@),
    ;

    fn scan(&mut self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            r matches Ok(s) ==> is_scan(pairs_view(s@), old(self).view(), lo@, opt_view(hi)),
    ;

    /// The first entry at or after `from`.
    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            r matches Ok(o) ==> is_seek(pair_view(o), old(self).view(), from@),
    ;

    /// `Some(v)` puts, `None` deletes.
    fn write(&mut self, k: Vec<u8>, v: Option<Vec<u8>>) -> (r: Result<(), DbError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r is Ok ==> final(self).view() == apply1(old(self).view(), write_view((k, v))),
            r is Err ==> final(self).view() == old(self).view(),
    ;
}

} // verus!
