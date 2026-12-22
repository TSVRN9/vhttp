//! The seams: the traits by which one layer sees the layer below, so each is proved against a trait and composed later.
//! `PageStore` (offered by the disk layer), `Kv` (offered by the B-tree on a page store), `KvTxn` (offered by the
//! transaction layer to SQL). Crash safety crosses a seam as a `History`: for every moment, what a crash then recovers to.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::bytes::*;
#[allow(unused_imports)]
use crate::disk::*;

verus! {

/// For each state the disk has been in, oldest first, the abstract states recovery may return after a crash there;
/// `None` is an image recovery rejects.
pub type History<S> = Seq<ISet<Option<S>>>;

/// The disk's trace seen through a recovery function.
pub open spec fn history<S>(t: Seq<DiskState>, rec: spec_fn(Seq<Seq<u8>>) -> Option<S>) -> History<S> {
    Seq::new(t.len(), |k: int| recoveries(t[k], rec))
}

pub open spec fn recoveries<S>(d: DiskState, rec: spec_fn(Seq<Seq<u8>>) -> Option<S>) -> ISet<Option<S>> {
    ISet::new(|r: Option<S>| exists|img: Seq<Seq<u8>>| #[trigger] crash_image(d, img) && rec(img) == r)
}

/// A crash now returns `s`.
pub open spec fn durable<S>(h: History<S>, s: S) -> bool {
    h.len() > 0 && h.last() =~= iset![Some(s)]
}

/// From `h0` to `h1`, a crash at any moment returns `old` or `new`.
pub open spec fn atomic<S>(h0: History<S>, h1: History<S>, old: S, new: S) -> bool {
    &&& h0.len() <= h1.len()
    &&& forall|k: int| 0 <= k < h0.len() ==> #[trigger] h1[k] == h0[k]
    &&& forall|k: int, r: Option<S>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) ==> r == Some(old) || r == Some(new)
}

/// Why an operation did not happen. After `Io` from a mutating call the object is dead (its outcome is unknown until
/// the database is opened again); the others change nothing.
pub enum DbError {
    Io,
    Corrupt,
    Full,
    TooBig,
    Conflict,
}

pub type Page = Seq<u8>;

/// Pages updated many at a time, atomically, also across a crash.
pub trait PageStore: Sized {
    spec fn wf(&self) -> bool;

    /// The committed pages.
    spec fn pages(&self) -> Seq<Page>;

    spec fn hist(&self) -> History<Seq<Page>>;

    /// A commit failed: no method may be called.
    spec fn dead(&self) -> bool;

    proof fn lemma_wf(&self)
        requires
            self.wf(),
            !self.dead(),
        ensures
            durable(self.hist(), self.pages()),
            forall|i: int| 0 <= i < self.pages().len() ==> (#[trigger] self.pages()[i]).len() == BLOCK,
    ;

    fn page_count(&self) -> (n: u64)
        requires
            self.wf(),
        ensures
            n == self.pages().len(),
    ;

    fn read(&self, i: u64) -> (r: Result<Vec<u8>, DbError>)
        requires
            self.wf(),
            !self.dead(),
            i < self.pages().len(),
        ensures
            r matches Ok(b) ==> b@ == self.pages()[i as int],
    ;

    /// Most pages one `commit` takes.
    spec fn batch_max(&self) -> nat;

    fn commit(&mut self, ws: &Vec<(u64, Vec<u8>)>) -> (r: Result<(), DbError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            ws@.len() <= old(self).batch_max(),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(self).pages().len() && ws@[j].1@.len() == BLOCK,
        ensures
            final(self).wf(),
            final(self).batch_max() == old(self).batch_max(),
            atomic(old(self).hist(), final(self).hist(), old(self).pages(), put_pages(old(self).pages(), ws@)),
            r is Ok ==> !final(self).dead() && final(self).pages() == put_pages(old(self).pages(), ws@),
            r is Err ==> final(self).dead() && final(self).pages().len() == old(self).pages().len(),
    ;
}

/// `ws` written in order, a later write of a page winning.
pub open spec fn put_pages(p: Seq<Page>, ws: Seq<(u64, Vec<u8>)>) -> Seq<Page>
    decreases ws.len(),
{
    if ws.len() == 0 {
        p
    } else {
        put_pages(p, ws.drop_last()).update(ws.last().0 as int, ws.last().1@)
    }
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

/// An ordered map on disk whose one mutation is an atomic batch. Single-threaded; transactions are the layer above.
pub trait Kv: Sized {
    spec fn wf(&self) -> bool;

    spec fn view(&self) -> KvMap;

    spec fn hist(&self) -> History<KvMap>;

    spec fn dead(&self) -> bool;

    proof fn lemma_wf(&self)
        requires
            self.wf(),
            !self.dead(),
        ensures
            durable(self.hist(), self.view()),
    ;

    fn get(&self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>)
        requires
            self.wf(),
            !self.dead(),
        ensures
            r matches Ok(None) ==> !self.view().contains_key(k@),
            r matches Ok(Some(v)) ==> self.view().contains_pair(k@, v@),
    ;

    /// The entries with keys in `[lo, hi)`, in order.
    fn scan(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            self.wf(),
            !self.dead(),
        ensures
            r matches Ok(s) ==> is_scan(pairs_view(s@), self.view(), lo@, opt_view(hi)),
    ;

    /// All of `ws` or none of it, also across a crash. An `Err` that is not `Io` changed nothing.
    fn apply(&mut self, ws: &Vec<WriteV>) -> (r: Result<(), DbError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).wf(),
            atomic(old(self).hist(), final(self).hist(), old(self).view(), apply(old(self).view(), writes_view(ws@))),
            r is Ok ==> !final(self).dead() && final(self).view() == apply(old(self).view(), writes_view(ws@)),
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead()
                ||| !(e is Io) && !final(self).dead() && final(self).view() == old(self).view() && final(self).hist() == old(self).hist()
            },
    ;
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
