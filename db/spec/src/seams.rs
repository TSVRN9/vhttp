//! The seams: the traits by which one layer sees the layer below, so each is proved against a trait and composed later.
//! `Kv` (offered by the B-tree on the pager to the transaction layer) and `KvTxn` (one open transaction). Crash safety crosses a seam as a `History`: for every moment, what a crash then recovers to.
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

/// Why an operation did not happen. After `Io` from a mutating call the object is dead (its outcome is unknown until
/// the database is opened again); the others change nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DbError {
    Io,
    /// A page could not be read; what is stored is as it was.
    Read,
    Corrupt,
    Full,
    TooBig,
    Conflict,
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

/// The entries from some key on, as many as came at once, and the key where the next ones begin.
pub struct Chunk {
    pub rows: Vec<(Vec<u8>, Vec<u8>)>,
    pub next: Option<Vec<u8>>,
}

impl Chunk {
    pub open spec fn end(&self) -> Option<Bytes> {
        match self.next {
            Some(n) => Some(n@),
            None => None,
        }
    }
}

/// An ordered map on disk whose one mutation is an atomic batch. Single-threaded; transactions are the layer above.
pub trait Kv: Sized {
    spec fn wf(&self) -> bool;

    spec fn view(&self) -> KvMap;

    spec fn hist(&self) -> History<KvMap>;

    spec fn dead(&self) -> bool;

    /// The devices below may fail. They are the only reason for a read to.
    spec fn faulty(&self) -> bool;

    /// There is room for the batch `ws` now. `apply` refuses no batch that fits.
    spec fn fits(&self, ws: Seq<Write>) -> bool;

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
            r is Err ==> self.faulty(),
    ;

    /// The entries with keys in `[lo, hi)`, in order.
    fn scan(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            self.wf(),
            !self.dead(),
        ensures
            r matches Ok(s) ==> is_scan(pairs_view(s@), self.view(), lo@, opt_view(hi)),
            r is Err ==> self.faulty(),
    ;

    /// The first entry at or after `from`.
    fn seek(&self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>)
        requires
            self.wf(),
            !self.dead(),
        ensures
            r matches Ok(o) ==> is_seek(pair_view(o), self.view(), from@),
            r is Err ==> self.faulty(),
    ;

    /// The entries at and after `from`, those that one descent finds: at least one if there is one.
    fn chunk(&self, from: &[u8]) -> (r: Result<Chunk, DbError>)
        requires
            self.wf(),
            !self.dead(),
        ensures
            r matches Ok(c) ==> {
                &&& is_scan(pairs_view(c.rows@), self.view(), from@, c.end())
                &&& c.end() matches Some(n) ==> lex_lt(from@, n) && c.rows@.len() > 0
            },
            r is Err ==> self.faulty(),
    ;

    /// All of `ws` or none of it, also across a crash. An `Err` that is not `Io` changed nothing.
    fn apply(&mut self, ws: &Vec<WriteV>) -> (r: Result<(), DbError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).wf(),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty() || !old(self).fits(writes_view(ws@)),
            r matches Err(DbError::Io) ==> old(self).faulty(),
            atomic(old(self).hist(), final(self).hist(), old(self).view(), apply(old(self).view(), writes_view(ws@))),
            r is Ok ==> !final(self).dead() && final(self).view() == apply(old(self).view(), writes_view(ws@)),
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead()
                ||| !(e is Io) && !final(self).dead() && final(self).view() == old(self).view() && final(self).hist() == old(self).hist()
            },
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
