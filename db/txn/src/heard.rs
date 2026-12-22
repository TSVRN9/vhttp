//! Reads that a transaction made and has not told the database of. A read changes nothing but what is known of the transaction, so any
//! number of threads can read at once, each with a shared reference to the database, and keep what they asked here;
//! `TxnDb::tell` books it before the transaction writes or ends. Until then nobody else can know of these reads, and nothing depends on them:
//! what they were answered is a function of the snapshot and the writes of the transaction, which nobody else can change.
use crate::batch::*;
use crate::history::*;
use crate::model::*;
use crate::range::*;
use crate::serial::*;
use crate::why::*;
use dbspec::bytes::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

pub struct Heard {
    /// The keys these reads observed, but for those the transaction had written itself.
    reads: ReadSet,
    any: bool,
    evs: Ghost<Seq<TxEv>>,
}

/// `ev` is a read, answered from `m`, the writes in `c` included; and `reads` has what it observed.
pub open spec fn heard1(m: KvMap, c: Seq<TxEv>, reads: ISet<Bytes>, ev: TxEv) -> bool {
    match ev {
        TxEv::Get(k, out) => out == lookup(m, k) && (reads.contains(k) || wrote(c, k)),
        TxEv::Scan(lo, hi, out) => is_scan(out, m, lo, hi) && forall|k: Bytes| in_range(k, lo, hi) ==> #[trigger] reads.contains(k),
        TxEv::Write(_) | TxEv::Undo(_) => false,
    }
}

/// The read `ev` observed `k`.
pub open spec fn observes1(ev: TxEv, k: Bytes) -> bool {
    match ev {
        TxEv::Get(j, _) => j == k,
        TxEv::Scan(lo, hi, _) => in_range(k, lo, hi),
        TxEv::Write(_) | TxEv::Undo(_) => false,
    }
}

/// The events of `t` that say `evs`.
pub open spec fn events(t: nat, evs: Seq<TxEv>) -> Seq<Event> {
    evs.map_values(|ev: TxEv| Event::Call { t, ev })
}

proof fn lemma_more(m: KvMap, c: Seq<TxEv>, r: ISet<Bytes>, q: ISet<Bytes>, ev: TxEv)
    requires
        heard1(m, c, r, ev),
        forall|k: Bytes| #[trigger] r.contains(k) ==> q.contains(k),
    ensures
        heard1(m, c, q, ev),
{
    if let TxEv::Scan(lo, hi, _) = ev {
        assert forall|k: Bytes| in_range(k, lo, hi) implies #[trigger] q.contains(k) by {
            assert(r.contains(k));
        }
    }
}

impl Heard {
    /// The reads, oldest first.
    pub closed spec fn view(&self) -> Seq<TxEv> {
        self.evs@
    }

    /// The keys observed.
    pub closed spec fn keys(&self) -> ISet<Bytes> {
        self.reads.view()
    }

    /// These are reads of a transaction that began at `snap` and had made the calls `c`.
    pub closed spec fn of(&self, snap: KvMap, c: Seq<TxEv>) -> bool {
        &&& self.reads.inv()
        &&& self.any == (self@.len() > 0)
        &&& forall|k: Bytes| #[trigger] self.keys().contains(k) ==> observes(self@, k)
        &&& forall|i: int| 0 <= i < self@.len() ==> heard1(after(snap, c), c, self.keys(), #[trigger] self@[i])
    }

    pub fn new() -> (r: Self)
        ensures
            r@ == Seq::<TxEv>::empty(),
            forall|s: KvMap, c: Seq<TxEv>| #[trigger] r.of(s, c),
    {
        Heard { reads: ReadSet::new(), any: false, evs: Ghost(Seq::empty()) }
    }

    /// One more: `k` was read and `out` was there. `own`: it was found among the transaction's own writes.
    pub fn got(&mut self, k: &[u8], own: bool, Ghost(out): Ghost<Option<Bytes>>, Ghost(snap): Ghost<KvMap>, Ghost(c): Ghost<Seq<TxEv>>)
        requires
            old(self).of(snap, c),
            out == lookup(after(snap, c), k@),
            own ==> wrote(c, k@),
        ensures
            final(self).of(snap, c),
            final(self)@ == old(self)@.push(TxEv::Get(k@, out)),
    {
        if !own {
            self.reads.add(KeyRange::point(k));
        }
        self.any = true;
        self.evs = Ghost(self.evs@.push(TxEv::Get(k@, out)));
        proof {
            old(self).lemma_push(self, snap, c, TxEv::Get(k@, out));
        }
    }

    /// One more: `[lo, hi)` was read and `rows` was all there.
    pub fn scanned(
        &mut self,
        lo: Vec<u8>,
        hi: Option<Vec<u8>>,
        Ghost(rows): Ghost<Seq<(Bytes, Bytes)>>,
        Ghost(snap): Ghost<KvMap>,
        Ghost(c): Ghost<Seq<TxEv>>,
    )
        requires
            old(self).of(snap, c),
            is_scan(rows, after(snap, c), lo@, val_view(hi)),
        ensures
            final(self).of(snap, c),
            final(self)@ == old(self)@.push(TxEv::Scan(lo@, val_view(hi), rows)),
    {
        let ghost ev = TxEv::Scan(lo@, val_view(hi), rows);
        let r = KeyRange { lo, hi };
        proof {
            assert(forall|k: Bytes| #[trigger] r.has(k) <==> in_range(k, lo@, val_view(hi)));
        }
        self.reads.add(r);
        self.any = true;
        self.evs = Ghost(self.evs@.push(ev));
        proof {
            old(self).lemma_push(self, snap, c, ev);
        }
    }

    proof fn lemma_push(&self, b: &Self, snap: KvMap, c: Seq<TxEv>, ev: TxEv)
        requires
            self.of(snap, c),
            b.reads.inv(),
            b.any,
            b@ == self@.push(ev),
            forall|k: Bytes| #[trigger] self.keys().contains(k) ==> b.keys().contains(k),
            forall|k: Bytes| #[trigger] b.keys().contains(k) ==> self.keys().contains(k) || observes1(ev, k),
            heard1(after(snap, c), c, b.keys(), ev),
        ensures
            b.of(snap, c),
    {
        let n = self@.len() as int;
        assert forall|k: Bytes| #[trigger] b.keys().contains(k) implies observes(b@, k) by {
            lemma_observes_push(self@, ev, k);
        }
        assert forall|i: int| 0 <= i < b@.len() implies heard1(after(snap, c), c, b.keys(), #[trigger] b@[i]) by {
            if i < n {
                assert(b@[i] == self@[i]);
                lemma_more(after(snap, c), c, self.keys(), b.keys(), self@[i]);
            }
        }
    }

    pub proof fn lemma_of(&self, snap: KvMap, c: Seq<TxEv>)
        requires
            self.of(snap, c),
        ensures
            forall|k: Bytes| #[trigger] self.keys().contains(k) ==> observes(self@, k),
            forall|i: int| 0 <= i < self@.len() ==> heard1(after(snap, c), c, self.keys(), #[trigger] self@[i]),
            forall|i: int| 0 <= i < self@.len() ==> (#[trigger] self@[i]) is Get || self@[i] is Scan,
    {
        assert forall|i: int| 0 <= i < self@.len() implies (#[trigger] self@[i]) is Get || self@[i] is Scan by {
            assert(heard1(after(snap, c), c, self.keys(), self@[i]));
        }
    }

    /// No reads are the reads of any transaction.
    pub proof fn lemma_none(&self, snap: KvMap, c: Seq<TxEv>)
        requires
            self.of(snap, c),
            self@.len() == 0,
        ensures
            forall|s: KvMap, d: Seq<TxEv>| #[trigger] self.of(s, d),
    {
    }

    /// Whether there is nothing to tell.
    pub fn is_empty(&self) -> (r: bool)
        requires
            exists|s: KvMap, c: Seq<TxEv>| #[trigger] self.of(s, c),
        ensures
            r == (self@.len() == 0),
    {
        !self.any
    }

    /// The keys observed, as code.
    pub fn into_reads(self) -> (r: ReadSet)
        requires
            exists|s: KvMap, c: Seq<TxEv>| #[trigger] self.of(s, c),
        ensures
            r.inv(),
            r.view() == self.keys(),
    {
        self.reads
    }
}

// ---- the model is told of them, one after the other

/// The keys of `r` that `evs` observed.
pub open spec fn part_of(r: ISet<Bytes>, evs: Seq<TxEv>) -> ISet<Bytes> {
    ISet::new(|k: Bytes| r.contains(k) && observes(evs, k))
}

/// `a` having observed `r` too.
pub open spec fn with_reads(a: Act, r: ISet<Bytes>) -> Act {
    Act { reads: a.reads.union(r), ..a }
}

/// The model `m` once `t` told it of `evs`, which observed `r`.
pub open spec fn told(m: Model, t: nat, evs: Seq<TxEv>, r: ISet<Bytes>) -> Model {
    Model { h: m.h + events(t, evs), acts: m.acts.insert(t, with_reads(m.acts[t], part_of(r, evs))), ..m }
}

/// `m` and `n` differ in what is known of `t` alone.
pub open spec fn others_same(m: Model, n: Model, t: nat) -> bool {
    &&& forall|u: nat| u != t ==> #[trigger] calls(n.h, u) == calls(m.h, u)
    &&& forall|u: nat| #[trigger] status(n.h, u) == status(m.h, u)
    &&& forall|u: nat| #[trigger] committed(n.h, u) <==> committed(m.h, u)
}

/// What a key written by the transaction itself holds does not depend on where it began.
proof fn lemma_own(x: KvMap, y: KvMap, c: Seq<TxEv>, k: Bytes)
    requires
        wrote(c, k),
    ensures
        lookup(after(x, c), k) == lookup(after(y, c), k),
    decreases c.len(),
{
    match c.last() {
        TxEv::Write(w) => {
            if w.0 != k {
                lemma_own(x, y, c.drop_last(), k);
            }
        },
        TxEv::Undo(n) => lemma_own(x, y, undone(c.drop_last(), n), k),
        _ => lemma_own(x, y, c.drop_last(), k),
    }
}

/// Reads after reads: what the transaction had written stays written, and it sees what it saw.
pub proof fn lemma_after_reads(s: KvMap, c: Seq<TxEv>, evs: Seq<TxEv>)
    requires
        forall|i: int| 0 <= i < evs.len() ==> (#[trigger] evs[i]) is Get || evs[i] is Scan,
    ensures
        after(s, c + evs) == after(s, c),
        forall|k: Bytes| #[trigger] wrote(c, k) ==> wrote(c + evs, k),
    decreases evs.len(),
{
    if evs.len() == 0 {
        assert(c + evs =~= c);
    } else {
        let p = evs.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]) is Get || p[i] is Scan by {
            assert(p[i] == evs[i]);
        }
        lemma_after_reads(s, c, p);
        assert((c + evs).drop_last() =~= c + p);
        assert((c + evs).last() == evs.last());
    }
}

/// One read more in the footprint.
proof fn lemma_foot_heard(c: Seq<TxEv>, s: KvMap, a: Act, b: Act, ev: TxEv, r: ISet<Bytes>)
    requires
        footprint(c, s, a),
        traced(c, a),
        heard1(after(s, c), c, r, ev),
        b.writes == a.writes,
        b.mark == a.mark,
        forall|k: Bytes|
            #![trigger a.reads.contains(k)]
            #![trigger b.reads.contains(k)]
            b.reads.contains(k) <==> a.reads.contains(k) || (r.contains(k) && observes1(ev, k)),
    ensures
        footprint(c.push(ev), s, b),
        traced(c.push(ev), b),
{
    let d = c.push(ev);
    assert forall|x: KvMap| #[trigger] agree(x, s, b.reads) implies legal(x, d) && after(x, d) == over(x, b.writes) by {
        assert(agree(x, s, a.reads));
        assert(agree(s, s, a.reads));
        lemma_calls_push(x, c, ev);
        match ev {
            TxEv::Get(k, out) => {
                if wrote(c, k) {
                    lemma_own(x, s, c, k);
                } else {
                    assert(b.reads.contains(k));
                    lemma_over(x, a.writes, k);
                    lemma_over(s, a.writes, k);
                }
            },
            TxEv::Scan(lo, hi, out) => {
                assert forall|k: Bytes| in_range(k, lo, hi) implies #[trigger] lookup(after(s, c), k) == lookup(after(x, c), k) by {
                    assert(r.contains(k));
                    assert(b.reads.contains(k));
                    lemma_over(x, a.writes, k);
                    lemma_over(s, a.writes, k);
                }
                lemma_scan_agree(out, after(s, c), after(x, c), lo, hi);
            },
            _ => {},
        }
    }
    if let Some(q) = a.mark {
        assert(d.take(q.n as int) =~= c.take(q.n as int));
        assert forall|x: KvMap| #[trigger] agree(x, s, b.reads) implies after(x, d.take(q.n as int)) == over(x, q.writes) by {
            assert(agree(x, s, a.reads));
        }
    }
    assert forall|k: Bytes| #[trigger] b.reads.contains(k) implies a.reads.contains(k) || match ev {
        TxEv::Get(j, _) => j == k,
        TxEv::Scan(lo, hi, _) => in_range(k, lo, hi),
        TxEv::Write(_) | TxEv::Undo(_) => false,
    } by {}
    lemma_traced(c, a, b, ev);
}

/// The model stays right, whoever wrote which version, and nothing changes for the others.
pub proof fn lemma_told(m: Model, who: Seq<nat>, t: nat, evs: Seq<TxEv>, r: ISet<Bytes>)
    requires
        m.inv(),
        m.doubt is None,
        why(m, who),
        m.acts.contains_key(t),
        forall|i: int|
            0 <= i < evs.len() ==> heard1(after(m.vers[m.snap[t] as int], calls(m.h, t)), calls(m.h, t), r, #[trigger] evs[i]),
    ensures
        told(m, t, evs, r).inv(),
        why(told(m, t, evs, r), who),
        others_same(m, told(m, t, evs, r), t),
        calls(told(m, t, evs, r).h, t) == calls(m.h, t) + evs,
    decreases evs.len(),
{
    let n = told(m, t, evs, r);
    let s = m.vers[m.snap[t] as int];
    let c0 = calls(m.h, t);
    if evs.len() == 0 {
        assert(n.h =~= m.h);
        assert(m.acts[t].reads.union(part_of(r, evs)) =~= m.acts[t].reads);
        assert(n.acts =~= m.acts);
        assert(c0 + evs =~= c0);
    } else {
        let (es, ev) = (evs.drop_last(), evs.last());
        assert forall|i: int| 0 <= i < es.len() implies heard1(after(s, c0), c0, r, #[trigger] es[i]) by {
            assert(es[i] == evs[i]);
        }
        lemma_told(m, who, t, es, r);
        let p = told(m, t, es, r);
        let c = calls(p.h, t);
        lemma_after_reads(s, c0, es);
        assert(heard1(after(s, c0), c0, r, evs[evs.len() - 1]));
        let (a, b) = (p.acts[t], n.acts[t]);
        assert(p.acts[t] == with_reads(m.acts[t], part_of(r, es)));
        assert forall|k: Bytes|
            #![trigger a.reads.contains(k)]
            #![trigger b.reads.contains(k)]
            b.reads.contains(k) <==> a.reads.contains(k) || (r.contains(k) && observes1(ev, k)) by {
            lemma_observes_push(es, ev, k);
            assert(es.push(ev) =~= evs);
        }
        assert(p.acts.contains_key(t));
        assert(p.vers[p.snap[t] as int] == s);
        lemma_foot_heard(c, s, a, b, ev, r);
        assert(n.h =~= p.h.push(Event::Call { t, ev }));
        assert(n.acts =~= p.acts.insert(t, b));
        assert(n == p.call(t, ev, b));
        lemma_call(p, t, ev, b);
        lemma_push(p.h, Event::Call { t, ev }, t);
        assert forall|u: nat| u != t implies #[trigger] calls(n.h, u) == calls(m.h, u) by {
            lemma_push(p.h, Event::Call { t, ev }, u);
        }
        assert forall|u: nat| #[trigger] status(n.h, u) == status(m.h, u) by {
            lemma_push(p.h, Event::Call { t, ev }, u);
            assert(status(p.h, u) == status(m.h, u));
            assert(status(m.h, t) is Active);
        }
        assert forall|u: nat| #[trigger] committed(n.h, u) <==> committed(m.h, u) by {
            lemma_push(p.h, Event::Call { t, ev }, u);
            assert(committed(p.h, u) <==> committed(m.h, u));
        }
        lemma_why_step(p, n, who, Event::Call { t, ev });
        assert(c.push(ev) =~= c0 + evs);
    }
}

pub proof fn lemma_observes_push(c: Seq<TxEv>, ev: TxEv, k: Bytes)
    ensures
        observes(c.push(ev), k) <==> observes(c, k) || observes1(ev, k),
{
    let d = c.push(ev);
    assert(d[c.len() as int] == ev);
    assert(forall|i: int| 0 <= i < c.len() ==> #[trigger] d[i] == c[i]);
    if observes(c, k) {
        let i = choose|i: int|
            0 <= i < c.len() && match #[trigger] c[i] {
                TxEv::Get(j, _) => j == k,
                TxEv::Scan(lo, hi, _) => in_range(k, lo, hi),
                TxEv::Write(_) | TxEv::Undo(_) => false,
            };
        assert(d[i] == c[i]);
    }
}

} // verus!
