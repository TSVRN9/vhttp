//! Why the concurrency control is right, with no code in it: a ghost model of the database (`Model`), its invariant, one
//! lemma per step, and the two theorems (`lemma_serializable`, `lemma_crash`).
//!
//! Versions are numbered from 0, the contents at open. A transaction reads the version that was newest when it began
//! (`snap`). A writer commits only if no key it read has been written since, so its calls are legal at the newest version
//! too, and it takes the next number (`pos`). A transaction that wrote nothing takes its snapshot's number. The serial
//! order is by `pos`, equal numbers in commit order.
use crate::history::*;
use crate::model::*;
use dbspec::bytes::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

/// An open transaction: the keys it has observed in its snapshot and what it has written.
pub ghost struct Act {
    pub reads: ISet<Bytes>,
    pub writes: Writes,
    /// The last savepoint, if there is one.
    pub mark: Option<Mark>,
}

/// A savepoint: what the first `n` calls had written.
pub ghost struct Mark {
    pub n: nat,
    pub writes: Writes,
}

pub ghost struct Model {
    pub h: Seq<Event>,
    /// The contents of every version, pruned ones too.
    pub vers: Seq<KvMap>,
    pub dur: nat,
    pub order: Seq<nat>,
    pub pos: Map<nat, nat>,
    pub snap: Map<nat, nat>,
    pub acts: Map<nat, Act>,
    pub doubt: Option<nat>,
}

/// The calls `c` read only `a.reads`: on any contents that agree with `s` there they are legal and do `a.writes`, and those
/// before the savepoint did what it says.
pub open spec fn footprint(c: Seq<TxEv>, s: KvMap, a: Act) -> bool {
    &&& forall|x: KvMap| #[trigger] agree(x, s, a.reads) ==> legal(x, c) && after(x, c) == over(x, a.writes)
    &&& marked(c, s, a)
}

pub open spec fn marked(c: Seq<TxEv>, s: KvMap, a: Act) -> bool {
    a.mark matches Some(b) ==> b.n <= c.len() && forall|x: KvMap| #[trigger]
        agree(x, s, a.reads) ==> after(x, c.take(b.n as int)) == over(x, b.writes)
}

impl Model {
    pub open spec fn last(self) -> nat {
        (self.vers.len() - 1) as nat
    }

    /// The version after the first `n` of `order`. Opaque: with `inv_replay` it would unfold along the whole order.
    #[verifier::opaque]
    pub open spec fn upto(self, n: int) -> nat {
        if n <= 0 {
            0
        } else {
            self.pos[self.order[n - 1]]
        }
    }

    pub open spec fn inv_hist(self) -> bool {
        &&& well_formed(self.h)
        &&& self.vers.len() > 0
        &&& self.dur < self.vers.len()
        &&& forall|t: nat| #[trigger] self.acts.contains_key(t) <==> status(self.h, t) is Active
        &&& forall|t: nat| #[trigger] self.snap.contains_key(t) <==> !(status(self.h, t) is Unborn)
        &&& forall|t: nat| #[trigger] self.snap.contains_key(t) ==> self.snap[t] < self.vers.len()
    }

    /// Every transaction got its answers from its snapshot.
    pub open spec fn inv_reads(self) -> bool {
        &&& forall|t: nat| #[trigger]
            self.snap.contains_key(t) ==> legal(self.vers[self.snap[t] as int], calls(self.h, t))
        &&& forall|t: nat| #[trigger]
            self.acts.contains_key(t) ==> footprint(
                calls(self.h, t),
                self.vers[self.snap[t] as int],
                self.acts[t],
            )
    }

    pub open spec fn inv_order(self) -> bool {
        &&& self.order.no_duplicates()
        &&& forall|t: nat| #[trigger] self.order.contains(t) <==> committed(self.h, t)
        &&& forall|i: int|
            0 <= i < self.order.len() ==> self.pos.contains_key(#[trigger] self.order[i]) && self.snap.contains_key(
                self.order[i],
            ) && self.snap[self.order[i]] <= self.pos[self.order[i]] < self.vers.len()
    }

    /// `pos` climbs along `order` by at most one at a time, from 0 to the newest version.
    pub open spec fn inv_dense(self) -> bool {
        &&& forall|n: int|
            0 <= n < self.order.len() ==> self.upto(n) <= #[trigger] self.upto(n + 1) <= self.upto(n) + 1
        &&& self.upto(self.order.len() as int) == self.last()
    }

    pub open spec fn inv_replay(self) -> bool {
        forall|i: int|
            0 <= i < self.order.len() ==> {
                let c = calls(self.h, #[trigger] self.order[i]);
                &&& legal(self.vers[self.upto(i) as int], c)
                &&& after(self.vers[self.upto(i) as int], c) == self.vers[self.upto(i + 1) as int]
            }
    }

    pub open spec fn inv_time(self) -> bool {
        &&& forall|a: nat, b: nat| #[trigger] precedes(self.h, a, b) ==> self.pos[a] <= self.snap[b]
        &&& forall|i: int, j: int|
            0 <= i < self.order.len() && 0 <= j < self.order.len() && #[trigger] precedes(
                self.h,
                self.order[i],
                self.order[j],
            ) ==> i < j
        &&& forall|t: nat| #[trigger] synced(self.h, t) ==> self.pos[t] <= self.dur
    }

    pub open spec fn inv_doubt(self) -> bool {
        self.doubt matches Some(t) ==> {
            &&& self.h.contains(Event::InDoubt { t })
            &&& status(self.h, t) is Done
            &&& !committed(self.h, t)
            &&& self.snap[t] <= self.last()
            &&& legal(self.vers.last(), calls(self.h, t))
        }
    }

    pub open spec fn inv(self) -> bool {
        &&& self.inv_hist()
        &&& self.inv_reads()
        &&& self.inv_order()
        &&& self.inv_dense()
        &&& self.inv_replay()
        &&& self.inv_time()
        &&& self.inv_doubt()
    }

    /// The contents a crash may keep if the commit in doubt got through.
    pub open spec fn doubtful(self) -> KvMap {
        after(self.vers.last(), calls(self.h, self.doubt->0))
    }
}

proof fn lemma_upto(m: Model, n: int)
    ensures
        m.upto(n) == (if n <= 0 {
            0
        } else {
            m.pos[m.order[n - 1]]
        }),
{
    reveal(Model::upto);
}

proof fn lemma_same_upto(m: Model, n: Model, k: int)
    requires
        n.order == m.order,
        n.pos == m.pos,
    ensures
        n.upto(k) == m.upto(k),
{
    reveal(Model::upto);
}

// ---- how the predicates of `history` grow by one event

pub proof fn lemma_push(h: Seq<Event>, e: Event, t: nat)
    ensures
        calls(h.push(e), t) == (match e {
            Event::Call { t: u, ev } if u == t => calls(h, t).push(ev),
            _ => calls(h, t),
        }),
        status(h.push(e), t) == (if of(e, t) {
            match e {
                Event::Commit { .. } | Event::InDoubt { .. } | Event::Abort { .. } => Status::Done,
                _ => Status::Active,
            }
        } else {
            status(h, t)
        }),
        committed(h.push(e), t) <==> committed(h, t) || e == (Event::Commit { t }),
        synced(h.push(e), t) <==> synced(h, t) || (e is Sync && committed(h, t)),
        well_formed(h.push(e)) <==> well_formed(h) && may_follow(h, e),
{
    let g = h.push(e);
    assert(g.drop_last() =~= h);
    assert(g.last() == e);
    lemma_push_contains(h, e, Event::Commit { t });
    if synced(h, t) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < j < h.len() && #[trigger] h[i] == (Event::Commit { t }) && #[trigger] h[j] == Event::Sync;
        assert(g[i] == h[i] && g[j] == h[j]);
    }
    if e is Sync && committed(h, t) {
        let i = choose|i: int| 0 <= i < h.len() && h[i] == (Event::Commit { t });
        assert(g[i] == (Event::Commit { t }) && g[h.len() as int] == Event::Sync);
    }
    if synced(g, t) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < j < g.len() && #[trigger] g[i] == (Event::Commit { t }) && #[trigger] g[j] == Event::Sync;
        assert(g[i] == h[i]);
        if j < h.len() {
            assert(g[j] == h[j]);
        }
    }
}

pub proof fn lemma_push_contains(h: Seq<Event>, e: Event, x: Event)
    ensures
        h.push(e).contains(x) <==> h.contains(x) || e == x,
{
    let g = h.push(e);
    if h.contains(x) {
        let i = choose|i: int| 0 <= i < h.len() && h[i] == x;
        assert(g[i] == x);
    }
    if e == x {
        assert(g[h.len() as int] == x);
    }
    if g.contains(x) && e != x {
        let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
        assert(h[i] == x);
    }
}

pub proof fn lemma_push_precedes(h: Seq<Event>, e: Event, a: nat, b: nat)
    ensures
        precedes(h.push(e), a, b) <==> precedes(h, a, b) || (e == (Event::Begin { t: b }) && committed(h, a)),
{
    let g = h.push(e);
    if precedes(h, a, b) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < j < h.len() && #[trigger] h[i] == (Event::Commit { t: a }) && #[trigger] h[j] == (Event::Begin { t: b });
        assert(g[i] == h[i] && g[j] == h[j]);
    }
    if e == (Event::Begin { t: b }) && committed(h, a) {
        let i = choose|i: int| 0 <= i < h.len() && h[i] == (Event::Commit { t: a });
        assert(g[i] == (Event::Commit { t: a }) && g[h.len() as int] == e);
    }
    if precedes(g, a, b) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < j < g.len() && #[trigger] g[i] == (Event::Commit { t: a }) && #[trigger] g[j] == (Event::Begin { t: b });
        assert(g[i] == h[i]);
        if j < h.len() {
            assert(g[j] == h[j]);
        }
    }
}

/// An event of `t` in the history means `t` was born; an ending one, that it is done.
pub proof fn lemma_born(h: Seq<Event>, t: nat, e: Event)
    requires
        well_formed(h),
        h.contains(e),
        of(e, t),
    ensures
        !(status(h, t) is Unborn),
        e is Commit || e is InDoubt || e is Abort ==> status(h, t) is Done,
    decreases h.len(),
{
    let p = h.drop_last();
    assert(p.push(h.last()) =~= h);
    lemma_push_contains(p, h.last(), e);
    if e != h.last() {
        lemma_born(p, t, e);
    }
}

pub proof fn lemma_precedes_ends(h: Seq<Event>, a: nat, b: nat)
    requires
        precedes(h, a, b),
    ensures
        committed(h, a),
        h.contains(Event::Begin { t: b }),
{
}

/// A transaction not yet begun has made no call.
pub proof fn lemma_unborn_calls(h: Seq<Event>, t: nat)
    requires
        status(h, t) is Unborn,
    ensures
        calls(h, t) == Seq::<TxEv>::empty(),
    decreases h.len(),
{
    if h.len() > 0 {
        lemma_unborn_calls(h.drop_last(), t);
    }
}

// ---- the steps

impl Model {
    pub open spec fn fresh(s: KvMap) -> Model {
        Model {
            h: Seq::empty(),
            vers: seq![s],
            dur: 0,
            order: Seq::empty(),
            pos: Map::empty(),
            snap: Map::empty(),
            acts: Map::empty(),
            doubt: None,
        }
    }

    pub open spec fn begin(self, t: nat) -> Model {
        Model {
            h: self.h.push(Event::Begin { t }),
            snap: self.snap.insert(t, self.last()),
            acts: self.acts.insert(t, Act { reads: ISet::empty(), writes: Map::empty(), mark: None }),
            ..self
        }
    }

    pub open spec fn call(self, t: nat, ev: TxEv, a: Act) -> Model {
        Model { h: self.h.push(Event::Call { t, ev }), acts: self.acts.insert(t, a), ..self }
    }

    /// `t` sets a savepoint here.
    pub open spec fn save(self, t: nat) -> Model {
        let a = self.acts[t];
        Model { acts: self.acts.insert(t, Act { mark: Some(Mark { n: calls(self.h, t).len(), writes: a.writes }), ..a }), ..self }
    }

    pub open spec fn abort(self, t: nat) -> Model {
        Model { h: self.h.push(Event::Abort { t }), acts: self.acts.remove(t), ..self }
    }

    pub open spec fn sync(self) -> Model {
        Model { h: self.h.push(Event::Sync), dur: self.last(), ..self }
    }

    pub open spec fn in_doubt(self, t: nat) -> Model {
        Model { h: self.h.push(Event::InDoubt { t }), acts: self.acts.remove(t), doubt: Some(t), ..self }
    }

    /// `t` commits as version `p`, the `n`-th in the order; `v` is the version list after it.
    pub open spec fn commit(self, t: nat, n: int, p: nat, v: Seq<KvMap>) -> Model {
        Model {
            h: self.h.push(Event::Commit { t }),
            vers: v,
            order: self.order.insert(n, t),
            pos: self.pos.insert(t, p),
            acts: self.acts.remove(t),
            ..self
        }
    }
}

pub proof fn lemma_fresh(s: KvMap)
    ensures
        Model::fresh(s).inv(),
{
    let m = Model::fresh(s);
    lemma_upto(m, 0);
    assert forall|t: nat| !(#[trigger] committed(m.h, t)) by {}
}

/// What every step but a commit has in common: an event that is not a commit, the order as it was.
spec fn quiet(m: Model, n: Model, e: Event) -> bool {
    &&& m.inv()
    &&& may_follow(m.h, e)
    &&& n.h == m.h.push(e)
    &&& !(e is Commit)
    &&& n.vers == m.vers
    &&& n.order == m.order
    &&& n.pos == m.pos
    &&& m.dur <= n.dur < n.vers.len()
    &&& e is Sync ==> n.dur == m.last()
    &&& n.snap == (if let Event::Begin { t } = e {
        m.snap.insert(t, m.last())
    } else {
        m.snap
    })
}

proof fn lemma_quiet_order(m: Model, n: Model, e: Event)
    requires
        quiet(m, n, e),
    ensures
        n.inv_order(),
        forall|i: int| 0 <= i < n.order.len() ==> calls(n.h, #[trigger] n.order[i]) == calls(m.h, n.order[i]),
{
    let h = m.h;
    assert forall|t: nat| #[trigger] n.order.contains(t) <==> committed(n.h, t) by {
        lemma_push(h, e, t);
        assert(m.order.contains(t) <==> committed(m.h, t));
    }
    assert forall|i: int| 0 <= i < n.order.len() implies n.pos.contains_key(#[trigger] n.order[i])
        && n.snap.contains_key(n.order[i]) && n.snap[n.order[i]] <= n.pos[n.order[i]] < n.vers.len() && calls(
        n.h,
        n.order[i],
    ) == calls(m.h, n.order[i]) by {
        let t = n.order[i];
        assert(m.order[i] == t && m.order.contains(t));
        lemma_born(h, t, Event::Commit { t });
        lemma_push(h, e, t);
    }
}

proof fn lemma_quiet_replay(m: Model, n: Model, e: Event)
    requires
        quiet(m, n, e),
    ensures
        n.inv_dense(),
        n.inv_replay(),
{
    lemma_quiet_order(m, n, e);
    assert forall|k: int| 0 <= k < n.order.len() implies n.upto(k) <= #[trigger] n.upto(k + 1) <= n.upto(k) + 1 by {
        lemma_same_upto(m, n, k + 1);
        lemma_same_upto(m, n, k);
    }
    lemma_same_upto(m, n, n.order.len() as int);
    assert forall|i: int| 0 <= i < n.order.len() implies {
        let c = calls(n.h, #[trigger] n.order[i]);
        &&& legal(n.vers[n.upto(i) as int], c)
        &&& after(n.vers[n.upto(i) as int], c) == n.vers[n.upto(i + 1) as int]
    } by {
        assert(m.order[i] == n.order[i]);
        lemma_same_upto(m, n, i);
        lemma_same_upto(m, n, i + 1);
    }
}

proof fn lemma_quiet_time(m: Model, n: Model, e: Event)
    requires
        quiet(m, n, e),
    ensures
        n.inv_time(),
{
    let h = m.h;
    assert forall|a: nat, b: nat| #[trigger] precedes(n.h, a, b) implies n.pos[a] <= n.snap[b] by {
        lemma_push_precedes(h, e, a, b);
        if precedes(h, a, b) {
            lemma_precedes_ends(h, a, b);
            lemma_born(h, b, Event::Begin { t: b });
        }
        assert(m.order.contains(a));
        let i = choose|i: int| 0 <= i < m.order.len() && m.order[i] == a;
        assert(m.pos[m.order[i]] < m.vers.len());
    }
    assert forall|i: int, j: int|
        0 <= i < n.order.len() && 0 <= j < n.order.len() && #[trigger] precedes(n.h, n.order[i], n.order[j]) implies i
        < j by {
        lemma_push_precedes(h, e, n.order[i], n.order[j]);
        if !precedes(h, n.order[i], n.order[j]) {
            let t = m.order[j];
            assert(m.order.contains(t));
            lemma_born(h, t, Event::Commit { t });
        }
    }
    assert forall|t: nat| #[trigger] synced(n.h, t) implies n.pos[t] <= n.dur by {
        lemma_push(h, e, t);
        if !synced(h, t) {
            assert(m.order.contains(t));
            let i = choose|i: int| 0 <= i < m.order.len() && m.order[i] == t;
            assert(m.pos[m.order[i]] < m.vers.len());
        }
    }
}

proof fn lemma_quiet(m: Model, n: Model, e: Event)
    requires
        quiet(m, n, e),
    ensures
        n.inv_order(),
        n.inv_dense(),
        n.inv_replay(),
        n.inv_time(),
        well_formed(n.h),
        forall|t: nat| #[trigger] n.snap.contains_key(t) <==> !(status(n.h, t) is Unborn),
        forall|t: nat| #[trigger] n.snap.contains_key(t) ==> n.snap[t] < n.vers.len(),
{
    let h = m.h;
    lemma_push(h, e, 0);
    assert forall|t: nat| #[trigger] n.snap.contains_key(t) <==> !(status(n.h, t) is Unborn) by {
        lemma_push(h, e, t);
        assert(m.snap.contains_key(t) <==> !(status(m.h, t) is Unborn));
    }
    assert forall|t: nat| #[trigger] n.snap.contains_key(t) implies n.snap[t] < n.vers.len() by {
        assert(m.snap.contains_key(t) ==> m.snap[t] < m.vers.len());
    }
    lemma_quiet_order(m, n, e);
    lemma_quiet_replay(m, n, e);
    lemma_quiet_time(m, n, e);
}

pub proof fn lemma_begin(m: Model, t: nat)
    requires
        m.inv(),
        m.doubt is None,
        status(m.h, t) is Unborn,
    ensures
        m.begin(t).inv(),
{
    let e = Event::Begin { t };
    let n = m.begin(t);
    lemma_quiet(m, n, e);
    lemma_unborn_calls(m.h, t);
    assert forall|u: nat| (#[trigger] n.acts.contains_key(u) <==> status(n.h, u) is Active) by {
        lemma_push(m.h, e, u);
        assert(m.acts.contains_key(u) <==> status(m.h, u) is Active);
    }
    assert forall|u: nat| #[trigger] n.snap.contains_key(u) implies legal(n.vers[n.snap[u] as int], calls(n.h, u)) by {
        lemma_push(m.h, e, u);
        assert(u != t ==> m.snap.contains_key(u));
    }
    assert forall|u: nat| #[trigger] n.acts.contains_key(u) implies footprint(
        calls(n.h, u),
        n.vers[n.snap[u] as int],
        n.acts[u],
    ) by {
        lemma_push(m.h, e, u);
        if u == t {
            assert forall|x: KvMap| #[trigger] agree(x, n.vers[n.snap[u] as int], n.acts[u].reads) implies legal(
                x,
                calls(n.h, u),
            ) && after(x, calls(n.h, u)) == over(x, n.acts[u].writes) by {
                lemma_over_empty(x);
            }
        } else {
            assert(m.acts.contains_key(u));
        }
    }
}

/// A call answered from the snapshot: the caller shows that the new footprint covers it.
pub proof fn lemma_call(m: Model, t: nat, ev: TxEv, a: Act)
    requires
        m.inv(),
        m.doubt is None,
        m.acts.contains_key(t),
        footprint(calls(m.h, t).push(ev), m.vers[m.snap[t] as int], a),
    ensures
        m.call(t, ev, a).inv(),
{
    let e = Event::Call { t, ev };
    let n = m.call(t, ev, a);
    lemma_quiet(m, n, e);
    assert forall|u: nat| (#[trigger] n.acts.contains_key(u) <==> status(n.h, u) is Active) by {
        lemma_push(m.h, e, u);
        assert(m.acts.contains_key(u) <==> status(m.h, u) is Active);
    }
    assert forall|u: nat| #[trigger] n.acts.contains_key(u) implies footprint(
        calls(n.h, u),
        n.vers[n.snap[u] as int],
        n.acts[u],
    ) by {
        lemma_push(m.h, e, u);
        assert(m.acts.contains_key(u));
    }
    assert forall|u: nat| #[trigger] n.snap.contains_key(u) implies legal(n.vers[n.snap[u] as int], calls(n.h, u)) by {
        lemma_push(m.h, e, u);
        assert(m.snap.contains_key(u));
        if u == t {
            let s = n.vers[n.snap[u] as int];
            assert(agree(s, s, a.reads));
        }
    }
}

proof fn lemma_end(m: Model, n: Model, t: nat, e: Event)
    requires
        m.inv(),
        m.acts.contains_key(t),
        n.h == m.h.push(e),
        e == (Event::Abort { t }) || e == (Event::InDoubt { t }) || e == (Event::Commit { t }),
        n.acts == m.acts.remove(t),
        n.snap == m.snap,
        n.vers.len() >= m.vers.len(),
        forall|v: int| 0 <= v < m.vers.len() ==> n.vers[v] == m.vers[v],
        n.dur == m.dur,
    ensures
        n.inv_hist(),
        n.inv_reads(),
{
    assert(status(m.h, t) is Active);
    lemma_push(m.h, e, t);
    assert forall|u: nat|
        (#[trigger] n.acts.contains_key(u) <==> status(n.h, u) is Active) && calls(n.h, u) == calls(m.h, u) by {
        lemma_push(m.h, e, u);
        assert(m.acts.contains_key(u) <==> status(m.h, u) is Active);
    }
    assert forall|u: nat| (#[trigger] n.snap.contains_key(u) <==> !(status(n.h, u) is Unborn)) && (n.snap.contains_key(u)
        ==> n.snap[u] < n.vers.len() && legal(n.vers[n.snap[u] as int], calls(n.h, u))) by {
        lemma_push(m.h, e, u);
        assert(m.snap.contains_key(u) <==> !(status(m.h, u) is Unborn));
    }
    assert forall|u: nat| #[trigger] n.acts.contains_key(u) implies footprint(
        calls(n.h, u),
        n.vers[n.snap[u] as int],
        n.acts[u],
    ) by {
        assert(m.acts.contains_key(u));
        assert(m.snap.contains_key(u));
    }
}

pub proof fn lemma_abort(m: Model, t: nat)
    requires
        m.inv(),
        m.acts.contains_key(t),
    ensures
        m.abort(t).inv(),
{
    let e = Event::Abort { t };
    let n = m.abort(t);
    lemma_quiet(m, n, e);
    lemma_end(m, n, t, e);
    if let Some(d) = m.doubt {
        lemma_push(m.h, e, d);
        lemma_push_contains(m.h, e, Event::InDoubt { t: d });
    }
}

pub proof fn lemma_sync(m: Model)
    requires
        m.inv(),
        m.doubt is None,
    ensures
        m.sync().inv(),
{
    let e = Event::Sync;
    let n = m.sync();
    lemma_quiet(m, n, e);
    assert forall|u: nat| status(n.h, u) == status(m.h, u) && calls(n.h, u) == #[trigger] calls(m.h, u) by {
        lemma_push(m.h, e, u);
    }
    assert forall|u: nat| (#[trigger] n.acts.contains_key(u) <==> status(n.h, u) is Active) by {
        assert(calls(n.h, u) == calls(m.h, u));
    }
    assert forall|u: nat| #[trigger] n.acts.contains_key(u) implies footprint(
        calls(n.h, u),
        n.vers[n.snap[u] as int],
        n.acts[u],
    ) by {
        assert(calls(n.h, u) == calls(m.h, u));
    }
    assert forall|u: nat| #[trigger] n.snap.contains_key(u) implies legal(n.vers[n.snap[u] as int], calls(n.h, u)) by {
        assert(calls(n.h, u) == calls(m.h, u));
    }
}

/// Validated: no key `t` read differs between its snapshot and the newest version.
pub open spec fn valid(m: Model, t: nat) -> bool {
    agree(m.vers.last(), m.vers[m.snap[t] as int], m.acts[t].reads)
}

pub proof fn lemma_in_doubt(m: Model, t: nat)
    requires
        m.inv(),
        m.doubt is None,
        m.acts.contains_key(t),
        valid(m, t),
    ensures
        m.in_doubt(t).inv(),
        m.in_doubt(t).doubtful() == over(m.vers.last(), m.acts[t].writes),
{
    let e = Event::InDoubt { t };
    let n = m.in_doubt(t);
    lemma_quiet(m, n, e);
    lemma_end(m, n, t, e);
    lemma_push(m.h, e, t);
    lemma_push_contains(m.h, e, e);
    assert(status(m.h, t) is Active);
    if committed(m.h, t) {
        lemma_born(m.h, t, Event::Commit { t });
    }
    assert(m.snap.contains_key(t));
    assert(footprint(calls(m.h, t), m.vers[m.snap[t] as int], m.acts[t]));
}

/// Both kinds of commit: `t` enters the order at `n`, right after the version it runs at, and leaves version `p`.
spec fn enters(m: Model, t: nat, n: int, p: nat, v: Seq<KvMap>) -> bool {
    &&& m.inv()
    &&& m.doubt is None
    &&& m.acts.contains_key(t)
    &&& 0 <= n <= m.order.len()
    &&& v.len() >= m.vers.len()
    &&& forall|x: int| 0 <= x < m.vers.len() ==> #[trigger] v[x] == m.vers[x]
    &&& m.snap[t] <= p < v.len()
    &&& m.upto(n) <= p <= m.upto(n) + 1
    &&& legal(v[m.upto(n) as int], calls(m.h, t))
    &&& after(v[m.upto(n) as int], calls(m.h, t)) == v[p as int]
    // the rest of the order is not disturbed
    &&& n < m.order.len() ==> p == m.upto(n) && v.len() == m.vers.len()
    &&& n == m.order.len() ==> p == v.len() - 1
    // everything `t` must follow is before it
    &&& forall|i: int| 0 <= i < m.order.len() && m.pos[#[trigger] m.order[i]] <= m.snap[t] ==> i < n
}

proof fn lemma_commit_order(m: Model, t: nat, n: int, p: nat, v: Seq<KvMap>)
    requires
        enters(m, t, n, p, v),
    ensures
        m.commit(t, n, p, v).inv_order(),
        forall|i: int|
            0 <= i <= m.order.len() ==> calls(m.commit(t, n, p, v).h, #[trigger] m.commit(t, n, p, v).order[i]) == calls(
                m.h,
                m.commit(t, n, p, v).order[i],
            ),
{
    let e = Event::Commit { t };
    let h = m.h;
    let r = m.commit(t, n, p, v);
    assert(status(h, t) is Active);
    assert(m.snap.contains_key(t));
    if m.order.contains(t) {
        lemma_born(h, t, e);
    }
    let o = m.order;
    let q = r.order;
    // where the old members went
    assert(forall|i: int| 0 <= i < n ==> q[i] == o[i]);
    assert(q[n] == t);
    assert(forall|i: int| n < i < q.len() ==> q[i] == o[i - 1]);
    assert forall|i: int| 0 <= i < o.len() implies #[trigger] o[i] != t by {
        assert(o.contains(o[i]));
    }
    assert(q.no_duplicates());
    assert forall|u: nat| #[trigger] q.contains(u) <==> committed(r.h, u) by {
        lemma_push(h, e, u);
        if o.contains(u) {
            let i = choose|i: int| 0 <= i < o.len() && o[i] == u;
            assert(q[if i < n { i } else { i + 1 }] == u);
        }
        if q.contains(u) && u != t {
            let i = choose|i: int| 0 <= i < q.len() && q[i] == u;
            assert(o[if i < n { i } else { i - 1 }] == u);
        }
        if u == t {
            assert(q[n] == u);
        }
        assert(o.contains(u) <==> committed(h, u));
    }
    assert forall|i: int| 0 <= i < q.len() implies r.pos.contains_key(#[trigger] q[i]) && r.snap.contains_key(q[i])
        && r.snap[q[i]] <= r.pos[q[i]] < r.vers.len() && calls(r.h, q[i]) == calls(h, q[i]) by {
        lemma_push(h, e, q[i]);
        if i != n {
            let j = if i < n { i } else { i - 1 };
            assert(o[j] == q[i]);
        }
    }
}

proof fn lemma_commit_upto(m: Model, t: nat, n: int, p: nat, v: Seq<KvMap>)
    requires
        enters(m, t, n, p, v),
    ensures
        forall|k: int|
            0 <= k <= m.order.len() + 1 ==> #[trigger] m.commit(t, n, p, v).upto(k) == (if k <= n {
                m.upto(k)
            } else if k == n + 1 {
                p
            } else {
                m.upto(k - 1)
            }),
{
    let e = Event::Commit { t };
    let h = m.h;
    let r = m.commit(t, n, p, v);
    let o = m.order;
    let q = r.order;
    // positions along the new order
    assert(status(h, t) is Active);
    if o.contains(t) {
        lemma_born(h, t, e);
    }
    assert forall|k: int| 0 <= k <= q.len() implies #[trigger] r.upto(k) == (if k <= n {
        m.upto(k)
    } else if k == n + 1 {
        p
    } else {
        m.upto(k - 1)
    }) by {
        lemma_upto(r, k);
        lemma_upto(m, k);
        lemma_upto(m, k - 1);
        if 0 < k <= n {
            assert(q[k - 1] == o[k - 1]);
            assert(o.contains(o[k - 1]));
        } else if k > n + 1 {
            assert(q[k - 1] == o[k - 2]);
            assert(o.contains(o[k - 2]));
        }
    }
}

proof fn lemma_commit_dense(m: Model, t: nat, n: int, p: nat, v: Seq<KvMap>)
    requires
        enters(m, t, n, p, v),
    ensures
        m.commit(t, n, p, v).inv_dense(),
{
    let e = Event::Commit { t };
    let h = m.h;
    let r = m.commit(t, n, p, v);
    let o = m.order;
    let q = r.order;
    lemma_commit_upto(m, t, n, p, v);
    assert forall|k: int| 0 <= k < q.len() implies r.upto(k) <= #[trigger] r.upto(k + 1) <= r.upto(k) + 1 by {
        assert(r.upto(k) >= 0);
        if k < n {
            assert(m.upto(k + 1) >= m.upto(k));
        } else if k > n {
            assert(m.upto((k - 1) + 1) >= m.upto(k - 1));
        }
    }
    assert(r.upto(q.len() as int) == r.last());
}

proof fn lemma_commit_replay(m: Model, t: nat, n: int, p: nat, v: Seq<KvMap>)
    requires
        enters(m, t, n, p, v),
    ensures
        m.commit(t, n, p, v).inv_replay(),
{
    let e = Event::Commit { t };
    let h = m.h;
    let r = m.commit(t, n, p, v);
    let o = m.order;
    let q = r.order;
    lemma_commit_upto(m, t, n, p, v);
    lemma_commit_order(m, t, n, p, v);
    assert forall|i: int| 0 <= i < q.len() implies {
        let c = calls(r.h, #[trigger] q[i]);
        &&& legal(r.vers[r.upto(i) as int], c)
        &&& after(r.vers[r.upto(i) as int], c) == r.vers[r.upto(i + 1) as int]
    } by {
        assert(r.upto(i) >= 0 && r.upto(i + 1) >= 0);
        if i != n {
            let j = if i < n { i } else { i - 1 };
            assert(o[j] == q[i]);
            lemma_upto_bound(m, j);
            lemma_upto_bound(m, j + 1);
        } else {
            lemma_upto_bound(m, n);
        }
    }
}

proof fn lemma_commit(m: Model, t: nat, n: int, p: nat, v: Seq<KvMap>)
    requires
        enters(m, t, n, p, v),
    ensures
        m.commit(t, n, p, v).inv(),
{
    lemma_end(m, m.commit(t, n, p, v), t, Event::Commit { t });
    lemma_commit_order(m, t, n, p, v);
    lemma_commit_dense(m, t, n, p, v);
    lemma_commit_replay(m, t, n, p, v);
    lemma_commit_time(m, t, n, p, v);
}

proof fn lemma_upto_bound(m: Model, n: int)
    requires
        m.inv(),
        0 <= n <= m.order.len(),
    ensures
        m.upto(n) < m.vers.len(),
{
    lemma_upto(m, n);
    if n > 0 {
        assert(m.pos[m.order[n - 1]] < m.vers.len());
    }
}

proof fn lemma_commit_time(m: Model, t: nat, n: int, p: nat, v: Seq<KvMap>)
    requires
        m.inv(),
        m.acts.contains_key(t),
        0 <= n <= m.order.len(),
        forall|i: int| 0 <= i < m.order.len() && m.pos[#[trigger] m.order[i]] <= m.snap[t] ==> i < n,
    ensures
        m.commit(t, n, p, v).inv_time(),
{
    let e = Event::Commit { t };
    let h = m.h;
    let r = m.commit(t, n, p, v);
    let o = m.order;
    let q = r.order;
    assert(status(h, t) is Active);
    // `t` is not committed yet, so it is on the left of no pair
    assert forall|a: nat, b: nat| #[trigger] precedes(r.h, a, b) implies precedes(h, a, b) && a != t by {
        lemma_push_precedes(h, e, a, b);
        if a == t {
            lemma_precedes_ends(h, a, b);
            lemma_born(h, t, e);
        }
    }
    assert forall|i: int, j: int|
        0 <= i < q.len() && 0 <= j < q.len() && #[trigger] precedes(r.h, q[i], q[j]) implies i < j by {
        assert(precedes(h, q[i], q[j]));
        assert(i != n);
        let i0 = if i < n { i } else { i - 1 };
        assert(o[i0] == q[i]);
        if j == n {
            assert(m.pos[o[i0]] <= m.snap[t]);
        } else {
            let j0 = if j < n { j } else { j - 1 };
            assert(o[j0] == q[j]);
            assert(precedes(h, o[i0], o[j0]));
        }
    }
    assert forall|u: nat| #[trigger] synced(r.h, u) implies r.pos[u] <= r.dur by {
        lemma_push(h, e, u);
        if u == t {
            assert(committed(h, t));
            lemma_born(h, t, e);
        }
    }
}

/// How many of the order are at version `p` or below; they are the first ones, and they end at `p`.
proof fn lemma_split(m: Model, p: nat) -> (n: int)
    requires
        m.inv(),
        p < m.vers.len(),
    ensures
        0 <= n <= m.order.len(),
        m.upto(n) == p,
        forall|i: int| 0 <= i < m.order.len() ==> (m.pos[#[trigger] m.order[i]] <= p <==> i < n),
{
    lemma_split_from(m, p, m.order.len() as int)
}

proof fn lemma_split_from(m: Model, p: nat, k: int) -> (n: int)
    requires
        m.inv(),
        p < m.vers.len(),
        0 <= k <= m.order.len(),
        p <= m.upto(k),
        forall|i: int| k <= i < m.order.len() ==> m.pos[#[trigger] m.order[i]] > p,
    ensures
        0 <= n <= m.order.len(),
        m.upto(n) == p,
        forall|i: int| 0 <= i < m.order.len() ==> (m.pos[#[trigger] m.order[i]] <= p <==> i < n),
    decreases k,
{
    lemma_upto(m, k);
    if k == 0 {
        0
    } else if m.upto(k) == p {
        assert forall|i: int| 0 <= i < k implies m.pos[#[trigger] m.order[i]] <= p by {
            lemma_climb(m, i + 1, k);
            lemma_upto(m, i + 1);
        }
        k
    } else {
        assert(m.upto(k - 1) <= m.upto((k - 1) + 1) <= m.upto(k - 1) + 1);
        lemma_split_from(m, p, k - 1)
    }
}

proof fn lemma_climb(m: Model, a: int, b: int)
    requires
        m.inv(),
        0 <= a <= b <= m.order.len(),
    ensures
        m.upto(a) <= m.upto(b),
    decreases b - a,
{
    if a < b {
        lemma_climb(m, a, b - 1);
        assert(m.upto(b - 1) <= m.upto((b - 1) + 1));
    }
}

/// A transaction that wrote nothing commits at its snapshot, whatever happened since.
pub proof fn lemma_commit_reader(m: Model, t: nat) -> (n: int)
    requires
        m.inv(),
        m.doubt is None,
        m.acts.contains_key(t),
        m.acts[t].writes == Map::<Bytes, Option<Bytes>>::empty(),
    ensures
        m.commit(t, n, m.snap[t], m.vers).inv(),
{
    let p = m.snap[t];
    assert(m.snap.contains_key(t));
    let n = lemma_split(m, p);
    let s = m.vers[p as int];
    assert(agree(s, s, m.acts[t].reads));
    lemma_over_empty(s);
    lemma_commit(m, t, n, p, m.vers);
    n
}

/// A validated writer commits as the next version.
pub proof fn lemma_commit_writer(m: Model, t: nat)
    requires
        m.inv(),
        m.doubt is None,
        m.acts.contains_key(t),
        valid(m, t),
    ensures
        m.commit(
            t,
            m.order.len() as int,
            m.vers.len(),
            m.vers.push(over(m.vers.last(), m.acts[t].writes)),
        ).inv(),
        legal(m.vers.last(), calls(m.h, t)),
        after(m.vers.last(), calls(m.h, t)) == over(m.vers.last(), m.acts[t].writes),
{
    assert(m.snap.contains_key(t));
    assert(footprint(calls(m.h, t), m.vers[m.snap[t] as int], m.acts[t]));
    lemma_commit(m, t, m.order.len() as int, m.vers.len(), m.vers.push(over(m.vers.last(), m.acts[t].writes)));
}

// ---- one more call inside a transaction

pub proof fn lemma_calls_push(m: KvMap, c: Seq<TxEv>, ev: TxEv)
    ensures
        legal(m, c.push(ev)) <==> legal(m, c) && match ev {
            TxEv::Get(k, r) => r == lookup(after(m, c), k),
            TxEv::Scan(lo, hi, s) => is_scan(s, after(m, c), lo, hi),
            TxEv::Write(_) | TxEv::Undo(_) => true,
        },
        after(m, c.push(ev)) == (match ev {
            TxEv::Write(w) => apply1(after(m, c), w),
            TxEv::Undo(n) => after(m, undone(c, n)),
            _ => after(m, c),
        }),
{
    assert(c.push(ev).drop_last() =~= c);
}

/// A read of `k`: from the transaction's own writes, or from the snapshot, and then `k` is observed.
pub proof fn lemma_foot_get(c: Seq<TxEv>, s: KvMap, a: Act, b: Act, k: Bytes, out: Option<Bytes>)
    requires
        footprint(c, s, a),
        b.writes == a.writes,
        b.mark == a.mark,
        forall|x: Bytes| #[trigger] a.reads.contains(x) ==> b.reads.contains(x),
        !a.writes.dom().contains(k) ==> b.reads.contains(k),
        out == lookup(over(s, a.writes), k),
    ensures
        footprint(c.push(TxEv::Get(k, out)), s, b),
{
    assert forall|x: KvMap| #[trigger] agree(x, s, b.reads) implies legal(x, c.push(TxEv::Get(k, out))) && after(
        x,
        c.push(TxEv::Get(k, out)),
    ) == over(x, b.writes) by {
        assert(agree(x, s, a.reads));
        lemma_calls_push(x, c, TxEv::Get(k, out));
        lemma_over(x, a.writes, k);
        lemma_over(s, a.writes, k);
    }
    lemma_marked(c, s, a, b, TxEv::Get(k, out));
}

/// The savepoint is where it was, whatever is read since.
proof fn lemma_marked(c: Seq<TxEv>, s: KvMap, a: Act, b: Act, ev: TxEv)
    requires
        marked(c, s, a),
        b.mark == a.mark,
        forall|x: Bytes| #[trigger] a.reads.contains(x) ==> b.reads.contains(x),
    ensures
        marked(c.push(ev), s, b),
{
    if let Some(q) = a.mark {
        assert(c.push(ev).take(q.n as int) =~= c.take(q.n as int));
        assert forall|x: KvMap| #[trigger] agree(x, s, b.reads) implies after(x, c.push(ev).take(q.n as int)) == over(x, q.writes) by {
            assert(agree(x, s, a.reads));
        }
    }
}

/// Back to the savepoint. What was read since stays read: the answers were given.
pub proof fn lemma_foot_undo(c: Seq<TxEv>, s: KvMap, a: Act, q: Mark)
    requires
        footprint(c, s, a),
        a.mark == Some(q),
    ensures
        footprint(c.push(TxEv::Undo(q.n)), s, Act { writes: q.writes, ..a }),
{
    let ev = TxEv::Undo(q.n);
    assert(undone(c, q.n) =~= c.take(q.n as int));
    assert forall|x: KvMap| #[trigger] agree(x, s, a.reads) implies legal(x, c.push(ev)) && after(x, c.push(ev)) == over(
        x,
        q.writes,
    ) by {
        lemma_calls_push(x, c, ev);
    }
    lemma_marked(c, s, a, Act { writes: q.writes, ..a }, ev);
}

/// A savepoint is nothing to anyone.
pub proof fn lemma_save(m: Model, t: nat)
    requires
        m.inv(),
        m.acts.contains_key(t),
    ensures
        m.save(t).inv(),
{
    let n = m.save(t);
    let c = calls(m.h, t);
    assert(c.take(c.len() as int) =~= c);
    assert(m.snap.contains_key(t)) by {
        assert(status(m.h, t) is Active);
    }
    assert forall|u: nat| #[trigger] n.acts.contains_key(u) implies footprint(
        calls(n.h, u),
        n.vers[n.snap[u] as int],
        n.acts[u],
    ) by {
        assert(m.acts.contains_key(u));
    }
    assert forall|k: int| #[trigger] n.upto(k) == m.upto(k) by {
        lemma_same_upto(m, n, k);
    }
}

/// A scan: every key of its range is observed, there or not, so a later insert into the range is a conflict.
pub proof fn lemma_foot_scan(
    c: Seq<TxEv>,
    s: KvMap,
    a: Act,
    b: Act,
    lo: Bytes,
    hi: Option<Bytes>,
    out: Seq<(Bytes, Bytes)>,
)
    requires
        footprint(c, s, a),
        b.writes == a.writes,
        b.mark == a.mark,
        forall|x: Bytes|
            #![trigger a.reads.contains(x)]
            #![trigger b.reads.contains(x)]
            b.reads.contains(x) <==> a.reads.contains(x) || in_range(x, lo, hi),
        is_scan(out, over(s, a.writes), lo, hi),
    ensures
        footprint(c.push(TxEv::Scan(lo, hi, out)), s, b),
{
    let ev = TxEv::Scan(lo, hi, out);
    assert forall|x: KvMap| #[trigger] agree(x, s, b.reads) implies legal(x, c.push(ev)) && after(x, c.push(ev))
        == over(x, b.writes) by {
        assert(agree(x, s, a.reads));
        lemma_calls_push(x, c, ev);
        assert forall|k: Bytes| in_range(k, lo, hi) implies #[trigger] lookup(over(s, a.writes), k) == lookup(
            over(x, a.writes),
            k,
        ) by {
            assert(b.reads.contains(k));
            lemma_over(x, a.writes, k);
            lemma_over(s, a.writes, k);
        }
        lemma_scan_agree(out, over(s, a.writes), over(x, a.writes), lo, hi);
    }
    lemma_marked(c, s, a, b, ev);
}

pub proof fn lemma_foot_write(c: Seq<TxEv>, s: KvMap, a: Act, b: Act, k: Bytes, v: Option<Bytes>)
    requires
        footprint(c, s, a),
        b.reads == a.reads,
        b.writes == a.writes.insert(k, v),
        b.mark == a.mark,
    ensures
        footprint(c.push(TxEv::Write((k, v))), s, b),
{
    let ev = TxEv::Write((k, v));
    assert forall|x: KvMap| #[trigger] agree(x, s, b.reads) implies legal(x, c.push(ev)) && after(x, c.push(ev))
        == over(x, b.writes) by {
        assert(agree(x, s, a.reads));
        lemma_calls_push(x, c, ev);
        lemma_over_insert(x, a.writes, k, v);
    }
    lemma_marked(c, s, a, b, ev);
}

// ---- the theorems

proof fn lemma_replay(m: Model, n: int)
    requires
        m.inv(),
        0 <= n <= m.order.len(),
    ensures
        replay(m.h, m.order.take(n), m.vers[0]) == Some(m.vers[m.upto(n) as int]),
    decreases n,
{
    lemma_upto(m, 0);
    if n > 0 {
        lemma_replay(m, n - 1);
        assert(m.order.take(n).drop_last() =~= m.order.take(n - 1));
        assert(m.order.take(n).last() == m.order[n - 1]);
    }
}

/// The first `n` of the order are a serial order.
proof fn lemma_serial_prefix(m: Model, n: int)
    requires
        m.inv(),
        0 <= n <= m.order.len(),
    ensures
        serial_order(m.h, m.order.take(n), m.vers[0], m.vers[m.upto(n) as int]),
{
    let q = m.order.take(n);
    lemma_replay(m, n);
    assert forall|a: int, b: int|
        0 <= a < q.len() && 0 <= b < q.len() && #[trigger] precedes(m.h, q[a], q[b]) implies a < b by {
        assert(q[a] == m.order[a] && q[b] == m.order[b]);
    }
}

proof fn lemma_explains(m: Model)
    requires
        m.inv(),
    ensures
        explains(m.h, m.order, m.vers[0], m.vers.last()),
{
    let l = m.order.len() as int;
    lemma_serial_prefix(m, l);
    assert(m.order.take(l) =~= m.order);
    assert forall|t: nat| #[trigger] m.h.contains(Event::Begin { t }) implies exists|n: int| #[trigger]
        saw_first(m.h, m.order, m.vers[0], t, n) by {
        lemma_born(m.h, t, Event::Begin { t });
        assert(m.snap.contains_key(t));
        let n = lemma_split(m, m.snap[t]);
        lemma_replay(m, n);
        assert forall|u: nat| #[trigger] precedes(m.h, u, t) implies m.order.take(n).contains(u) by {
            lemma_precedes_ends(m.h, u, t);
            assert(m.order.contains(u));
            let i = choose|i: int| 0 <= i < m.order.len() && m.order[i] == u;
            assert(m.pos[m.order[i]] <= m.snap[t]);
            assert(m.order.take(n)[i] == u);
        }
        assert(saw_first(m.h, m.order, m.vers[0], t, n));
    }
    assert(serial_order(m.h, m.order, m.vers[0], m.vers.last()));
}

pub proof fn lemma_serializable(m: Model)
    requires
        m.inv(),
    ensures
        strictly_serializable(m.h, m.vers[0], m.vers.last()),
{
    lemma_explains(m);
}

/// Any version from the last synced one on is a state a crash may leave.
pub proof fn lemma_crash(m: Model, v: int)
    requires
        m.inv(),
        m.dur <= v < m.vers.len(),
    ensures
        crash_consistent(m.h, m.vers[0], m.vers.last(), m.vers[v]),
{
    let n = lemma_split(m, v as nat);
    let q = m.order.take(n);
    lemma_explains(m);
    lemma_replay(m, n);
    assert forall|t: nat| #[trigger] synced(m.h, t) implies q.contains(t) by {
        assert(committed(m.h, t));
        assert(m.order.contains(t));
        let i = choose|i: int| 0 <= i < m.order.len() && m.order[i] == t;
        assert(m.pos[m.order[i]] <= v);
        assert(q[i] == t);
    }
    assert(kept(m.h, m.order, m.vers[0], n, m.vers[v]));
}

/// So is the newest version with the commit in doubt on top.
pub proof fn lemma_crash_doubt(m: Model)
    requires
        m.inv(),
        m.doubt is Some,
    ensures
        crash_consistent(m.h, m.vers[0], m.vers.last(), m.doubtful()),
{
    let t = m.doubt->0;
    let l = m.order.len() as int;
    let q = m.order.push(t);
    lemma_explains(m);
    lemma_replay(m, l);
    assert(m.order.take(l) =~= m.order);
    assert(q.drop_last() =~= m.order);
    assert forall|u: nat| #[trigger] synced(m.h, u) implies m.order.take(l).contains(u) by {
        assert(committed(m.h, u));
    }
    assert(m.h.contains(Event::InDoubt { t }));
    assert(replay(m.h, q, m.vers[0]) == Some(m.doubtful()));
    assert(kept(m.h, m.order, m.vers[0], l, m.doubtful()));
}

} // verus!
