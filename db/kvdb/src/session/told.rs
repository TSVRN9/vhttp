//! What a client of a SQL database shared between threads can know for good. Behind the lock the tables change between two of its calls, but the log of
//! transactions only grows. A `Told` is ghost evidence of the log as it was at some moment: clients on any threads can hold them, copy them and put them side by
//! side, and of two one is the beginning of the other (`lemma_one`). So all answers all clients ever got stand in one log, which explains them (`accounts`).
use super::*;
#[allow(unused_imports)]
use vstd::resource::map::*;
#[allow(unused_imports)]
use vstd::resource::Loc;

verus! {

/// One more transaction of the log, in `Log::done` or in `Log::others`.
pub ghost enum Entry {
    Done(Script),
    Other(nat, Script),
}

/// What tells one shared database from another, and how it began.
pub ghost struct Id {
    pub log: Loc,
    pub modes: Loc,
    pub safe: Loc,
    /// The device while it is out for a flush (`many::Flight`).
    pub air: Loc,
    /// The log when it was shared.
    pub start: Log,
    /// The device may fail.
    pub faulty: bool,
}

pub open spec fn added(l: Log, e: Entry) -> Log {
    match e {
        Entry::Done(s) => Log { done: l.done.push(s), ..l },
        Entry::Other(at, s) => Log { others: l.others.push((at, s)), ..l },
    }
}

pub open spec fn log_of(start: Log, j: Seq<Entry>) -> Log
    decreases j.len(),
{
    if j.len() == 0 {
        start
    } else {
        added(log_of(start, j.drop_last()), j.last())
    }
}

/// `m` has the entries of `j` under their numbers.
pub open spec fn numbered(j: Seq<Entry>, m: Map<int, Entry>) -> bool {
    &&& forall|i: int| #[trigger] m.contains_key(i) <==> 0 <= i < j.len()
    &&& forall|i: int| 0 <= i < j.len() ==> #[trigger] m[i] == j[i]
}

/// `m` has the first `n` numbers.
pub open spec fn first(n: nat, m: Map<int, ()>) -> bool {
    forall|i: int| #[trigger] m.contains_key(i) <==> 0 <= i < n
}

proof fn lemma_grows(start: Log, a: Seq<Entry>, b: Seq<Entry>)
    requires
        a.is_prefix_of(b),
    ensures
        grows(log_of(start, a), log_of(start, b)),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(a.is_prefix_of(b.drop_last()));
        lemma_grows(start, a, b.drop_last());
    }
}

/// Evidence that a shared database had this log.
pub tracked struct Told {
    ghost id: Id,
    ghost j: Seq<Entry>,
    ghost tables: SDb,
    tracked held: GhostPersistentSubmap<int, Entry>,
    ghost n: nat,
    tracked kept: GhostPersistentSubmap<int, ()>,
}

impl Told {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.held.id() == self.id.log
        &&& numbered(self.j, self.held@)
        &&& accounts(self.log(), self.tables)
        &&& self.kept.id() == self.id.safe
        &&& first(self.n, self.kept@)
        &&& self.n <= self.log().done.len()
    }

    pub closed spec fn id(self) -> Id {
        self.id
    }

    pub closed spec fn entries(self) -> Seq<Entry> {
        self.j
    }

    /// The transactions so far.
    pub open spec fn log(self) -> Log {
        log_of(self.id().start, self.entries())
    }

    /// The committed tables then.
    pub closed spec fn tables(self) -> SDb {
        self.tables
    }

    /// How many of `log().done`, from the first on, are on the drive: no crash takes one of them back (`Session::ran`, `Many::close`).
    pub closed spec fn safe(self) -> nat {
        self.n
    }

    /// All of them are.
    pub open spec fn all_safe(self) -> bool {
        self.safe() == self.log().done.len()
    }

    /// It is of the same database and has all that `a` has.
    pub open spec fn follows(self, a: Told) -> bool {
        &&& self.id() == a.id()
        &&& a.entries().is_prefix_of(self.entries())
        &&& grows(a.log(), self.log())
    }

    /// The transactions, one at a time in this order, explain every answer that was given, and lead to these tables.
    pub proof fn theorem(tracked &self)
        ensures
            accounts(self.log(), self.tables()),
            self.safe() <= self.log().done.len(),
    {
        use_type_invariant(self);
    }

    /// Two clients never know of different pasts.
    pub proof fn lemma_one(tracked &self, tracked b: &Told)
        requires
            self.id() == b.id(),
        ensures
            self.follows(*b) || b.follows(*self),
    {
        use_type_invariant(self);
        use_type_invariant(b);
        let tracked mut x = self.held.duplicate();
        x.intersection_agrees(&b.held);
        let (p, q) = (self.j, b.j);
        assert forall|i: int| 0 <= i < p.len() && i < q.len() implies p[i] == #[trigger] q[i] by {
            assert(x@.contains_key(i) && b.held@.contains_key(i));
            assert(x@[i] == p[i] && b.held@[i] == q[i]);
        }
        if p.len() <= q.len() {
            assert(p =~= q.take(p.len() as int));
            lemma_grows(self.id.start, p, q);
        } else {
            assert(q =~= p.take(q.len() as int));
            lemma_grows(self.id.start, q, p);
        }
    }

    pub proof fn duplicate(tracked &self) -> (tracked r: Told)
        ensures
            r.id() == self.id(),
            r.entries() == self.entries(),
            r.tables() == self.tables(),
            r.safe() == self.safe(),
    {
        use_type_invariant(self);
        let tracked held = self.held.duplicate();
        let tracked kept = self.kept.duplicate();
        assert(kept@ =~= self.kept@);
        assert(held@ =~= self.held@);
        let tracked r = Told { id: self.id, j: self.j, tables: self.tables, held, n: self.n, kept };
        assert(r.held@ =~= self.held@);
        r
    }
}

/// The authority over the log, and over what each handle knows of its connection.
pub tracked struct Pages {
    pub ghost j: Seq<Entry>,
    pub tracked log: GhostMapAuth<int, Entry>,
    pub tracked known: GhostPersistentSubmap<int, Entry>,
    pub tracked modes: GhostMapAuth<int, Mode>,
    pub ghost n: nat,
    pub tracked safe: GhostMapAuth<int, ()>,
    pub tracked kept: GhostPersistentSubmap<int, ()>,
}

impl Pages {
    pub open spec fn entries(self) -> Seq<Entry> {
        self.j
    }

    /// The log is `l`.
    pub open spec fn say(self, id: Id, l: Log) -> bool {
        &&& self.log.id() == id.log
        &&& self.known.id() == id.log
        &&& self.modes.id() == id.modes
        &&& numbered(self.j, self.log@)
        &&& numbered(self.j, self.known@)
        &&& l == log_of(id.start, self.j)
        &&& self.safe.id() == id.safe
        &&& self.kept.id() == id.safe
        &&& first(self.n, self.safe@)
        &&& first(self.n, self.kept@)
    }

    pub proof fn new(l: Log, faulty: bool, air: Loc) -> (tracked r: (Pages, Ghost<Id>))
        ensures
            r.0.say(r.1@, l),
            r.0.modes@ == Map::<int, Mode>::empty(),
            r.0.modes.id() == r.1@.modes,
            r.1@.start == l,
            r.0.n == 0,
            r.1@.faulty == faulty,
            r.1@.air == air,
    {
        let tracked (log, sub) = GhostMapAuth::<int, Entry>::new(Map::empty());
        let tracked (modes, _t) = GhostMapAuth::<int, Mode>::new(Map::empty());
        let tracked known = sub.persist();
        let tracked (safe, none) = GhostMapAuth::<int, ()>::new(Map::empty());
        let tracked kept = none.persist();
        let id = Id { log: log.id(), modes: modes.id(), safe: safe.id(), air, start: l, faulty };
        let tracked p = Pages { j: Seq::empty(), log, known, modes, n: 0, safe, kept };
        (p, Ghost(id))
    }

    proof fn step(tracked &mut self, id: Id, l: Log, e: Entry)
        requires
            old(self).say(id, l),
        ensures
            final(self).say(id, added(l, e)),
            final(self).modes == old(self).modes,
            final(self).n == old(self).n,
            final(self).entries() == old(self).entries().push(e),
    {
        let j = self.j;
        let tracked p = self.log.insert(j.len() as int, e);
        let tracked q = p.persist();
        self.known.combine_points_to(q);
        self.j = j.push(e);
        assert(j.push(e).drop_last() =~= j);
    }

    /// The log grew from `l` to `m`.
    pub proof fn tell(tracked &mut self, id: Id, l: Log, m: Log)
        requires
            old(self).say(id, l),
            grows(l, m),
        ensures
            final(self).say(id, m),
            final(self).modes == old(self).modes,
            final(self).n == old(self).n,
            old(self).entries().is_prefix_of(final(self).entries()),
        decreases m.done.len() - l.done.len() + m.others.len() - l.others.len(),
    {
        if l.done.len() < m.done.len() {
            let s = m.done[l.done.len() as int];
            self.step(id, l, Entry::Done(s));
            assert(l.done.push(s) =~= m.done.take(l.done.len() as int + 1));
            self.tell(id, added(l, Entry::Done(s)), m);
        } else if l.others.len() < m.others.len() {
            let x = m.others[l.others.len() as int];
            self.step(id, l, Entry::Other(x.0, x.1));
            assert(l.others.push(x) =~= m.others.take(l.others.len() as int + 1));
            self.tell(id, added(l, Entry::Other(x.0, x.1)), m);
        } else {
            assert(l.done =~= m.done);
            assert(l.others =~= m.others);
        }
    }

    /// The first `n` transactions are on the drive.
    pub proof fn secure(tracked &mut self, id: Id, l: Log, n: nat)
        requires
            old(self).say(id, l),
            old(self).n <= n,
        ensures
            final(self).say(id, l),
            final(self).modes == old(self).modes,
            final(self).entries() == old(self).entries(),
            final(self).n == n,
        decreases n - old(self).n,
    {
        if self.n < n {
            let tracked p = self.safe.insert(self.n as int, ());
            let tracked q = p.persist();
            self.kept.combine_points_to(q);
            self.n = self.n + 1;
            self.secure(id, l, n);
        }
    }

    /// It goes on from the log that was shared.
    pub proof fn lemma_start(tracked &self, id: Id, l: Log)
        requires
            self.say(id, l),
        ensures
            grows(id.start, l),
    {
        lemma_grows(id.start, Seq::empty(), self.j);
    }

    /// What anyone knows is in the books.
    pub proof fn lemma_knows(tracked &self, tracked p: &Told, id: Id, l: Log)
        requires
            self.say(id, l),
            p.id() == id,
        ensures
            p.entries().is_prefix_of(self.entries()),
            p.safe() <= self.n,
    {
        use_type_invariant(p);
        p.held.agree(&self.log);
        let (x, y) = (p.j, self.j);
        assert forall|i: int| 0 <= i < x.len() implies i < y.len() && x[i] == #[trigger] y[i] by {
            assert(p.held@.contains_key(i));
            assert(self.log@.contains_key(i));
        }
        if x.len() > y.len() {
            assert(p.held@.contains_key(y.len() as int));
            assert(self.log@.contains_key(y.len() as int));
        }
        assert(x =~= y.take(x.len() as int));
        p.kept.agree(&self.safe);
        if p.n > self.n {
            assert(p.kept@.contains_key(self.n as int));
            assert(self.safe@.contains_key(self.n as int));
        }
    }

    /// Evidence of all there is.
    pub proof fn told(tracked &self, id: Id, l: Log, tables: SDb) -> (tracked r: Told)
        requires
            self.say(id, l),
            accounts(l, tables),
            self.n <= l.done.len(),
        ensures
            r.safe() == self.n,
            r.id() == id,
            r.log() == l,
            r.tables() == tables,
            r.entries() == self.entries(),
            forall|p: Told| p.id() == id && #[trigger] p.entries().is_prefix_of(self.entries()) ==> r.follows(p),
    {
        let tracked held = self.known.duplicate();
        assert forall|p: Told| p.id() == id && #[trigger] p.entries().is_prefix_of(self.entries()) implies grows(p.log(), l) by {
            lemma_grows(id.start, p.entries(), self.j);
        }
        let tracked kept = self.kept.duplicate();
        let tracked r = Told { id, j: self.j, tables, held, n: self.n, kept };
        r
    }
}

} // verus!
