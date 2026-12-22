//! Many lives of a SQL database: `Sql::create` made it; then it is used and cut off by a crash, opened again, perhaps cut off while opening or refused by the
//! device, its file perhaps made longer in between, and so on. `theorem_sql_lives` says what is there in the end: the tables that the transactions of all lives lead
//! to, run one by one from no tables at all, each giving the answers its client was given, and none missing whose COMMIT (or, outside a transaction, whose
//! statement) returned `Ok`.
use crate::db::*;
use crate::rel::*;
use crate::script::*;
use crate::session::told::Told;
use crate::session::{among, Sql};
use db_disk::disk::*;
use db_query::sem::*;
use dbpager::grow::*;
use dbpager::kv::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

/// One run of a program on the device.
pub ghost struct SqlLife {
    /// The device as given to `Sql::open`; `None` when this life created the database.
    pub start: Option<Media>,
    /// `None`: `open` did not get to return a database.
    pub used: Option<SqlUsed>,
    /// The device when the crash struck.
    pub end: Media,
}

pub ghost struct SqlUsed {
    /// The tables that `open` found.
    pub first: SDb,
    /// The transactions that wrote and committed and are on the drive for sure: all, up to the last call that returned, unless `Sql::run_lazy` was used, but for one whose COMMIT was answered with `Io`.
    pub told: Seq<Script>,
    /// These, and those that `Sql::run_lazy` committed after the last flush, or a flush that failed should have saved.
    pub made: Seq<Script>,
    /// Those that the crash may keep (`kept_more`).
    pub ends: ISet<Seq<Script>>,
}

pub open spec fn sql_began(start: Option<Media>, first: SDb) -> bool {
    match start {
        None => first == SDb::empty(),
        Some(m) => exists|s: KvMap| #[trigger] recovers_to(m).contains(Some(s)) && first == rel(s),
    }
}

/// The transactions that a crash at the end of `u` may keep lead to the contents `s`, which are tables.
pub open spec fn sql_left(u: SqlUsed, s: KvMap) -> bool {
    is_rel(s) && exists|k: Seq<Script>| #[trigger] u.ends.contains(k) && run_all(u.first, k) == Some(rel(s))
}

/// The contracts of the calls hold of `l`: `lemma_sql_at_rest`, `lemma_sql_in_call` and `lemma_sql_in_open` give this for a real one.
pub open spec fn sql_lived(l: SqlLife) -> bool {
    match l.used {
        None => l.start is Some && no_worse(l.start->0, l.end),
        Some(u) => {
            &&& sql_began(l.start, u.first)
            &&& forall|k: Seq<Script>| #[trigger] u.ends.contains(k) ==> kept_more(u, k)
            &&& forall|n: Media| #[trigger] l.end.crashes_to(n) ==> reopens(n, |s: KvMap| sql_left(u, s))
        },
    }
}

/// `k` begins with `told` and is a beginning of `made`; or it is `made` and one transaction after it, which was in doubt or in the making.
pub open spec fn kept_more(u: SqlUsed, k: Seq<Script>) -> bool {
    u.told.is_prefix_of(k) && (k.is_prefix_of(u.made) || u.made.is_prefix_of(k) && k.len() == u.made.len() + 1)
}

/// Life `i` found the device as the crash that ended the one before it left it, but that it may have been made longer since.
pub open spec fn sql_follows(ls: Seq<SqlLife>, i: int) -> bool {
    ls[i].start is Some && grows_to(ls[i - 1].end, ls[i].start->0)
}

/// Lives one after the other, from `Sql::create` on.
pub open spec fn sql_chain(ls: Seq<SqlLife>) -> bool {
    &&& ls.len() > 0
    &&& ls[0].start is None
    &&& forall|i: int| 0 <= i < ls.len() ==> sql_lived(#[trigger] ls[i])
    &&& forall|i: int| 0 < i < ls.len() ==> #[trigger] sql_follows(ls, i)
}

/// `k` are the transactions kept of `l`.
pub open spec fn sql_kept(l: SqlLife, k: Seq<Script>) -> bool {
    match l.used {
        None => k.len() == 0,
        Some(u) => u.ends.contains(k) && kept_more(u, k),
    }
}

/// `ks` is what is kept of each life, and all of it, one transaction after the other from no tables, gives every answer in it and leads to `now`.
pub open spec fn sql_leads(ls: Seq<SqlLife>, ks: Seq<Seq<Script>>, now: SDb) -> bool {
    &&& ks.len() == ls.len()
    &&& forall|i: int| 0 <= i < ls.len() ==> sql_kept(#[trigger] ls[i], ks[i])
    &&& run_all(SDb::empty(), ks.flatten()) == Some(now)
}

/// After any number of lives, whatever a crash at the end of the last leaves can be opened, holds tables, and they are what the transactions kept from
/// all of the lives lead to.
pub proof fn theorem_sql_lives(ls: Seq<SqlLife>, n: Media, r: Option<KvMap>)
    requires
        sql_chain(ls),
        ls.last().end.crashes_to(n),
        recovers_to(n).contains(r),
    ensures
        r is Some,
        is_rel(r->0),
        exists|ks: Seq<Seq<Script>>| #[trigger] sql_leads(ls, ks, rel(r->0)),
    decreases ls.len(),
{
    hide(recovers_to);
    let l = ls.last();
    assert(sql_lived(ls[ls.len() - 1]));
    match l.used {
        None => {
            assert(ls.len() > 1);
            assert(sql_follows(ls, ls.len() - 1));
            lemma_restart(l.end, n);
            let k = lemma_sql_before(ls, r);
            lemma_sql_longer(ls, k, SDb::empty(), rel(r->0), Seq::empty(), rel(r->0));
        },
        Some(u) => {
            assert(reopens(n, |s: KvMap| sql_left(u, s)));
            assert(sql_left(u, r->0));
            let k = choose|k: Seq<Script>| #[trigger] u.ends.contains(k) && run_all(u.first, k) == Some(rel(r->0));
            if ls.len() == 1 {
                let ks = seq![k];
                assert(ks.drop_last() =~= Seq::empty());
                lemma_flat(Seq::empty(), k);
                assert(Seq::<Seq<Script>>::empty().push(k) =~= ks);
                assert(Seq::<Script>::empty() + k =~= k);
                assert(Seq::<Seq<Script>>::empty().flatten() =~= Seq::<Script>::empty());
                assert(sql_leads(ls, ks, rel(r->0)));
            } else {
                assert(sql_follows(ls, ls.len() - 1));
                let s = choose|s: KvMap| #[trigger] recovers_to(l.start->0).contains(Some(s)) && u.first == rel(s);
                let p = lemma_sql_before(ls, Some(s));
                lemma_sql_longer(ls, p, SDb::empty(), u.first, k, rel(r->0));
            }
        },
    }
}

/// So the next life may begin: `Sql::open` asks for this of the device.
pub proof fn theorem_sql_opens(ls: Seq<SqlLife>, m: Media)
    requires
        sql_chain(ls),
        grows_to(ls.last().end, m),
    ensures
        reopens(m, |s: KvMap| is_rel(s)),
{
    hide(recovers_to);
    let e = ls.last().end;
    let c = cut_to(m, e.may.len());
    lemma_cut_to(e, m);
    if recovers_to(c).contains(None) {
        theorem_sql_lives(ls, c, None);
    }
    lemma_grown(c, m);
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(m).contains(r) implies r is Some && is_rel(r->0) by {
        theorem_sql_lives(ls, c, r);
    }
}

/// What the lives before the last lead to, when the last one began with `r`.
proof fn lemma_sql_before(ls: Seq<SqlLife>, r: Option<KvMap>) -> (ks: Seq<Seq<Script>>)
    requires
        sql_chain(ls),
        ls.len() > 1,
        ls.last().start is Some,
        recovers_to(ls.last().start->0).contains(r),
    ensures
        r is Some,
        is_rel(r->0),
        sql_leads(ls.drop_last(), ks, rel(r->0)),
    decreases ls.len(), 0nat,
{
    hide(sql_lived);
    hide(recovers_to);
    let p = ls.drop_last();
    assert(sql_chain(p)) by {
        assert forall|i: int| 0 <= i < p.len() implies sql_lived(#[trigger] p[i]) by {
            assert(sql_lived(ls[i]));
        }
        assert forall|i: int| 0 < i < p.len() implies #[trigger] sql_follows(p, i) by {
            assert(sql_follows(ls, i));
        }
    }
    assert(sql_follows(ls, ls.len() - 1));
    let (m, n) = (p.last().end, ls.last().start->0);
    let c = cut_to(n, m.may.len());
    lemma_cut_to(m, n);
    if recovers_to(c).contains(None) {
        theorem_sql_lives(p, c, None);
    }
    lemma_grown(c, n);
    theorem_sql_lives(p, c, r);
    choose|ks: Seq<Seq<Script>>| #[trigger] sql_leads(p, ks, rel(r->0))
}

/// One more life, which kept `k`.
proof fn lemma_sql_longer(ls: Seq<SqlLife>, ks: Seq<Seq<Script>>, zero: SDb, mid: SDb, k: Seq<Script>, now: SDb)
    requires
        zero == SDb::empty(),
        ls.len() > 0,
        sql_leads(ls.drop_last(), ks, mid),
        sql_kept(ls.last(), k),
        run_all(mid, k) == Some(now),
    ensures
        sql_leads(ls, ks.push(k), now),
{
    hide(sql_kept);
    let p = ls.drop_last();
    let all = ks.push(k);
    assert forall|i: int| 0 <= i < ls.len() implies sql_kept(#[trigger] ls[i], all[i]) by {
        if i < p.len() {
            assert(p[i] == ls[i] && all[i] == ks[i]);
        }
    }
    lemma_flat(ks, k);
    lemma_run_both(zero, ks.flatten(), k, mid);
}

proof fn lemma_flat(ks: Seq<Seq<Script>>, k: Seq<Script>)
    ensures
        ks.push(k).flatten() == ks.flatten() + k,
{
    ks.lemma_flatten_push(k);
}

/// First `a`, then `b`.
pub proof fn lemma_run_both(db: SDb, a: Seq<Script>, b: Seq<Script>, mid: SDb)
    requires
        run_all(db, a) == Some(mid),
    ensures
        run_all(db, a + b) == run_all(mid, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_run_both(db, a, b.drop_last(), mid);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

// --- real lives are such ---

/// The transactions that wrote and that no crash takes back.
pub open spec fn acknowledged<D: Disk>(d: &Sql<D>) -> Seq<Script> {
    let n = d.log().done.len();
    d.log().done.take(if d.torn() is Some && d.late() == 0 {
        n - 1
    } else {
        n - d.late()
    })
}

/// Those that a crash now may keep.
pub open spec fn may_keep<D: Disk>(d: &Sql<D>, k: Seq<Script>) -> bool {
    ||| k == d.log().done
    ||| d.torn() is Some && k == d.log().done.drop_last()
    ||| d.maybe() matches Some(x) && k == d.log().done.push(x)
    ||| k.is_prefix_of(d.log().done) && d.log().done.len() <= k.len() + d.late()
}

/// What a crash leaves is what these transactions lead to.
pub proof fn lemma_left<D: Disk>(d: &Sql<D>, s: KvMap)
    requires
        d.sound(),
        d.left(s),
    ensures
        is_rel(s),
        exists|k: Seq<Script>| #[trigger] may_keep(d, k) && run_all(d.log().first, k) == Some(rel(s)),
{
    d.theorem();
    let done = d.log().done;
    if rel(s) == d.tables() {
        assert(may_keep(d, done));
    } else if d.torn() == Some(rel(s)) {
        assert(may_keep(d, done.drop_last()));
    } else if d.late() > 0 && among(d.log(), d.late(), rel(s)) {
        let i = choose|i: int| 0 <= i <= done.len() <= i + d.late() && #[trigger] run_all(d.log().first, done.take(i)) == Some(rel(s));
        assert(may_keep(d, done.take(i)));
    } else {
        let k = done.push(d.maybe()->0);
        assert(k.drop_last() =~= done);
        assert(may_keep(d, k));
    }
}

/// `Sql::open` was cut off, or failed, with the device at `end`, one of the states it went through (`harmless`) or its last (`lemma_rest`).
pub proof fn lemma_sql_in_open(m: Media, end: Media)
    requires
        no_worse(m, end),
    ensures
        sql_lived(SqlLife { start: Some(m), used: None, end }),
{
}

pub proof fn lemma_kept_more<D: Disk>(d: &Sql<D>, k: Seq<Script>)
    requires
        d.sound(),
        may_keep(d, k),
    ensures
        acknowledged(d).is_prefix_of(k),
        k.is_prefix_of(d.log().done) || d.log().done.is_prefix_of(k) && k.len() == d.log().done.len() + 1,
{
    let done = d.log().done;
    let told = acknowledged(d);
    d.theorem();
    assert(told =~= k.take(told.len() as int));
    if k.len() <= done.len() {
        assert(k =~= done.take(k.len() as int));
    } else {
        assert(done =~= k.take(done.len() as int));
    }
}

/// What `x` holds after a crash: the tables after a beginning of the log that has all of `sure`, and perhaps one transaction more than the log.
pub open spec fn survives<D: Disk>(d: &Sql<D>, sure: Seq<Script>, x: KvMap) -> bool {
    is_rel(x) && exists|k: Seq<Script>| #[trigger] may_keep(d, k) && sure.is_prefix_of(k) && run_all(d.log().first, k) == Some(rel(x))
}

pub open spec fn surviving<D: Disk>(d: &Sql<D>, sure: Seq<Script>) -> spec_fn(KvMap) -> bool {
    |x: KvMap| survives(d, sure, x)
}

/// The first `n` of `done`, which the log has, are there after a crash.
pub proof fn lemma_survives<D: Disk>(d: &Sql<D>, done: Seq<Script>, n: nat, m: Media)
    requires
        d.sound(),
        done.is_prefix_of(d.log().done),
        n <= acknowledged(d).len(),
        n <= done.len(),
        past(&d.db()).last().crashes_to(m),
    ensures
        reopens(m, surviving(d, done.take(n as int))),
{
    hide(recovers_to);
    hide(past);
    hide(may_keep);
    d.theorem();
    let sure = done.take(n as int);
    assert(reopens(m, |x: KvMap| d.left(x)));
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(m).contains(r) implies r is Some && survives(d, sure, r->0) by {
        assert(d.left(r->0));
        lemma_left(d, r->0);
        let k = choose|k: Seq<Script>| #[trigger] may_keep(d, k) && run_all(d.log().first, k) == Some(rel(r->0));
        lemma_kept_more(d, k);
        let a = acknowledged(d);
        assert(sure =~= k.take(n as int)) by {
            assert forall|i: int| 0 <= i < n implies done[i] == #[trigger] k[i] by {
                assert(k[i] == a[i]);
                assert(d.log().done[i] == a[i]);
            }
        }
    }
}

/// The crash struck between two calls.
pub proof fn lemma_sql_at_rest<D: Disk>(d: &Sql<D>, start: Option<Media>) -> (l: SqlLife)
    requires
        d.sound(),
        sql_began(start, d.log().first),
    ensures
        sql_lived(l),
        l.start == start,
        l.end == past(&d.db()).last(),
        l.used matches Some(u) && u.first == d.log().first && u.told == acknowledged(d) && u.made == d.log().done && u.ends == ISet::new(|k: Seq<Script>| may_keep(d, k)),
{
    hide(recovers_to);
    hide(past);
    d.theorem();
    let u = SqlUsed { first: d.log().first, told: acknowledged(d), made: d.log().done, ends: ISet::new(|k: Seq<Script>| may_keep(d, k)) };
    let l = SqlLife { start, used: Some(u), end: past(&d.db()).last() };
    assert forall|k: Seq<Script>| #[trigger] u.ends.contains(k) implies kept_more(u, k) by {
        lemma_kept_more(d, k);
    }
    assert forall|n: Media| #[trigger] l.end.crashes_to(n) implies reopens(n, |s: KvMap| sql_left(u, s)) by {
        assert(reopens(n, |s: KvMap| d.left(s)));
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && sql_left(u, r->0) by {
            assert(d.left(r->0));
            lemma_left(d, r->0);
            let k = choose|k: Seq<Script>| #[trigger] may_keep(d, k) && run_all(d.log().first, k) == Some(rel(r->0));
            assert(u.ends.contains(k));
        }
    }
    l
}

/// It struck inside a call of `Sql::run`, or `run_lazy`, that took the database from `a` to `b`, or would have. `a` was not dead: a dead one touches no device.
pub proof fn lemma_sql_in_call<D: Disk>(a: &Sql<D>, b: &Sql<D>, lazy: bool, k: int, start: Option<Media>) -> (l: SqlLife)
    requires
        a.sound(),
        b.sound(),
        !a.dead(),
        Sql::crash_safe(a, b),
        Sql::one_more(a, b),
        Sql::later(a, b, lazy),
        grows(a.log(), b.log()),
        past(&a.db()).len() <= k < past(&b.db()).len(),
        sql_began(start, a.log().first),
    ensures
        sql_lived(l),
        l.start == start,
        l.end == past(&b.db())[k],
        l.used matches Some(u) && u.first == a.log().first && u.told == acknowledged(a) && u.made == a.log().done && u.ends == ISet::new(
            |k: Seq<Script>| may_keep(a, k) || may_keep(b, k),
        ),
{
    hide(recovers_to);
    hide(past);
    a.theorem();
    b.theorem();
    let u = SqlUsed {
        first: a.log().first,
        told: acknowledged(a),
        made: a.log().done,
        ends: ISet::new(|k: Seq<Script>| may_keep(a, k) || may_keep(b, k)),
    };
    let l = SqlLife { start, used: Some(u), end: past(&b.db())[k] };
    assert forall|k: Seq<Script>| #[trigger] u.ends.contains(k) implies kept_more(u, k) by {
        assert(may_keep(a, k) || may_keep(b, k));
    }
    assert forall|n: Media| #[trigger] l.end.crashes_to(n) implies reopens(n, |s: KvMap| sql_left(u, s)) by {
        Sql::lemma_power_in_call(a, b, k, n);
        let ok = |s: KvMap| a.left(s) || b.left(s);
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && sql_left(u, r->0) by {
            assert(ok(r->0));
            let d = if a.left(r->0) { a } else { b };
            lemma_left(d, r->0);
            let k = choose|k: Seq<Script>| #[trigger] may_keep(d, k) && run_all(d.log().first, k) == Some(rel(r->0));
            assert(u.ends.contains(k));
        }
    }
    l
}

/// The crash struck while a flush was out that was shared (`many::Flight`), or while it landed: `a` is the database that lent its device, at any time until it is back, and `b` the one that has it
/// again (`Flight::landed`). Until then nothing of the flight is in the history of `a`, so all its moments are among those between `a` and `b`.
pub proof fn lemma_sql_in_flight<D: Disk>(a: &Sql<D>, b: &Sql<D>, k: int, start: Option<Media>) -> (l: SqlLife)
    requires
        a.sound(),
        b.sound(),
        !a.dead(),
        Sql::settled(a, b),
        Sql::crash_safe(a, b),
        past(&a.db()).len() <= k < past(&b.db()).len(),
        sql_began(start, a.log().first),
    ensures
        sql_lived(l),
        l.start == start,
        l.end == past(&b.db())[k],
        l.used matches Some(u) && u.first == a.log().first && u.told == acknowledged(a) && u.made == a.log().done,
{
    a.theorem();
    lemma_sql_in_call(a, b, true, k, start)
}

/// Whatever a client knows to be `safe` is there after a crash, however much later: `s` is the database at any later time (`Session::ran`, `Many::close_after`), also while its device is
/// out for a flush, and the power fails.
pub proof fn theorem_safe<D: Disk>(tracked t: &Told, s: Sql<D>, m: Media)
    requires
        s.sound(),
        grows(t.log(), s.log()),
        t.safe() <= acknowledged(&s).len(),
        past(&s.db()).last().crashes_to(m),
    ensures
        reopens(m, surviving(&s, t.log().done.take(t.safe() as int))),
{
    t.theorem();
    lemma_survives(&s, t.log().done, t.safe(), m);
}

} // verus!
