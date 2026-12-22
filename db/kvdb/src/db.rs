//! The layers as one database. The calls are `db_txn::db::TxnDb`'s; here are how one starts, and what holds of it down to
//! the two devices: `theorem` (between calls), `lemma_power_in_call` and `lemma_power_in_commit` (inside one).
use db_disk::disk::Disk;
use db_txn::db::TxnDb;
#[cfg(verus_only)]
use db_txn::db::{crash_safe, crash_safe_commit};
#[allow(unused_imports)]
use db_txn::history::*;
use db_txn::mvcc::Mvcc;
#[allow(unused_imports)]
use db_txn::store::VersionedStore;
#[allow(unused_imports)]
use dbpager::duo::Moment;
use dbpager::kv::*;
#[allow(unused_imports)]
use dbspec::bytes::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

pub type Db<L, P> = TxnDb<Mvcc<TreeKv<L, P>>>;

/// Every state the two devices were in since the database was opened, oldest first.
pub open spec fn past<L: Disk, P: Disk>(d: &Db<L, P>) -> Seq<Moment> {
    d.store().kv().past()
}

/// What the two devices are now.
pub open spec fn devices<L: Disk, P: Disk>(d: &Db<L, P>) -> Moment {
    d.store().kv().devices()
}

/// The two devices can be found as `n` after a crash at `m`.
pub open spec fn crashes_to(m: Moment, n: Moment) -> bool {
    m.log.crashes_to(n.log) && m.file.crashes_to(n.file)
}

/// `n` can be opened, and whatever opening it returns is one of the states `ok`.
pub open spec fn reopens(n: Moment, ok: spec_fn(KvMap) -> bool) -> bool {
    forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> r is Some && ok(r->0)
}

/// A new, empty database on two devices nobody looks at yet: a crash before this returns can leave anything.
pub fn create<L: Disk, P: Disk>(log: L, file: P) -> (r: Result<Db<L, P>, DbError>)
    requires
        log@.ready(),
        file@.ready(),
    ensures
        r matches Ok(d) ==> {
            &&& d.inv()
            &&& !d.dead()
            &&& d.history() == Seq::<Event>::empty()
            &&& d.init() == KvMap::empty()
            &&& d.state() == d.init()
        },
{
    let kv = TreeKv::create(log, file)?;
    Ok(TxnDb::open(Mvcc::open(kv)))
}

/// Whatever opening `n` returns, opening `m` could have returned.
pub open spec fn no_worse(m: Moment, n: Moment) -> bool {
    forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> recovers_to(m).contains(r)
}

/// Opens whatever the two devices hold, and refuses what is not a whole database (`TreeKv::open`). Of devices whose every
/// crash outcome is a database (`reopens`, which `theorem` and the lemmas after it give; `lemma_reopened` puts the two
/// together), it returns one of the outcomes, and a crash while it runs leaves devices that are no worse. Of any other
/// bytes, on devices that do not fail, it returns what a crash there could give, or an error. Reads every page in use.
pub fn open<L: Disk, P: Disk>(log: L, file: P) -> (r: Result<Db<L, P>, DbError>)
    requires
        log@.ready(),
        file@.ready(),
    ensures
        r matches Ok(d) ==> {
            let m = Moment { log: log@.media, file: file@.media };
            &&& d.inv()
            &&& !d.dead()
            &&& d.history() == Seq::<Event>::empty()
            &&& d.state() == d.init()
            &&& !(log@.faulty || file@.faulty) || !recovers_to(m).contains(None) ==> recovers_to(m).contains(Some(d.init()))
            &&& !recovers_to(m).contains(None) ==> forall|k: int, n: Moment|
                0 <= k < past(&d).len() && #[trigger] crashes_to(#[trigger] past(&d)[k], n) ==> no_worse(m, n)
        },
        r is Err ==> {
            ||| log@.faulty
            ||| file@.faulty
            ||| recovers_to(Moment { log: log@.media, file: file@.media }).contains(None)
            ||| log@.blocks() < 3
            ||| file@.blocks() > usize::MAX
        },
{
    let ghost m0 = Moment { log: log@.media, file: file@.media };
    let kv = TreeKv::open(log, file)?;
    let d = TxnDb::open(Mvcc::open(kv));
    proof {
        lemma_past(&d);
        if !recovers_to(m0).contains(None) {
            lemma_no_worse(m0, &d);
        }
    }
    Ok(d)
}

/// `open` without the look at every page, for a caller that has proved what the devices hold.
pub fn open_known<L: Disk, P: Disk>(log: L, file: P) -> (r: Result<Db<L, P>, DbError>)
    requires
        log@.ready(),
        file@.ready(),
        !recovers_to(Moment { log: log@.media, file: file@.media }).contains(None),
    ensures
        r matches Ok(d) ==> {
            let m = Moment { log: log@.media, file: file@.media };
            &&& d.inv()
            &&& !d.dead()
            &&& d.history() == Seq::<Event>::empty()
            &&& recovers_to(m).contains(Some(d.init()))
            &&& d.state() == d.init()
            &&& forall|k: int, n: Moment|
                0 <= k < past(&d).len() && #[trigger] crashes_to(#[trigger] past(&d)[k], n) ==> no_worse(m, n)
        },
{
    let ghost m0 = Moment { log: log@.media, file: file@.media };
    let kv = TreeKv::open_known(log, file)?;
    let d = TxnDb::open(Mvcc::open(kv));
    proof {
        lemma_past(&d);
        lemma_no_worse(m0, &d);
    }
    Ok(d)
}

proof fn lemma_no_worse<L: Disk, P: Disk>(m0: Moment, d: &Db<L, P>)
    requires
        d.inv(),
        forall|k: int, r: Option<KvMap>| 0 <= k < d.hist().len() && #[trigger] d.hist()[k].contains(r) ==> recovers_to(m0).contains(r),
    ensures
        forall|k: int, n: Moment| 0 <= k < past(d).len() && #[trigger] crashes_to(#[trigger] past(d)[k], n) ==> no_worse(m0, n),
{
    lemma_past(d);
    assert forall|k: int, n: Moment| 0 <= k < past(d).len() && #[trigger] crashes_to(#[trigger] past(d)[k], n) implies no_worse(
        m0,
        n,
    ) by {
        lemma_restart(past(d)[k], n);
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies recovers_to(m0).contains(r) by {
            assert(d.hist()[k].contains(r));
        }
    }
}

/// Of devices that reopen to the states `ok`, `open` returns one of those states; and they meet `open_known`'s precondition.
pub proof fn lemma_reopened(n: Moment, ok: spec_fn(KvMap) -> bool)
    requires
        reopens(n, ok),
    ensures
        !recovers_to(n).contains(None),
        forall|s: KvMap| #[trigger] recovers_to(n).contains(Some(s)) ==> ok(s),
{
}

/// The history the layers speak of is that of the devices.
pub proof fn lemma_past<L: Disk, P: Disk>(d: &Db<L, P>)
    requires
        d.inv(),
    ensures
        d.hist() == past(d).map_values(|m: Moment| recovers_to(m)),
        !d.dead() ==> past(d).len() > 0 && past(d).last() == devices(d),
{
    d.lemma_store();
    d.store().lemma_kv();
    d.store().kv().lemma_hist();
    if !d.dead() {
        d.store().kv().lemma_devices();
    }
}

/// The claim, between any two calls: the committed transactions are strictly serializable, and if the machine stops now,
/// or the process does, the devices found afterwards can be opened, to a state that has every synced transaction, each
/// transaction whole or not at all.
pub proof fn theorem<L: Disk, P: Disk>(d: &Db<L, P>)
    requires
        d.inv(),
    ensures
        well_formed(d.history()),
        strictly_serializable(d.history(), d.init(), d.state()),
        past(d).len() > 0,
        !d.dead() ==> past(d).last() == devices(d),
        forall|n: Moment| #[trigger]
            crashes_to(past(d).last(), n) ==> reopens(n, |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s)),
{
    d.theorem();
    lemma_past(d);
    assert forall|n: Moment| #[trigger] crashes_to(past(d).last(), n) implies reopens(
        n,
        |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s),
    ) by {
        lemma_restart(past(d).last(), n);
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && crash_consistent(
            d.history(),
            d.init(), d.state(),
            r->0,
        ) by {
            assert(d.hist().last().contains(r));
        }
    }
}

/// The same when the crash strikes inside a call from `a` to `b`: the state is as if the call had not happened, or had.
pub proof fn lemma_power_in_call<L: Disk, P: Disk>(a: &Db<L, P>, b: &Db<L, P>, k: int, n: Moment)
    requires
        a.inv(),
        b.inv(),
        crash_safe(a, b),
        past(a).len() <= k < past(b).len(),
        crashes_to(past(b)[k], n),
    ensures
        reopens(
            n,
            |s: KvMap| crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(b.history(), b.init(), b.state(), s),
        ),
{
    lemma_past(a);
    lemma_past(b);
    lemma_restart(past(b)[k], n);
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && (crash_consistent(
        a.history(),
        a.init(), a.state(),
        r->0,
    ) || crash_consistent(b.history(), b.init(), b.state(), r->0)) by {
        assert(b.hist()[k].contains(r));
    }
}

/// Inside `commit(t)`, which commits and then syncs, the crash may also fall between the two.
pub proof fn lemma_power_in_commit<L: Disk, P: Disk>(a: &Db<L, P>, b: &Db<L, P>, t: nat, k: int, n: Moment)
    requires
        a.inv(),
        b.inv(),
        crash_safe_commit(a, b, t),
        past(a).len() <= k < past(b).len(),
        crashes_to(past(b)[k], n),
    ensures
        reopens(
            n,
            |s: KvMap|
                crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(a.history().push(Event::Commit { t }), a.init(), b.state(), s)
                    || crash_consistent(b.history(), b.init(), b.state(), s),
        ),
{
    lemma_past(a);
    lemma_past(b);
    lemma_restart(past(b)[k], n);
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && (crash_consistent(
        a.history(),
        a.init(), a.state(),
        r->0,
    ) || crash_consistent(a.history().push(Event::Commit { t }), a.init(), b.state(), r->0) || crash_consistent(b.history(), b.init(), b.state(), r->0)) by {
        assert(b.hist()[k].contains(r));
    }
}

} // verus!
