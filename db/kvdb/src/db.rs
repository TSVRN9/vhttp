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
use dbpager::duo::*;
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

/// `n` holds a database, and whatever opening it returns is one of the states `ok`.
pub open spec fn reopens(n: Moment, ok: spec_fn(KvMap) -> bool) -> bool {
    possible(recovers_to(n)) && forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> r is Some && ok(r->0)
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

/// Opens the database that a crash, or an orderly end, left on the two devices. What it requires follows from `reopens`,
/// which `theorem` and the lemmas after it give; `lemma_reopened` puts the two together. A crash while this runs, or after
/// it failed, leaves devices that are no worse; on failure the devices come back with every state they were in.
pub fn open<L: Disk, P: Disk>(log: L, file: P) -> (r: Result<Db<L, P>, NotOpened<L, P>>)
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
            &&& forall|k: int| 0 <= k < past(&d).len() ==> no_worse(m, #[trigger] past(&d)[k])
        },
        r matches Err(e) ==> {
            let m = Moment { log: log@.media, file: file@.media };
            &&& e.past@ == open_past(log@, e.log@, file@, e.file@)
            &&& forall|k: int| 0 <= k < e.past@.len() ==> no_worse(m, #[trigger] e.past@[k])
        },
{
    let ghost m0 = Moment { log: log@.media, file: file@.media };
    let kv = match TreeKv::open(log, file) {
        Ok(kv) => kv,
        Err(e) => return Err(e),
    };
    let ghost (h, hist) = (kv.past(), kv.hist());
    proof {
        kv.lemma_hist();
    }
    let d = TxnDb::open(Mvcc::open(kv));
    proof {
        lemma_past(&d);
        assert(d.hist() == hist);
        assert(hist =~= h.map_values(|m: Moment| recovers_to(m)));
        assert(d.hist() =~= past(&d).map_values(|m: Moment| recovers_to(m)));
        assert(d.hist().len() == past(&d).len() && hist.len() == h.len());
        assert forall|k: int| 0 <= k < past(&d).len() implies no_worse(m0, #[trigger] past(&d)[k]) by {
            assert(hist[k] == recovers_to(h[k]));
            assert(d.hist()[k] == recovers_to(past(&d)[k]));
            assert(no_worse(m0, h[k]));
        }
    }
    Ok(d)
}

/// Devices that reopen to the states `ok` meet `open`'s precondition, and it returns one of those states.
pub proof fn lemma_reopened(n: Moment, ok: spec_fn(KvMap) -> bool)
    requires
        reopens(n, ok),
    ensures
        !recovers_to(n).contains(None),
        forall|s: KvMap| #[trigger] recovers_to(n).contains(Some(s)) ==> ok(s),
{
}

/// If every state of opening after a crash at `m` is one of `ok`, so is every one after a crash at `n`, itself no worse.
pub proof fn lemma_reopens(m: Moment, n: Moment, ok: spec_fn(KvMap) -> bool)
    requires
        crashes_to(m, n),
        forall|r: Option<KvMap>| #[trigger] recovers_to(m).contains(r) ==> r is Some && ok(r->0),
    ensures
        reopens(n, ok),
{
    lemma_restart(m, n);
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

/// No commit waits for a flush: what a crash leaves is the committed state, while no call has failed with `Io`.
pub proof fn lemma_synced<L: Disk, P: Disk>(d: &Db<L, P>)
    requires
        d.inv(),
        !d.dead(),
    ensures
        forall|s: KvMap| #[trigger] d.leaves(s) ==> s == d.state(),
{
    d.lemma_store();
    d.store().lemma_kv();
    d.lemma_leaves();
}

/// The claim, between any two calls: the committed transactions are strictly serializable, and if the machine stops now,
/// or the process does, the devices found afterwards can be opened, to a state that has every synced transaction, each
/// transaction whole or not at all; to exactly the committed state, unless a call failed with `Io`.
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
        !d.dead() ==> forall|n: Moment| #[trigger] crashes_to(past(d).last(), n) ==> reopens(n, |s: KvMap| s == d.state()),
{
    d.theorem();
    lemma_past(d);
    let m = past(d).last();
    assert(d.hist().last() == recovers_to(m));
    assert forall|n: Moment| #[trigger] crashes_to(m, n) implies reopens(
        n,
        |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s),
    ) by {
        lemma_reopens(m, n, |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s));
    }
    if !d.dead() {
        d.lemma_store();
        d.lemma_state();
        d.store().lemma_kv();
        d.store().kv().lemma_wf();
        assert forall|n: Moment| #[trigger] crashes_to(m, n) implies reopens(n, |s: KvMap| s == d.state()) by {
            lemma_reopens(m, n, |s: KvMap| s == d.state());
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
    assert(b.hist()[k] == recovers_to(past(b)[k]));
    lemma_reopens(
        past(b)[k],
        n,
        |s: KvMap| crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(b.history(), b.init(), b.state(), s),
    );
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
                crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(
                    a.history().push(Event::Commit { t }),
                    a.init(),
                    b.state(),
                    s,
                ) || crash_consistent(b.history(), b.init(), b.state(), s),
        ),
{
    lemma_past(a);
    lemma_past(b);
    assert(b.hist()[k] == recovers_to(past(b)[k]));
    lemma_reopens(
        past(b)[k],
        n,
        |s: KvMap|
            crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(
                a.history().push(Event::Commit { t }),
                a.init(),
                b.state(),
                s,
            ) || crash_consistent(b.history(), b.init(), b.state(), s),
    );
}

} // verus!
