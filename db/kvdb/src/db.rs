//! The layers as one database. The calls are `db_txn::db::TxnDb`'s; here are how one starts, and what holds of it down to
//! the device: `theorem` (between calls), `lemma_power_in_call` and `lemma_power_in_commit` (inside one).
use db_disk::disk::*;
use db_txn::db::TxnDb;
#[cfg(verus_only)]
use db_txn::db::{crash_safe, crash_safe_commit};
#[allow(unused_imports)]
use db_txn::history::*;
use db_txn::mvcc::Mvcc;
#[allow(unused_imports)]
use db_txn::store::VersionedStore;
use dbpager::kv::*;
#[cfg(verus_only)]
use dbpager::vol::cramped;
#[allow(unused_imports)]
use dbspec::bytes::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

pub type Db<D> = TxnDb<Mvcc<TreeKv<D>>>;

/// The device the database is on. `trace` in it is every state the device entered, oldest first; `media` is the present one.
pub open spec fn device<D: Disk>(d: &Db<D>) -> DiskState {
    d.store().kv().dev()
}

/// `n` can be opened, and whatever opening it returns is one of the states `ok`.
pub open spec fn reopens(n: Media, ok: spec_fn(KvMap) -> bool) -> bool {
    forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> r is Some && ok(r->0)
}

/// A new, empty database on a device nobody looks at yet: a crash before this returns can leave anything. Of the device's
/// blocks one is a header, `log` are the log and the rest are pages.
pub fn create<D: Disk>(dev: D, log: u64) -> (r: Result<Db<D>, DbError>)
    requires
        dev@.ready(),
    ensures
        r matches Ok(d) ==> {
            &&& d.inv()
            &&& !d.dead()
            &&& d.history() == Seq::<Event>::empty()
            &&& d.init() == KvMap::empty()
            &&& d.state() == d.init()
        },
{
    let kv = TreeKv::create(dev, log)?;
    Ok(TxnDb::open(Mvcc::open(kv)))
}

/// Whatever opening `n` returns, opening `m` could have returned.
pub open spec fn no_worse(m: Media, n: Media) -> bool {
    forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> recovers_to(m).contains(r)
}

/// Opens whatever the device holds, and refuses what is not a whole database (`TreeKv::open`). Of a device whose every
/// crash outcome is a database (`reopens`, which `theorem` and the lemmas after it give; `lemma_reopened` puts the two
/// together), it returns one of the outcomes, and a crash while it runs leaves a device that is no worse. Of any other
/// bytes, on a device that does not fail, it returns what a crash there could give, or an error. Reads every page in use.
pub fn open<D: Disk>(dev: D) -> (r: Result<Db<D>, DbError>)
    requires
        dev@.ready(),
    ensures
        r matches Ok(d) ==> {
            let m = dev@.media;
            &&& d.inv()
            &&& !d.dead()
            &&& d.history() == Seq::<Event>::empty()
            &&& d.state() == d.init()
            &&& !dev@.faulty || !recovers_to(m).contains(None) ==> recovers_to(m).contains(Some(d.init()))
            &&& !recovers_to(m).contains(None) ==> forall|k: int, n: Media|
                dev@.trace.len() <= k < device(&d).trace.len() && #[trigger] (#[trigger] device(&d).trace[k]).crashes_to(n) ==> no_worse(m, n)
        },
        r is Err ==> {
            ||| dev@.faulty
            ||| recovers_to(dev@.media).contains(None)
            ||| cramped(dev@.media.cur)
            ||| dev@.blocks() > usize::MAX
        },
{
    let ghost (m0, t0) = (dev@.media, dev@.trace.len());
    let kv = TreeKv::open(dev)?;
    let d = TxnDb::open(Mvcc::open(kv));
    proof {
        lemma_past(&d);
        if !recovers_to(m0).contains(None) {
            lemma_no_worse(m0, t0, &d);
        }
    }
    Ok(d)
}

/// `open` without the look at every page, for a caller that has proved what the device holds.
pub fn open_known<D: Disk>(dev: D) -> (r: Result<Db<D>, DbError>)
    requires
        dev@.ready(),
        !recovers_to(dev@.media).contains(None),
    ensures
        r matches Ok(d) ==> {
            &&& d.inv()
            &&& !d.dead()
            &&& d.history() == Seq::<Event>::empty()
            &&& recovers_to(dev@.media).contains(Some(d.init()))
            &&& d.state() == d.init()
            &&& forall|k: int, n: Media|
                dev@.trace.len() <= k < device(&d).trace.len() && #[trigger] (#[trigger] device(&d).trace[k]).crashes_to(n)
                    ==> no_worse(dev@.media, n)
        },
{
    let ghost (m0, t0) = (dev@.media, dev@.trace.len());
    let kv = TreeKv::open_known(dev)?;
    let d = TxnDb::open(Mvcc::open(kv));
    proof {
        lemma_past(&d);
        lemma_no_worse(m0, t0, &d);
    }
    Ok(d)
}

proof fn lemma_no_worse<D: Disk>(m0: Media, t0: nat, d: &Db<D>)
    requires
        d.inv(),
        forall|k: int, r: Option<KvMap>| t0 <= k < d.hist().len() && #[trigger] d.hist()[k].contains(r) ==> recovers_to(m0).contains(r),
    ensures
        forall|k: int, n: Media|
            t0 <= k < device(d).trace.len() && #[trigger] (#[trigger] device(d).trace[k]).crashes_to(n) ==> no_worse(m0, n),
{
    lemma_past(d);
    assert forall|k: int, n: Media|
        t0 <= k < device(d).trace.len() && #[trigger] (#[trigger] device(d).trace[k]).crashes_to(n) implies no_worse(m0, n) by {
        lemma_restart(device(d).trace[k], n);
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies recovers_to(m0).contains(r) by {
            assert(d.hist()[k].contains(r));
        }
    }
}

/// Of a device that reopens to the states `ok`, `open` returns one of those states; and it meets `open_known`'s precondition.
pub proof fn lemma_reopened(n: Media, ok: spec_fn(KvMap) -> bool)
    requires
        reopens(n, ok),
    ensures
        !recovers_to(n).contains(None),
        forall|s: KvMap| #[trigger] recovers_to(n).contains(Some(s)) ==> ok(s),
{
}

/// The history the layers speak of is the device's trace.
pub proof fn lemma_past<D: Disk>(d: &Db<D>)
    requires
        d.inv(),
    ensures
        d.hist() == device(d).trace.map_values(|m: Media| recovers_to(m)),
        device(d).trace.len() > 0,
        device(d).trace.last() == device(d).media,
{
    d.lemma_store();
    d.store().lemma_kv();
    d.store().kv().lemma_hist();
    d.store().kv().lemma_dev();
}

/// The claim, between any two calls: the committed transactions are strictly serializable, and if the machine stops now,
/// or the process does, the device found afterwards can be opened, to a state that has every synced transaction, each
/// transaction whole or not at all.
pub proof fn theorem<D: Disk>(d: &Db<D>)
    requires
        d.inv(),
    ensures
        well_formed(d.history()),
        strictly_serializable(d.history(), d.init(), d.state()),
        forall|n: Media| #[trigger]
            device(d).media.crashes_to(n) ==> reopens(n, |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s)),
{
    d.theorem();
    lemma_past(d);
    assert forall|n: Media| #[trigger] device(d).media.crashes_to(n) implies reopens(
        n,
        |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s),
    ) by {
        lemma_restart(device(d).media, n);
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && crash_consistent(
            d.history(),
            d.init(),
            d.state(),
            r->0,
        ) by {
            assert(d.hist().last().contains(r));
        }
    }
}

/// The same when the crash strikes inside a call from `a` to `b`: the state is as if the call had not happened, or had.
pub proof fn lemma_power_in_call<D: Disk>(a: &Db<D>, b: &Db<D>, k: int, n: Media)
    requires
        a.inv(),
        b.inv(),
        crash_safe(a, b),
        device(a).trace.len() <= k < device(b).trace.len(),
        device(b).trace[k].crashes_to(n),
    ensures
        reopens(
            n,
            |s: KvMap| crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(b.history(), b.init(), b.state(), s),
        ),
{
    lemma_past(a);
    lemma_past(b);
    lemma_restart(device(b).trace[k], n);
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && (crash_consistent(
        a.history(),
        a.init(),
        a.state(),
        r->0,
    ) || crash_consistent(b.history(), b.init(), b.state(), r->0)) by {
        assert(b.hist()[k].contains(r));
    }
}

/// Inside `commit(t)`, which commits and then syncs, the crash may also fall between the two.
pub proof fn lemma_power_in_commit<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat, k: int, n: Media)
    requires
        a.inv(),
        b.inv(),
        crash_safe_commit(a, b, t),
        device(a).trace.len() <= k < device(b).trace.len(),
        device(b).trace[k].crashes_to(n),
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
    lemma_restart(device(b).trace[k], n);
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies r is Some && (crash_consistent(
        a.history(),
        a.init(),
        a.state(),
        r->0,
    ) || crash_consistent(a.history().push(Event::Commit { t }), a.init(), b.state(), r->0) || crash_consistent(b.history(), b.init(), b.state(), r->0)) by {
        assert(b.hist()[k].contains(r));
    }
}

} // verus!
