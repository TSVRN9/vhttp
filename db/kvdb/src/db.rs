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
use dbpager::vol::NotOpened;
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

/// `n` holds a database, and whatever opening it returns is one of the states `ok`.
pub open spec fn reopens(n: Media, ok: spec_fn(KvMap) -> bool) -> bool {
    possible(recovers_to(n)) && forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> r is Some && ok(r->0)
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
            &&& d.waiting() == 0
        },
{
    let kv = TreeKv::create(dev, log)?;
    Ok(TxnDb::open(Mvcc::open(kv)))
}

/// Opens whatever the device holds, and refuses what is not a whole database (`TreeKv::open`). Of a device whose every
/// crash outcome is a database (`reopens`, which `theorem` and the lemmas after it give; `lemma_reopened` puts the two
/// together), it returns one of the outcomes; a crash while it runs, or after it failed, leaves a device that is no worse. Of
/// any other bytes, on a device that does not fail, it returns what a crash there could give, or an error. On failure the
/// device comes back. Reads every page in use.
pub fn open<D: Disk>(dev: D) -> (r: Result<Db<D>, NotOpened<D>>)
    requires
        dev@.ready(),
    ensures
        r matches Ok(d) ==> {
            let s = recovers_to(dev@.media);
            &&& d.inv()
            &&& !d.dead()
            &&& d.history() == Seq::<Event>::empty()
            &&& d.state() == d.init()
            &&& d.waiting() == 0
            &&& !dev@.faulty || !s.contains(None) ==> s.contains(Some(d.init()))
            &&& !s.contains(None) ==> none_worse(dev@, device(&d))
        },
        r matches Err(e) ==> {
            &&& !recovers_to(dev@.media).contains(None) ==> none_worse(dev@, e.dev@)
            &&& dev@.faulty || recovers_to(dev@.media).contains(None) || dev@.blocks() > usize::MAX
        },
{
    let kv = match TreeKv::open(dev) {
        Ok(kv) => kv,
        Err(e) => return Err(e),
    };
    let ghost k = kv;
    let d = TxnDb::open(Mvcc::open(kv));
    proof {
        if !recovers_to(dev@.media).contains(None) {
            lemma_opened(dev@, &k, &d);
        }
    }
    Ok(d)
}

/// `open` without the look at every page, for a caller that has proved what the device holds.
pub fn open_known<D: Disk>(dev: D) -> (r: Result<Db<D>, NotOpened<D>>)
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
            &&& d.waiting() == 0
            &&& none_worse(dev@, device(&d))
        },
        r matches Err(e) ==> none_worse(dev@, e.dev@),
{
    let kv = match TreeKv::open_known(dev) {
        Ok(kv) => kv,
        Err(e) => return Err(e),
    };
    let ghost k = kv;
    let d = TxnDb::open(Mvcc::open(kv));
    proof {
        lemma_opened(dev@, &k, &d);
    }
    Ok(d)
}

/// The layers above the pager do not touch the device while they open.
proof fn lemma_opened<D: Disk>(a: DiskState, k: &TreeKv<D>, d: &Db<D>)
    requires
        k.wf(),
        none_worse(a, k.dev()),
        d.inv(),
        d.hist() == k.hist(),
    ensures
        none_worse(a, device(d)),
{
    hide(recovers_to);
    k.lemma_hist();
    k.lemma_dev();
    lemma_past(d);
    let (t, u, f) = (k.dev().trace, device(d).trace, |m: Media| recovers_to(m));
    assert(t.map_values(f).len() == u.map_values(f).len());
    assert forall|i: int| 0 <= i < u.len() implies recovers_to(#[trigger] u[i]) == recovers_to(t[i]) by {
        assert(u.map_values(f)[i] == t.map_values(f)[i]);
    }
    let e = u.len() - 1;
    assert(u[e] == device(d).media && t[e] == k.dev().media);
    assert forall|i: int| a.trace.len() <= i < u.len() implies no_worse(a.media, #[trigger] u[i]) by {
        assert(no_worse(a.media, t[i]));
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

/// If every state of opening after a crash at `m` is one of `ok`, so is every one after a crash at `n`, itself no worse.
pub proof fn lemma_reopens(m: Media, n: Media, ok: spec_fn(KvMap) -> bool)
    requires
        m.crashes_to(n),
        forall|r: Option<KvMap>| #[trigger] recovers_to(m).contains(r) ==> r is Some && ok(r->0),
    ensures
        reopens(n, ok),
{
    lemma_restart(m, n);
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

/// When no commit waits for a `sync`, as after `commit`, what a crash leaves is the committed state, while no call has failed
/// with `Io`.
pub proof fn lemma_synced<D: Disk>(d: &Db<D>)
    requires
        d.inv(),
        !d.dead(),
        d.waiting() == 0,
    ensures
        forall|s: KvMap| #[trigger] d.leaves(s) ==> s == d.state(),
{
    d.lemma_leaves();
}

/// The claim, between any two calls: the committed transactions are strictly serializable, and if the machine stops now,
/// or the process does, the device found afterwards can be opened, to a state that has every synced transaction, each
/// transaction whole or not at all; to exactly the committed state, unless a call failed with `Io` or a `commit_lazy` still waits
/// for a `sync` (none does when `all_synced(d.history())`: `TxnDb::lemma_none_waits`).
pub proof fn theorem<D: Disk>(d: &Db<D>)
    requires
        d.inv(),
    ensures
        well_formed(d.history()),
        strictly_serializable(d.history(), d.init(), d.state()),
        forall|n: Media| #[trigger]
            device(d).media.crashes_to(n) ==> reopens(n, |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s)),
        !d.dead() && d.waiting() == 0 ==> forall|n: Media| #[trigger] device(d).media.crashes_to(n) ==> reopens(n, |s: KvMap| s == d.state()),
{
    d.theorem();
    lemma_past(d);
    let m = device(d).media;
    assert(d.hist().last() == recovers_to(m));
    assert forall|n: Media| #[trigger] m.crashes_to(n) implies reopens(
        n,
        |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s),
    ) by {
        lemma_reopens(m, n, |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s));
    }
    if !d.dead() && d.waiting() == 0 {
        d.lemma_leaves();
        assert forall|n: Media| #[trigger] m.crashes_to(n) implies reopens(n, |s: KvMap| s == d.state()) by {
            lemma_reopens(m, n, |s: KvMap| s == d.state());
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
    assert(b.hist()[k] == recovers_to(device(b).trace[k]));
    lemma_reopens(
        device(b).trace[k],
        n,
        |s: KvMap| crash_consistent(a.history(), a.init(), a.state(), s) || crash_consistent(b.history(), b.init(), b.state(), s),
    );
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
    assert(b.hist()[k] == recovers_to(device(b).trace[k]));
    lemma_reopens(
        device(b).trace[k],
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
