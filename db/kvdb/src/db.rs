//! The layers as one database. The calls are `db_txn::db::TxnDb`'s; here are how one starts, and what holds of it down to
//! the device: `theorem` (between calls), `lemma_power_in_call` and `lemma_power_in_commit` (inside one).
use db_disk::disk::*;
#[allow(unused_imports)]
use db_disk::part::*;
use db_txn::db::TxnDb;
#[cfg(verus_only)]
use db_txn::db::{crash_safe, crash_safe_commit};
#[allow(unused_imports)]
use db_txn::history::*;
use db_txn::mvcc::Mvcc;
#[allow(unused_imports)]
use db_txn::store::VersionedStore;
use db_disk::either::Flushes;
use dbpager::duo::Content;
#[cfg(verus_only)]
use dbpager::duo::{kind_found, kind_kept};
use dbpager::kv::*;
#[cfg(verus_only)]
use dbpager::pager::too_small;
#[cfg(verus_only)]
use dbpager::store::{gave_up, open_calls, sized};
#[cfg(verus_only)]
use dbtree::space::{mass, WORTH};
#[cfg(verus_only)]
use dbpager::refused::fair;
#[cfg(verus_only)]
use dbpager::vol::{checked_calls, gave_up_checked};
use dbpager::vol::NotOpened;
#[allow(unused_imports)]
use dbspec::bytes::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

pub type Db<D> = TxnDb<Mvcc<TreeKv<D>>>;

/// The device the database is on. `trace` in it is every state it entered, oldest first; `media` is the present one.
pub open spec fn device<D: Disk>(d: &Db<D>) -> DiskState {
    d.store().kv().dev()
}

/// How often a commit flushes: twice, or once if the database was created so. What it is once it is for ever, and the file says it (`kind::theorem_kind`).
pub open spec fn flushes<D: Disk>(d: &Db<D>) -> Flushes {
    d.store().kv().flushes()
}

/// The state of `past` from which on block 0 of the file has said that: when the database was made or opened, or before the opening if every crash there
/// left a database (`kind::lemma_in_use`).
pub open spec fn since<D: Disk>(d: &Db<D>) -> nat {
    d.store().kv().since()
}

pub fn flushes_exec<D: Disk>(d: &Db<D>) -> (k: Flushes)
    ensures
        k == flushes(d),
{
    d.store_ref().kv_ref().flushes_exec()
}

/// Every state the device was in, oldest first, also before the database was opened.
pub open spec fn past<D: Disk>(d: &Db<D>) -> Seq<Media> {
    device(d).trace
}

/// `n` holds a database, and whatever opening it returns is one of the states `ok`.
pub open spec fn reopens(n: Media, ok: spec_fn(KvMap) -> bool) -> bool {
    possible(recovers_to(n)) && forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> r is Some && ok(r->0)
}

/// A new, empty database for tables, as `Sql::create` makes it, on a device nobody looks at yet: a crash before this returns can leave anything. Of the device's
/// blocks one is a header, two logs for batches of `log - 1` blocks follow (`dbpager::duo::parts_for`), and the rest are pages and their tables.
pub fn create<D: Disk>(dev: D, log: u64) -> (r: Result<Db<D>, DbError>)
    requires
        dev@.ready(),
    ensures
        r matches Ok(d) ==> {
            &&& d.inv()
            &&& !d.dead()
            &&& d.lent() is None
            &&& d.history() == Seq::<Event>::empty()
            &&& d.init() == KvMap::empty()
            &&& d.state() == d.init()
            &&& d.waiting() == 0
            &&& steps(dev@, device(&d), any())
            &&& d.store().kv().log_blocks() == log - 1
            &&& flushes(&d) is Two
        },
        r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
{
    create_for(dev, log, Content::Tables)
}

/// `create` of a file for `what`, which block 0 will say (`dbpager::duo::made_for`). Nothing else depends on it.
pub fn create_for<D: Disk>(dev: D, log: u64, what: Content) -> (r: Result<Db<D>, DbError>)
    requires
        dev@.ready(),
    ensures
        r matches Ok(d) ==> {
            &&& d.inv()
            &&& !d.dead()
            &&& d.lent() is None
            &&& d.history() == Seq::<Event>::empty()
            &&& d.init() == KvMap::empty()
            &&& d.state() == d.init()
            &&& d.waiting() == 0
            &&& steps(dev@, device(&d), any())
            &&& d.store().kv().log_blocks() == log - 1
            &&& flushes(&d) is Two
        },
        r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
{
    create_as(dev, log, what, Flushes::Two)
}

/// `create_for`, of a database whose commits flush as often as `k` says. With one flush a commit is as durable as with two, on a drive that keeps the premise
/// (`theorem` asks of neither which it is). What a drive that does not can do is in docs/db/pager/interface.md, and `open` writes all of the log, so it costs more
/// (`dbpager::store::open_calls`).
pub fn create_as<D: Disk>(dev: D, log: u64, what: Content, k: Flushes) -> (r: Result<Db<D>, DbError>)
    requires
        dev@.ready(),
    ensures
        r matches Ok(d) ==> {
            &&& d.inv()
            &&& !d.dead()
            &&& d.lent() is None
            &&& d.history() == Seq::<Event>::empty()
            &&& d.init() == KvMap::empty()
            &&& d.state() == d.init()
            &&& d.waiting() == 0
            &&& steps(dev@, device(&d), any())
            &&& d.store().kv().log_blocks() == log - 1
            &&& flushes(&d) == k
        },
        r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
{
    let kv = TreeKv::create_as(dev, log, what, k)?;
    Ok(TxnDb::start(Mvcc::open(kv)))
}

/// Opens whatever the device holds, and refuses what is not a whole database (`TreeKv::open`). Of a device whose every
/// crash outcome is a database (`reopens`, which `theorem` and the lemmas after it give; `lemma_reopened` puts the two
/// together), it returns one of the outcomes, and fails only if the device does. A crash while it runs, or after it
/// failed, leaves such a device no worse (`harmless`); on failure the device comes back. Of any other bytes, on a device that
/// does not fail, it returns what a crash there could give, or an error. Reads every page in use.
pub fn open<D: Disk>(dev: D) -> (r: Result<Db<D>, NotOpened<D>>)
    requires
        dev@.ready(),
    ensures
        r matches Ok(d) ==> {
            let m = dev@.media;
            &&& d.inv()
            &&& !d.dead()
            &&& d.lent() is None
            &&& d.history() == Seq::<Event>::empty()
            &&& d.state() == d.init()
            &&& d.waiting() == 0
            &&& !dev@.faulty || !recovers_to(m).contains(None) ==> recovers_to(m).contains(Some(d.init()))
            &&& steps(dev@, device(&d), any())
            &&& db_disk::disk::calls(dev@, device(&d)) <= checked_calls(flushes(&d), d.store().kv().room().log as int, dev@.blocks() as int)
            &&& !recovers_to(m).contains(None) ==> harmless(dev@, device(&d))
            &&& kind_found(dev@, !recovers_to(m).contains(None), flushes(&d), since(&d))
        },
        r matches Err(e) ==> {
            &&& steps(dev@, e.dev@, any())
            &&& fair(e.why, dev@)
            &&& gave_up_checked(dev@, e.dev@)
            &&& !recovers_to(dev@.media).contains(None) ==> harmless(dev@, e.dev@) && kind_kept(dev@, e.dev@)
            &&& {
                ||| dev@.faulty
                ||| recovers_to(dev@.media).contains(None)
                ||| dev@.blocks() > usize::MAX
            }
        },
{
    hide(steps);
    hide(harmless);
    hide(recovers_to);
    let kv = TreeKv::open(dev)?;
    Ok(TxnDb::start(Mvcc::open(kv)))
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
            &&& d.lent() is None
            &&& d.history() == Seq::<Event>::empty()
            &&& recovers_to(dev@.media).contains(Some(d.init()))
            &&& d.state() == d.init()
            &&& d.waiting() == 0
            &&& steps(dev@, device(&d), any())
            &&& db_disk::disk::calls(dev@, device(&d)) <= open_calls(flushes(&d), d.store().kv().room().log as int, dev@.blocks() as int)
            &&& harmless(dev@, device(&d))
            &&& kind_found(dev@, true, flushes(&d), since(&d))
        },
        r matches Err(e) ==> {
            &&& steps(dev@, e.dev@, any())
            &&& fair(e.why, dev@)
            &&& gave_up(dev@, e.dev@)
            &&& harmless(dev@, e.dev@)
            &&& kind_kept(dev@, e.dev@)
            &&& dev@.faulty || dev@.blocks() > usize::MAX
        },
{
    hide(steps);
    hide(harmless);
    hide(recovers_to);
    let kv = TreeKv::open_known(dev)?;
    Ok(TxnDb::start(Mvcc::open(kv)))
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
        d.hist() == past(d).map_values(|m: Media| recovers_to(m)),
        past(d).len() > 0,
        past(d).last() == device(d).media,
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
        past(d).len() > 0,
        past(d).last() == device(d).media,
        forall|n: Media| #[trigger]
            past(d).last().crashes_to(n) ==> reopens(n, |s: KvMap| crash_consistent(d.history(), d.init(), d.state(), s)),
        !d.dead() && d.waiting() == 0 ==> forall|n: Media| #[trigger] past(d).last().crashes_to(n) ==> reopens(n, |s: KvMap| s == d.state()),
{
    d.theorem();
    lemma_past(d);
    let m = past(d).last();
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

/// How much fits, whatever was written and deleted before. The file has `total` pages for the map: all of the device but the log, twice, and the
/// tables (`sized`, which reads it off the device's header; `create` says what the log is). Of them at most one is in use for each 490 bytes of the entries `s` that are committed, 5 bytes more counted for each, and one.
/// So when a commit of the writes `ws` is refused with `Full` (`TxnDb::crowds`) and the versions have not run out, all pages but as many as `ws` may change at the
/// most (`work`: some 5 for each level of the tree and write) are full to that degree.
pub proof fn lemma_space<D: Disk>(d: &Db<D>, s: Seq<(Bytes, Bytes)>)
    requires
        d.inv(),
        !d.dead(),
        is_scan(s, d.state(), Seq::empty(), None),
    ensures
        sized(device(d), d.store().kv().log_blocks() as int, d.store().kv().total() + 1),
        WORTH * (d.store().kv().total() - d.spare()) <= mass(s) + WORTH,
        forall|ws: Seq<Write>| #[trigger]
            d.crowds(ws) && !d.worn() ==> WORTH * d.store().kv().total() <= mass(s) + WORTH * (work(d.state(), ws) + 1),
{
    d.lemma_store();
    d.lemma_state();
    d.store().lemma_kv();
    d.store().kv().lemma_space(s);
}

/// The same when the crash strikes inside a call from `a` to `b`: the state is as if the call had not happened, or had.
pub proof fn lemma_power_in_call<D: Disk>(a: &Db<D>, b: &Db<D>, k: int, n: Media)
    requires
        a.inv(),
        b.inv(),
        crash_safe(a, b),
        past(a).len() <= k < past(b).len(),
        past(b)[k].crashes_to(n),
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
pub proof fn lemma_power_in_commit<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat, k: int, n: Media)
    requires
        a.inv(),
        b.inv(),
        crash_safe_commit(a, b, t),
        past(a).len() <= k < past(b).len(),
        past(b)[k].crashes_to(n),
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
