//! A program over three lives, to see that the theorem speaks of real runs: a commit returns `Ok`, the power fails, the next
//! `open` fails or is cut off, and the one after that finds the commit. Nothing here is needed by the database.
use crate::db::*;
#[cfg(verus_only)]
use crate::rel::*;
#[cfg(verus_only)]
use crate::script::*;
use crate::session::Sql;
#[cfg(verus_only)]
use crate::sqllives::*;
#[cfg(verus_only)]
use crate::text::*;
#[cfg(verus_only)]
use db_query::sem::SDb;
use db_query::val::Value;
#[cfg(verus_only)]
use db_query::val::vals;
#[allow(unused_imports)]
use db_disk::disk::*;
#[cfg(verus_only)]
use db_txn::batch::val_view;
#[cfg(verus_only)]
use db_txn::db::born;
#[allow(unused_imports)]
use db_txn::history::*;
#[allow(unused_imports)]
use dbpager::kv::*;
#[allow(unused_imports)]
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::seams::*;
#[allow(unused_imports)]
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

/// The power fails and comes back.
pub trait Power<D: Disk> {
    fn fail(&mut self, m: Ghost<Media>) -> (r: D)
        ensures
            r@.ready(),
            m@.crashes_to(r@.media),
    ;
}

/// One transaction that stores `v` under `k`; whether it was acknowledged.
fn store<D: Disk>(d: &mut Db<D>, k: Vec<u8>, v: Vec<u8>) -> (r: bool)
    requires
        old(d).inv(),
        !old(d).dead(),
        old(d).lent() is None,
    ensures
        final(d).inv(),
        r ==> !final(d).dead() && final(d).waiting() == 0 && final(d).state().contains_pair(k@, v@),
{
    let t = match d.begin() {
        Ok(t) => t,
        Err(_) => return false,
    };
    let ghost (m, w) = (d.state(), (k@, Some(v@)));
    let ghost a = *d;
    d.write(t, k, Some(v));
    let ghost b = *d;
    proof {
        assert(born(a.history(), t as nat));
        assert(b.snapshot(t as nat) == a.snapshot(t as nat));
        assert(b.seen(t as nat) == apply1(m, w));
    }
    d.commit(t).is_ok()
}

/// What the next `open` finds under `k`, if it can read it.
fn find<D: Disk>(d: &mut Db<D>, k: &[u8]) -> (r: Option<Option<Vec<u8>>>)
    requires
        old(d).inv(),
        !old(d).dead(),
        old(d).lent() is None,
    ensures
        r matches Some(o) ==> val_view(o) == lookup(old(d).state(), k@),
{
    match d.begin() {
        Ok(t) => match d.get(t, k) {
            Ok(o) => Some(o),
            Err(_) => None,
        },
        Err(_) => None,
    }
}

/// A life that ends while it opens, or right after: what was there is there still. Returns the device's last state.
fn short_life<D: Disk>(dev: D, Ghost(s): Ghost<KvMap>) -> (end: Ghost<Media>)
    requires
        dev@.ready(),
        reopens(dev@.media, |x: KvMap| x == s),
    ensures
        forall|n: Media| #[trigger] end@.crashes_to(n) ==> reopens(n, |x: KvMap| x == s),
{
    let ghost d0 = dev@;
    let ghost end;
    match open(dev) {
        Ok(d) => {
            proof {
                lemma_past(&d);
                end = device(&d).media;
                lemma_rest(d0, device(&d));
            }
        },
        Err(e) => {
            proof {
                end = e.dev@.media;
                lemma_rest(d0, e.dev@);
            }
        },
    }
    proof {
        assert forall|n: Media| #[trigger] end.crashes_to(n) implies reopens(n, |x: KvMap| x == s) by {
            lemma_restart(end, n);
        }
    }
    Ghost(end)
}

/// The run of the review (S1): `r` is what is found under `k` at last, `None` if some step before that failed.
pub fn three_lives<D: Disk, W: Power<D>>(w: &mut W, dev: D, log: u64, k: Vec<u8>, v: Vec<u8>) -> (r: Option<Option<Vec<u8>>>)
    requires
        dev@.ready(),
    ensures
        r matches Some(o) ==> val_view(o) == Some(v@),
{
    let key = db_query::val::copy_bytes(k.as_slice());
    let mut d = match create(dev, log) {
        Ok(d) => d,
        Err(_) => return None,
    };
    if !store(&mut d, k, v) {
        return None;
    }
    proof {
        theorem(&d);
    }
    let ghost s = d.state();
    let ghost end = past(&d).last();
    let dev = w.fail(Ghost(end));
    let end = short_life(dev, Ghost(s));
    let dev = w.fail(end);
    match open(dev) {
        Ok(mut d) => find(&mut d, key.as_slice()),
        Err(_) => None,
    }
}

/// The device at the end of a life in which `Sql::open` was all that ran.
fn sql_short_life<D: Disk>(dev: D) -> (end: Ghost<Media>)
    requires
        dev@.ready(),
        reopens(dev@.media, |s: KvMap| is_rel(s)),
    ensures
        no_worse(dev@.media, end@),
{
    hide(recovers_to);
    hide(harmless);
    hide(no_worse);
    hide(steps);
    hide(reopens);
    let ghost d0 = dev@;
    match Sql::open(dev) {
        Ok(d) => {
            proof {
                lemma_rest(d0, device(&d.db()));
            }
            Ghost(device(&d.db()).media)
        },
        Err(e) => {
            proof {
                lemma_rest(d0, e.dev@);
            }
            Ghost(e.dev@.media)
        },
    }
}

/// `d` was made by `Sql::create` and has not failed; the power fails, and the device is `m`.
proof fn lemma_first_life<D: Disk>(d: &Sql<D>, m: Media) -> (l: SqlLife)
    requires
        d.inv(),
        !d.dead(),
        d.late() == 0,
        d.log().first == SDb::empty(),
        past(&d.db()).last().crashes_to(m),
        m.may.len() <= u64::MAX,
    ensures
        sql_lived(l),
        l.start is None,
        l.end.crashes_to(m),
        l.used is Some,
        forall|k: Seq<Script>| #[trigger] sql_kept(l, k) ==> run_all(SDb::empty(), k) == Some(d.tables()),
        reopens(m, |s: KvMap| is_rel(s)),
{
    hide(recovers_to);
    hide(past);
    hide(reopens);
    d.theorem();
    let l = lemma_sql_at_rest(d, None);
    assert forall|k: Seq<Script>| #[trigger] sql_kept(l, k) implies run_all(SDb::empty(), k) == Some(d.tables()) by {
        assert(may_keep(d, k));
        assert(k =~= d.log().done);
    }
    assert(sql_chain(seq![l]));
    theorem_sql_opens(seq![l], m);
    l
}

/// After that an `open` ended with the device at `end`, and the power failed again: whatever is found at `n` are the tables `now` of the first life.
proof fn lemma_second_life(l: SqlLife, now: SDb, m: Media, end: Media, n: Media)
    requires
        sql_lived(l),
        l.start is None,
        l.used is Some,
        l.end.crashes_to(m),
        forall|k: Seq<Script>| #[trigger] sql_kept(l, k) ==> run_all(SDb::empty(), k) == Some(now),
        no_worse(m, end),
        end.crashes_to(n),
        m.may.len() <= u64::MAX,
        n.may.len() <= u64::MAX,
    ensures
        reopens(n, |s: KvMap| is_rel(s)),
        forall|s: KvMap| #[trigger] recovers_to(n).contains(Some(s)) ==> rel(s) == now,
{
    hide(recovers_to);
    hide(reopens);
    hide(sql_lived);
    let ls = seq![l, SqlLife { start: Some(m), used: None, end }];
    lemma_sql_in_open(m, end);
    assert(sql_follows(ls, 1));
    assert(sql_chain(ls));
    theorem_sql_opens(ls, n);
    assert forall|s: KvMap| #[trigger] recovers_to(n).contains(Some(s)) implies rel(s) == now by {
        theorem_sql_lives(ls, n, Some(s));
        let ks = choose|ks: Seq<Seq<Script>>| #[trigger] sql_leads(ls, ks, rel(s));
        assert(sql_kept(ls[0], ks[0]) && sql_kept(ls[1], ks[1]));
        let one = seq![ks[0]];
        assert(ks =~= one.push(ks[1]));
        one.lemma_flatten_push(ks[1]);
        one.lemma_flatten_one_element();
        assert(ks.flatten() =~= ks[0]);
    }
}

/// The same in SQL, by `theorem_sql_lives`: a new database, one statement answered `Ok`, a power cut, an `open` that fails or is cut off, and one that does not:
/// the tables are those that the statement made. `None` if some step before that failed.
pub fn sql_three_lives<D: Disk, W: Power<D>>(w: &mut W, dev: D, log: u64, sql: &[u8], params: &Vec<Value>) -> (r: Option<Sql<D>>)
    requires
        dev@.ready(),
        word(sql@) is Other,
    ensures
        r matches Some(d) ==> d.inv() && !d.dead() && (means(sql@, vals(params@), SDb::empty()) matches Ok(x) && d.tables() == x.0),
{
    hide(recovers_to);
    hide(past);
    hide(reopens);
    hide(sql_lived);
    hide(sql_kept);
    hide(no_worse);
    hide(harmless);
    hide(steps);
    hide(Sql::crash_safe);
    hide(Sql::priced);
    hide(Sql::because);
    let mut d = match Sql::create(dev, log) {
        Ok(d) => d,
        Err(_) => return None,
    };
    let c = d.connect();
    if d.run(c, sql, params).is_err() {
        return None;
    }
    let ghost now = d.tables();
    let dev = w.fail(Ghost(past(&d.db()).last()));
    // which says that the blocks fit a u64
    let _ = dev.blocks();
    let ghost m = dev@.media;
    let ghost l = lemma_first_life(&d, m);
    let end = sql_short_life(dev);
    let dev = w.fail(end);
    let _ = dev.blocks();
    proof {
        lemma_second_life(l, now, m, end@, dev@.media);
    }
    match Sql::open(dev) {
        Ok(d) => Some(d),
        Err(_) => None,
    }
}

} // verus!
