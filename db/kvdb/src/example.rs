//! A program over three lives, to see that the theorem speaks of real runs: a commit returns `Ok`, the power fails, the next
//! `open` fails or is cut off, and the one after that finds the commit. Nothing here is needed by the database.
use crate::db::*;
#[allow(unused_imports)]
use db_disk::disk::*;
#[cfg(verus_only)]
use db_txn::batch::val_view;
#[cfg(verus_only)]
use db_txn::db::born;
#[allow(unused_imports)]
use db_txn::history::*;
#[allow(unused_imports)]
use dbpager::duo::Moment;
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
pub trait Power<L: Disk, P: Disk> {
    fn fail(&mut self, m: Ghost<Moment>) -> (r: (L, P))
        ensures
            r.0@.ready(),
            r.1@.ready(),
            crashes_to(m@, Moment { log: r.0@.media, file: r.1@.media }),
    ;
}

/// One transaction that stores `v` under `k`; whether it was acknowledged.
fn store<L: Disk, P: Disk>(d: &mut Db<L, P>, k: Vec<u8>, v: Vec<u8>) -> (r: bool)
    requires
        old(d).inv(),
        !old(d).dead(),
    ensures
        final(d).inv(),
        r ==> !final(d).dead() && final(d).state().contains_pair(k@, v@),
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
fn find<L: Disk, P: Disk>(d: &mut Db<L, P>, k: &[u8]) -> (r: Option<Option<Vec<u8>>>)
    requires
        old(d).inv(),
        !old(d).dead(),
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

/// The run of the review (S1): `r` is what is found under `k` at last, `None` if some step before that failed.
pub fn three_lives<L: Disk, P: Disk, W: Power<L, P>>(w: &mut W, log: L, file: P, k: Vec<u8>, v: Vec<u8>) -> (r: Option<Option<Vec<u8>>>)
    requires
        log@.ready(),
        file@.ready(),
    ensures
        r matches Some(o) ==> val_view(o) == Some(v@),
{
    let key = db_query::val::copy_bytes(k.as_slice());
    let mut d = match create(log, file) {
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
    let (log, file) = w.fail(Ghost(end));
    let ghost m = Moment { log: log@.media, file: file@.media };
    proof {
        assert(reopens(m, |x: KvMap| x == s));
    }
    // the second life ends while it opens, or right after
    let ghost end;
    match open(log, file) {
        Ok(d) => {
            proof {
                theorem(&d);
                end = past(&d).last();
                assert(end == past(&d)[past(&d).len() - 1]);
            }
        },
        Err(e) => {
            proof {
                end = e.past@.last();
                assert(end == e.past@[e.past@.len() - 1]);
            }
        },
    }
    let (log, file) = w.fail(Ghost(end));
    let ghost n = Moment { log: log@.media, file: file@.media };
    proof {
        assert(no_worse(m, end));
        lemma_restart(end, n);
    }
    match open(log, file) {
        Ok(mut d) => find(&mut d, key.as_slice()),
        Err(_) => None,
    }
}

} // verus!
