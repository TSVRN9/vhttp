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

} // verus!
