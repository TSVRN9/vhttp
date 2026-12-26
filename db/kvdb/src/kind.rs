//! How often a commit flushes is settled when a database is made, for ever (`db::create_as`): `theorem_kind`. Block 0 of the file says it, and the
//! invariant is `says(m, k)`: whatever a crash at `m` leaves, block 0 says `k`. It holds from when the database is made (`lemma_in_use`), after a
//! crash and when the device was made longer (`lemma_grown_kind`), and through an opening, whether that works, fails or is cut off (`lemma_opened`,
//! `lemma_refused`); and an opening finds the kind that block 0 says.
#[allow(unused_imports)]
use crate::db::*;
#[allow(unused_imports)]
use crate::example::Power;
#[allow(unused_imports)]
use crate::lives::*;
#[allow(unused_imports)]
use db_disk::disk::*;
use db_disk::either::Flushes;
#[allow(unused_imports)]
use dbpager::duo::*;
#[allow(unused_imports)]
use dbpager::grow::*;
#[allow(unused_imports)]
use dbpager::kv::*;
#[allow(unused_imports)]
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

/// Between two calls and inside any, since the database was made or opened: block 0 says the kind. No call changes either (`TxnDb::made`).
pub proof fn lemma_in_use<D: Disk>(d: &Db<D>)
    requires
        d.inv(),
    ensures
        since(d) < past(d).len(),
        forall|i: int| since(d) <= i < past(d).len() ==> says(#[trigger] past(d)[i], flushes(d)),
        d.made() == (Made { flushes: flushes(d), since: since(d) }),
{
    d.lemma_store();
    d.store().lemma_kv();
    d.store().kv().lemma_kind();
    reveal(always);
}

/// The device after a crash, perhaps longer.
pub proof fn lemma_grown_kind(m: Media, n: Media, k: Flushes)
    requires
        grows_to(m, n),
        says(m, k),
    ensures
        says(n, k),
{
    let c = cut_to(n, m.may.len());
    lemma_cut_to(m, n);
    lemma_says_crash(m, c, k);
    assert(c.may[0] == n.may[0]);
}

/// Opened: the kind is the one block 0 said, if every crash there leaves a database (`theorem`), or the device does not fail; and in the first case it
/// said so in every state of the opening too, and `lemma_in_use` goes on from there. `kind_found` is what `open`, `open_known` and those above them say.
pub proof fn lemma_opened<D: Disk>(a: DiskState, d: &Db<D>, sure: bool, k: Flushes)
    requires
        a.media.wf(),
        says(a.media, k),
        d.inv(),
        kind_found(a, sure, flushes(d), since(d)),
    ensures
        sure || !a.faulty ==> flushes(d) == k,
        sure ==> since(d) <= a.trace.len() && forall|i: int| a.trace.len() <= i < past(d).len() ==> says(#[trigger] past(d)[i], k),
{
    lemma_said_now(a.media, k);
    lemma_in_use(d);
}

/// Not opened: what block 0 said, it says in every state that the attempt left the device in.
pub proof fn lemma_refused(a: DiskState, b: DiskState, k: Flushes)
    requires
        a.media.wf(),
        says(a.media, k),
        kind_kept(a, b),
    ensures
        forall|i: int| a.trace.len() <= i < b.trace.len() ==> says(#[trigger] b.trace[i], k),
{
    lemma_said_now(a.media, k);
    reveal(always);
}

proof fn lemma_said_now(m: Media, k: Flushes)
    requires
        m.wf(),
        says(m, k),
    ensures
        flushes_in(m.cur) == k,
{
    lemma_cur_image(m);
    assert(block_image(m.may[0], m.cur[0]));
}

/// This life of the database keeps the kind `k`: if it made the database, that was with `k`. `lemma_in_use`, `lemma_opened` and `lemma_refused` say it of
/// a real one, wherever the crash struck.
pub open spec fn keeps_kind(l: Life, k: Flushes) -> bool {
    (l.start matches Some(m) ==> says(m, k)) ==> says(l.end, k)
}

/// A database made to flush `k` a commit does so for ever: after any number of lives, whatever a crash at the end of the last leaves has a block 0 that
/// says `k`, and an opening that worked, of the device `a`, flushes as often. As everywhere, on a drive that keeps the premise (`db_disk::disk::Disk`).
pub proof fn theorem_kind<D: Disk>(ls: Seq<Life>, k: Flushes, a: DiskState, d: &Db<D>)
    requires
        ls.len() > 0,
        chain(ls),
        ls[0].start is None,
        forall|i: int| 0 <= i < ls.len() ==> keeps_kind(#[trigger] ls[i], k),
        ls.last().end.crashes_to(a.media),
        d.inv(),
        kind_found(a, !recovers_to(a.media).contains(None), flushes(d), since(d)),
    ensures
        says(a.media, k),
        flushes(d) == k,
{
    hide(recovers_to);
    lemma_ends(ls, k);
    lemma_says_crash(ls.last().end, a.media, k);
    if recovers_to(a.media).contains(None) {
        theorem_lives(ls, a.media, None);
    }
    lemma_opened(a, d, true, k);
}

proof fn lemma_ends(ls: Seq<Life>, k: Flushes)
    requires
        ls.len() > 0,
        ls[0].start is None,
        forall|i: int| 0 < i < ls.len() ==> #[trigger] follows(ls, i),
        forall|i: int| 0 <= i < ls.len() ==> keeps_kind(#[trigger] ls[i], k),
    ensures
        says(ls.last().end, k),
    decreases ls.len(),
{
    if ls.len() > 1 {
        let p = ls.drop_last();
        assert forall|i: int| 0 < i < p.len() implies #[trigger] follows(p, i) by {
            assert(follows(ls, i));
        }
        assert forall|i: int| 0 <= i < p.len() implies keeps_kind(#[trigger] p[i], k) by {
            assert(keeps_kind(ls[i], k));
        }
        lemma_ends(p, k);
        assert(follows(ls, ls.len() - 1));
        lemma_grown_kind(p.last().end, ls.last().start->0, k);
    }
    assert(keeps_kind(ls[ls.len() - 1], k));
}

/// So for a program: made with `k`, used, cut off, opened, and `flushes` says `k`. Nothing here is needed by the database.
pub fn made_and_opened<D: Disk, W: Power<D>>(w: &mut W, dev: D, log: u64, k: Flushes) -> (r: Option<Db<D>>)
    requires
        dev@.ready(),
    ensures
        r matches Some(d) ==> d.inv() && flushes(&d) == k,
{
    hide(steps);
    hide(harmless);
    hide(recovers_to);
    let mut d = match create_as(dev, log, Content::Tables, k) {
        Ok(d) => d,
        Err(_) => return None,
    };
    let ghost d0 = d;
    let t = match d.begin() {
        Ok(t) => t,
        Err(_) => return None,
    };
    d.write(t, Vec::new(), Some(Vec::new()));
    let _ = d.commit(t);
    let ghost end = past(&d).last();
    proof {
        lemma_in_use(&d0);
        lemma_in_use(&d);
        assert(d.made() == d0.made());
        theorem(&d);
    }
    let dev = w.fail(Ghost(end));
    let ghost a = dev@;
    proof {
        lemma_says_crash(end, a.media, k);
    }
    match open(dev) {
        Ok(e) => {
            proof {
                lemma_opened(a, &e, true, k);
            }
            Some(e)
        },
        Err(_) => None,
    }
}

} // verus!
