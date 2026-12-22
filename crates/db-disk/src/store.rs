//! The storage base as the layer above opens it: checksummed pages, updated atomically, on a disk.
use crate::journal::*;
use crate::sums::*;
#[allow(unused_imports)]
use dbspec::disk::*;
#[allow(unused_imports)]
use dbspec::lift::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

pub type Pages<D> = Sums<Journal<D>>;

/// The recovery function: the pages a disk with these contents holds.
pub open spec fn recover_pages(img: Seq<Seq<u8>>) -> Option<Seq<Page>> {
    then(recover(img), body_fn())
}

/// Opens the disk a crash left: `pages()` is what `recover_pages` says of it, now durable. A crash on the way recovers the
/// same.
pub fn open<D: Disk>(dev: D) -> (r: Result<Pages<D>, DbError>)
    requires
        !dev.failed(),
    ensures
        r matches Ok(s) ==> {
            &&& s.wf()
            &&& !s.dead()
            &&& recover_pages(dev.trace().last().blocks) == Some(s.pages())
            &&& atomic(
                history(dev.trace(), |img: Seq<Seq<u8>>| recover_pages(img)),
                s.hist(),
                s.pages(),
                s.pages(),
            )
        },
        r matches Err(DbError::Corrupt) ==> recover_pages(dev.trace().last().blocks) is None,
{
    let ghost t0 = dev.trace();
    let j = Journal::open(dev)?;
    proof {
        let q = j.pages();
        lemma_lift_atomic(history(t0, recover_fn()), j.hist(), body_fn(), q, q, body_of(q), body_of(q));
        lemma_lift_history(t0, recover_fn(), body_fn(), |img: Seq<Seq<u8>>| recover_pages(img));
    }
    open_sums(j)
}

/// `Sums::open`, whose errors are never `Corrupt`.
fn open_sums<D: Disk>(j: Journal<D>) -> (r: Result<Pages<D>, DbError>)
    requires
        j.wf(),
        !j.dead(),
    ensures
        r matches Ok(s) ==> s.wf() && !s.dead() && s.below() == j.pages() && s.hist() == lift(j.hist(), body_fn())
            && s.batch_max() == j.batch_max() / 2,
        r matches Err(e) ==> e is Io,
{
    match Sums::open(j) {
        Ok(s) => Ok(s),
        Err(_) => Err(DbError::Io),
    }
}

/// Lays out a new disk with a log up to block `log_end`. On one that is all zeros every page then has its checksum. Until it
/// returns, nothing is claimed about a crash: do it under a name nothing looks for yet.
pub fn format<D: Disk>(dev: D, log_end: u32) -> (r: Result<Pages<D>, DbError>)
    requires
        !dev.failed(),
    ensures
        r matches Ok(s) ==> {
            &&& s.wf()
            &&& !s.dead()
            &&& s.pages() == body_of(home(dev.trace().last().blocks, log_end as int))
            &&& s.batch_max() == max_batch(log_end as int) / 2
            &&& (forall|i: int| log_end <= i < dev.trace().last().blocks.len() ==> #[trigger] dev.trace().last().blocks[i]
                == zeros()) ==> s.sound()
        },
        r matches Err(e) ==> e is Io || e is TooBig,
{
    let ghost img = dev.trace().last().blocks;
    let j = Journal::format(dev, log_end)?;
    proof {
        let q = j.pages();
        if forall|i: int| log_end <= i < img.len() ==> #[trigger] img[i] == zeros() {
            assert forall|i: int| 0 <= i < q.len() implies #[trigger] q[i] == zeros() by {
                assert(q[i] == img[log_end + i]);
            }
            lemma_zeros_sound(q);
        }
    }
    open_sums(j)
}

} // verus!
