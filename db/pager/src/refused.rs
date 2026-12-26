//! Why a device is not opened, as exactly as it can be told, and what each reason vouches for (`fair`).
#[cfg(verus_only)]
use crate::duo::magic;
use db_disk::disk::*;
use db_disk::page::*;
use db_disk::part::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    /// The device failed.
    Io,
    /// Block 0 does not begin as that of a database of ours, or there is no block.
    NotOurs,
    /// Block 0 says so, but in another format: this is the last byte of its name, for us that of `duo::magic`. A letter or digit, as a rule.
    Format(u8),
    /// Block 0 is ours, in this format, but its log is of a kind this program does not know: this is the byte that says which (`db_disk::either::Flushes`).
    Flushes(u8),
    /// The device had at least `was` blocks when the database was last open, and has `is` now.
    Shorter { was: u64, is: u64 },
    /// Block 0 begins as ours, and is damaged.
    Header(Harm),
    /// The log cannot be read as one. What it held is not known, so nothing is.
    Log,
    /// This page or table is damaged. Only the first that was met: the open ends there.
    Damaged(Damage),
    /// No checksum is wrong, but the free list or the tree does not go on as it must; this is the page the check had come to. This program does not leave such a file.
    Broken(u64),
    /// More blocks than this machine counts.
    TooBig,
}

/// The last byte of the name of the format this program reads and writes.
pub const FORMAT: u8 = 0x35;

/// The first bytes of block 0 in every format.
pub open spec fn named(b: Seq<u8>) -> bool {
    b.take(7) == magic().take(7)
}

/// Block 0, if it holds `b`, gives this reason to refuse.
pub open spec fn head_says(b: Seq<u8>, e: Refused) -> bool {
    match e {
        Refused::NotOurs => !named(b),
        Refused::Format(v) => named(b) && b[7] == v && v != magic()[7],
        Refused::Flushes(v) => named(b) && b[7] == magic()[7] && b[17] == v && v > 1,
        _ => true,
    }
}

/// What a reason vouches for, `d` being the device as it was given: `Shorter`, that it is; `NotOurs`, `Format` and `Flushes`, that block 0 can be read so,
/// if the device does not fail.
pub open spec fn fair(e: Refused, d: DiskState) -> bool {
    &&& e is TooBig ==> d.blocks() > usize::MAX
    &&& e matches Refused::Shorter { was, is } ==> is == d.blocks() && is < was
    &&& e is NotOurs || e is Format || e is Flushes ==> {
        ||| d.faulty
        ||| d.blocks() == 0
        ||| exists|b: Seq<u8>| #[trigger] block_image(d.media.may[0], b) && head_says(b, e)
    }
}

/// What the first bytes of block 0 say before anything else is asked. `None`: they are ours, in this format.
pub fn glance(b: &[u8]) -> (r: Option<Refused>)
    requires
        b@.len() >= 8,
    ensures
        r matches Some(e) ==> (e is NotOurs || e is Format) && head_says(b@, e),
        r is None ==> b@.take(8) == magic(),
{
    let ours = [0x76u8, 0x64, 0x62, 0x66, 0x69, 0x6c, 0x65];
    let mut i: usize = 0;
    while i < 7
        invariant
            i <= 7,
            b@.len() >= 8,
            ours@ == magic().take(7),
            forall|j: int| 0 <= j < i ==> b@[j] == ours@[j],
        decreases 7 - i,
    {
        if b[i] != ours[i] {
            assert(b@.take(7)[i as int] != magic().take(7)[i as int]);
            return Some(Refused::NotOurs);
        }
        i += 1;
    }
    assert(b@.take(7) =~= magic().take(7));
    if b[7] != FORMAT {
        return Some(Refused::Format(b[7]));
    }
    assert(b@.take(8) =~= magic()) by {
        assert forall|j: int| 0 <= j < 7 implies b@[j] == magic()[j] by {
            assert(b@.take(7)[j] == magic().take(7)[j]);
        }
    }
    None
}

/// Why block 0 did not do, from another look at it. `k`: the log's kind, if the first look found a right checksum; else 0.
pub fn judge<D: Disk>(dev: &D, k: u8) -> (r: Refused)
    requires
        dev@.ready(),
        dev@.blocks() > 0,
    ensures
        fair(r, dev@),
        r is Header || r is NotOurs || r is Format || r is Flushes,
{
    let part = Part { lo: 0, n: 1 };
    proof {
        part.lemma_wf(dev@);
    }
    let d = match part.read(dev, 0) {
        Ok(d) => d,
        Err(_) => return Refused::Header(Harm::Unreadable),
    };
    let ghost x = lemma_read(part.on(dev@), 0, dev@.faulty, d@);
    assert(block_image(dev@.media.may[0], x));
    match glance(d.as_slice()) {
        Some(e) => e,
        None => {
            if k > 1 && d[17] == k {
                proof {
                    assert(dev@.faulty || d@ == x);
                    if !dev@.faulty {
                        assert(d@.take(8)[7] == magic()[7]);
                        assert(d@.take(7) =~= d@.take(8).take(7));
                        assert(magic().take(8) =~= magic());
                    }
                }
                Refused::Flushes(k)
            } else {
                Refused::Header(Harm::Wrong)
            }
        },
    }
}

/// The reason that a failed read is.
pub fn unread(e: DbError) -> (r: Refused)
    ensures
        forall|d: DiskState| #[trigger] fair(r, d),
{
    match e {
        DbError::Read(place) => Refused::Damaged(Damage { place, kind: Harm::Unreadable }),
        DbError::Corrupt(place) => Refused::Damaged(Damage { place, kind: Harm::Wrong }),
        _ => Refused::Io,
    }
}

/// The root names a size that this device of `blocks` blocks does not have, or none that can be.
pub fn wrong_size(size: u64, blocks: u64) -> (r: Refused)
    ensures
        forall|d: DiskState| d.blocks() == blocks ==> #[trigger] fair(r, d),
{
    if size > blocks {
        Refused::Shorter { was: size, is: blocks }
    } else {
        Refused::Log
    }
}

/// The table of the tables could not be read.
pub fn untold(e: PageError) -> (r: Refused)
    ensures
        forall|d: DiskState| #[trigger] fair(r, d),
{
    match e {
        PageError::Io => Refused::Damaged(Damage { place: Place::Index, kind: Harm::Unreadable }),
        PageError::Corrupt => Refused::Damaged(Damage { place: Place::Index, kind: Harm::Wrong }),
    }
}

} // verus!
