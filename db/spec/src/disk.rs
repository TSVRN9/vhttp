//! The premise about the hardware and the OS (docs/db/TRUSTED.md, P-DISK): what a block file does, and what is left of
//! it after a crash. Nothing else is assumed about storage.
//!
//! The crash rule is the weakest that is still usable: a block written since the last successful `sync` may hold
//! ANYTHING after a crash (old, new, torn, garbage), and every other block holds what was last written. So it asks for
//! no atomic sector, no write order, no checksum and no "power-safe overwrite" beyond one aligned `BLOCK`.
use vstd::prelude::*;

verus! {

/// One block, the unit of every transfer and of crash damage.
pub const BLOCK: usize = 4096;

/// What the file holds and which blocks a crash may damage.
pub ghost struct DiskState {
    pub blocks: Seq<Seq<u8>>,
    pub dirty: Set<int>,
}

/// `img` is a possible content of the file after a crash in state `s`.
pub open spec fn crash_image(s: DiskState, img: Seq<Seq<u8>>) -> bool {
    &&& img.len() == s.blocks.len()
    &&& forall|i: int| 0 <= i < img.len() ==> (#[trigger] img[i]).len() == BLOCK
    &&& forall|i: int| 0 <= i < img.len() && !s.dirty.contains(i) ==> #[trigger] img[i] == s.blocks[i]
}

pub open spec fn disk_wf(s: DiskState) -> bool {
    forall|i: int| 0 <= i < s.blocks.len() ==> (#[trigger] s.blocks[i]).len() == BLOCK
}

pub struct IoError;

/// A block file. `trace` is ghost: every state the file has been in, oldest first, the current one last. A crash at any
/// moment is a crash in one of these states, so "every state added by this call is safe" is crash safety, stated in an
/// `ensures`.
///
/// A database that is opened finds one state whose `dirty` it cannot know: empty after a power failure, but after the
/// death of the process alone the blocks it had not synced are still in flight. So `open` must `sync` before it relies on
/// anything it read, and must be safe for any `dirty` whose crash images all recover.
///
/// After any `Err` the file is `failed` and no method may be called again: what a failed fsync leaves behind is
/// unknown (a later fsync may report success for data it dropped), so nothing is claimed about it.
pub trait Disk: Sized {
    spec fn trace(&self) -> Seq<DiskState>;

    spec fn failed(&self) -> bool;

    /// The fixed length. It also vouches that the file is one of whole blocks and has a state, so `open` needs no
    /// premise about the disk it is handed.
    fn len(&self) -> (n: u64)
        ensures
            self.trace().len() > 0,
            disk_wf(self.trace().last()),
            n == self.trace().last().blocks.len(),
    ;

    fn read(&self, i: u64) -> (r: Result<Vec<u8>, IoError>)
        requires
            !self.failed(),
            self.trace().len() > 0,
            i < self.trace().last().blocks.len(),
        ensures
            r matches Ok(b) ==> b@ == self.trace().last().blocks[i as int] && b@.len() == BLOCK,
    ;

    /// The state after a write is in the trace whether or not it succeeded.
    fn write(&mut self, i: u64, b: &[u8]) -> (r: Result<(), IoError>)
        requires
            !old(self).failed(),
            old(self).trace().len() > 0,
            i < old(self).trace().last().blocks.len(),
            b@.len() == BLOCK,
        ensures
            final(self).trace() == old(self).trace().push(
                DiskState {
                    blocks: old(self).trace().last().blocks.update(i as int, b@),
                    dirty: old(self).trace().last().dirty.insert(i as int),
                },
            ),
            final(self).failed() == (r is Err),
    ;

    fn sync(&mut self) -> (r: Result<(), IoError>)
        requires
            !old(self).failed(),
            old(self).trace().len() > 0,
        ensures
            r is Ok ==> final(self).trace() == old(self).trace().push(
                DiskState { blocks: old(self).trace().last().blocks, dirty: Set::empty() },
            ),
            r is Err ==> final(self).trace() == old(self).trace(),
            final(self).failed() == (r is Err),
    ;
}

} // verus!
