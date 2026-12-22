//! The database's storage base: `disk`, the block device and what a crash may do to it; `mem`, a verified in-memory device
//! (the witness that the contract can be met); `crc`, CRC-32C with its burst-detection theorem; `page`, checksummed pages;
//! `mark`, blocks that show which of
//! their bytes are new; `log`, an append-only log of blocks that grows and empties atomically; `wal`, records on top of it;
//! `journal`, two such logs in turn, so that one can be replaced atomically; `ring`, a log with the same calls that needs one flush a commit, of blocks of `mark`, and
//! `lane`, its format; `either`, one of these two, as a file says; `history`, the
//! crash-safety theorem over a whole run. The interface is in docs/db/disk/interface.md, the assumptions in docs/db/TRUSTED.md.
pub mod crc;
pub mod disk;
pub mod either;
pub mod history;
pub mod journal;
pub mod lane;
pub mod log;
pub mod mark;
pub mod mem;
pub mod page;
pub mod part;
pub mod ring;
pub mod wal;
