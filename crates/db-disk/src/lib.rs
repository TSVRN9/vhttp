//! The database's storage base, on the disk premise of `dbspec::disk` and nothing else. `crc`: CRC-32C and what it is
//! proved to notice; `log`: bytes that grow and empty atomically although a crash may leave anything in a block being
//! written; `wal`: a write-ahead log of records on it, and `history`, its crash-safety theorem over a whole run;
//! `journal`: pages updated many at a time, atomically (`dbspec::seams::PageStore`); `sums`: the same with a checksum per
//! page; `store`: the two composed; `mem`: a verified disk in memory. Interface: docs/db/disk/interface.md.
pub mod crc;
pub mod history;
pub mod journal;
pub mod log;
pub mod mem;
pub mod store;
pub mod sums;
pub mod wal;
