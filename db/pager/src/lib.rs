//! An ordered map with atomic batches (`kv`, `dbspec`'s `Kv`) on a log file and a page file. Below it: `duo`, the pair of files and the moments it passes through;
//! `pager`, one page transaction at a time with allocation; `redo`, what a log record does to the pages; `vol`, atomic batches of page writes with recovery.
pub mod duo;
pub mod kv;
pub mod pager;
pub mod redo;
pub mod vol;
