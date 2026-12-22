//! An ordered map with atomic batches (`kv`, `dbspec`'s `Kv`) on a log file and a page file. Below it: `duo`, the pair of files and the moments it passes through;
//! `check`, what `open` looks at when it may assume nothing of the files; `pager`, one page transaction at a time with allocation; `redo`, what a log record does to the pages; `vol`, atomic batches of page writes with recovery.
pub mod check;
pub mod duo;
pub mod kv;
pub mod pager;
pub mod redo;
pub mod vol;
