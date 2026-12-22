//! An ordered map with atomic batches (`kv`, `dbspec`'s `Kv`) in one file. Below it: `duo`, the file: header, log, pages, and
//! what a crash in each call leaves; `pager`, one page transaction at a time with allocation; `redo`, what a log record does to
//! the pages; `vol`, atomic batches of page writes with recovery; `fmt`, numbers in pages; `check`,
//! what `open` looks at when it may assume nothing of the file; `place`, why a block in the wrong place is refused; `table` and `cache`, pages in memory; `grow`, why a file may be
//! made longer.
pub mod cache;
pub mod check;
pub mod duo;
pub mod fmt;
pub mod grow;
pub mod kv;
pub mod pager;
pub mod place;
pub mod patch;
pub mod redo;
pub mod refused;
pub mod reopen;
pub mod store;
pub mod table;
pub mod tree;
pub mod update;
pub mod vol;
