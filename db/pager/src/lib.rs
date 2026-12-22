//! Atomic page transactions on a log file and a page file: `duo`, the pair of files and the moments it passes through;
//! `redo`, what a log record does to the pages; `vol`, atomic batches of page writes with recovery.
pub mod duo;
pub mod redo;
pub mod vol;
