//! Transactions of the embedded database: strictly serializable, multi-version, optimistic, over an abstract versioned
//! store. Read `history` first (what is claimed), then `store` (what is needed), then `db` (the API). `docs/db/txn/`.
// most imports are of specifications, which a plain build erases
#![allow(unused_imports)]
pub mod batch;
pub mod db;
pub mod handle;
pub mod heard;
pub mod history;
pub mod key;
pub mod mem;
pub mod merge;
pub mod model;
pub mod mvcc;
pub mod range;
pub mod runs;
pub mod seek;
pub mod serial;
pub mod store;
pub mod why;
