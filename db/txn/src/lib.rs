//! Transactions of the embedded database: strictly serializable, multi-version, optimistic, over an abstract versioned
//! store. Read `history` first (what is claimed), then `store` (what is needed), then `db` (the API). `docs/db/txn/`.
pub mod batch;
pub mod db;
pub mod history;
pub mod key;
pub mod merge;
pub mod model;
pub mod serial;
pub mod range;
pub mod store;
pub mod mem;
pub mod mvcc;
