//! The database: serializable transactions in one file, whatever moment it crashes at. `db` puts the layers together and
//! states the theorem, `lives` that over any number of crashes, `sqllives` the same for SQL. `kind` says that how often a commit flushes is settled for ever. `session` is the SQL database on it, with what a SQL client may
//! rely on in `script`. `api` is what a plain Rust program calls for keys and values, `shared` what one with threads calls
//! (`past`: what its clients know). `sql` is a transaction as the map the query layer runs on, `stmt` one statement in it,
//! `again` a transaction run once more at its commit, `copy` a backup of a database in use, `weight` what it keeps in memory for that.
pub mod again;
pub mod api;
pub mod copy;
pub mod db;
pub mod example;
pub mod kind;
pub mod lives;
pub mod past;
#[cfg(verus_only)]
pub mod rel;
pub mod script;
pub mod session;
pub mod shared;
pub mod sql;
#[cfg(verus_only)]
pub mod sqllives;
pub mod stmt;
pub mod text;
pub mod weight;

/// The program in `docs/db/README.md`, compiled and run by `cargo test`.
#[cfg(doctest)]
#[doc = include_str!("../../../docs/db/README.md")]
pub struct Readme;
