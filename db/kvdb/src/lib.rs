//! The database: serializable transactions on two files, whatever moment it crashes at. `db` puts the layers together and
//! states the theorem; `session` is the SQL database on it, and `sql` a transaction as the map the
//! query layer runs on.
pub mod db;
pub mod example;
pub mod lives;
#[cfg(verus_only)]
pub mod rel;
pub mod script;
pub mod session;
pub mod sql;
pub mod stmt;
pub mod text;
