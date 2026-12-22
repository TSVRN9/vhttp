//! The database: serializable transactions on two files, whatever moment it crashes at. `db` puts the layers together and
//! states the theorem; `api` is what a plain Rust program calls; `sql` is a transaction as the map the query layer runs on.
pub mod api;
pub mod db;
pub mod sql;
