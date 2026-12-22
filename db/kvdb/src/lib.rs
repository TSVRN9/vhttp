//! The database: serializable transactions on two files, whatever moment it crashes at. `db` puts the layers together and
//! states the theorem, `lives` that over any number of crashes; `api` is what a plain Rust program calls, `shared` what one with
//! threads calls (`past`: what its clients know); `sql` is a transaction as the map the query layer runs on.
pub mod api;
pub mod db;
pub mod example;
pub mod lives;
pub mod past;
pub mod shared;
pub mod sql;
