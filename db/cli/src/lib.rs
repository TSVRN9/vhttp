//! The outside of the database: a shell for SQL on files, and what the benchmark and the stress run need. Plain Rust; nothing
//! proved rests on it. docs/db/cli.md says how to use it, docs/db/bench.md what it measured.
#![deny(unsafe_code)]
pub mod adopt;
pub mod backup;
pub mod count;
pub mod files;
pub mod random;
pub mod shell;
pub mod sim;
#[cfg(feature = "sqlite")]
pub mod sqlite;
