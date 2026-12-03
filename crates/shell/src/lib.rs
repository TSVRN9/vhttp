//! The verified shell (design §5.2, §9.2): `theorem` holds the history, the server's view and `server_ok` (SC-3,
//! Task 19); `io` the `Io` boundary the adapter implements, `handler` the request handler, `units` the units `turn`
//! dispatches, and `server` the requires-free `Server` the adapter holds (Task 22; `turn` and `run` are Task 23's).
pub mod handler;
pub mod io;
pub mod server;
pub mod theorem;
pub mod units;
