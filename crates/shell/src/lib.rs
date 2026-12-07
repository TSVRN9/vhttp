//! The verified shell (design §5.2, §9.2): `theorem` holds the history, the server's view and `server_ok` (SC-3,
//! Task 19); `io` the `Io` boundary the adapter implements, `handler` the request handler, `units` the units `turn`
//! dispatches, `server` the requires-free `Server` the adapter holds with its `turn` and `run` (Tasks 22, 23), and
//! `compose` the composition lemmas `turn`'s proof rests on, with `cost` T7's and T8's sums (SC-4, Task 23).
pub mod backlog;
pub mod compose;
pub mod cost;
pub mod handler;
pub mod io;
pub mod load;
pub mod server;
pub mod timers;
pub mod theorem;
pub mod units;
