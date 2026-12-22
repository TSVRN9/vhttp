//! The verified shell (design §5.2, §9.2): `theorem` holds the history, the server's view and `server_ok` (SC-3,
//! Task 19); `io` the `Io` boundary the adapter implements, `handler` the request handler, `units` the units `turn`
//! dispatches, `server` the requires-free `Server` the adapter holds with its `turn` (Tasks 22, 23), `run` its endless loop, and
//! `closes` T4's clause on what is sent after a close,
//! `compose` the composition lemmas `turn`'s proof rests on, with `cost` T7's and T8's sums (SC-4, Task 23).
// The `ct::` tool attributes (labels read by ctmir; the RSA key checks of `load`) are in every build. Verus and the
// shipped config (.cargo/shipped.toml) enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build
// enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod backlog;
pub mod closes;
pub mod compose;
pub mod cost;
pub mod handler;
pub mod io;
mod rfc9110;
pub mod server;
pub mod timers;
pub mod theorem;
pub mod units;
pub mod units_g;
pub mod wake;

use vstd::prelude::*;

verus! {

/// The server's endless loop, verified (§5.2): `loop { s = turn(s, io) }`. A crate-root fn: E9 allows
/// `exec_allows_no_decreases_clause` on `shell::run` alone (ctmir::e9::attrs_ok).
#[verifier::exec_allows_no_decreases_clause]
pub fn run<'a, U: units::Units<'a>, I: io::Io>(s: server::Server<'a, U>, io: &mut I) {
    let mut s = s;
    loop {
        s = server::Server::turn(s, io);
    }
}

} // verus!
