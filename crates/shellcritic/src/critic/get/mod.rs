//! The good run (docs/areas, mastercheck): the client Initial of RFC 9001 Appendix A.2 with a ClientHello, the server's flight, the
//! client's Finished, HANDSHAKE_DONE and the SETTINGS, one GET, its response, a sleep, and the client's close. The master statement accepts
//! the history, or one whose client falls silent instead and whose state goes by the idle timeout (`idle`), or updates its keys before the
//! GET (`Run::upd`), or had to prove its address first (`asked`), or
//! lost the response and is sent it again (`lost`), whatever the keys, the certificate and the answer are.
//!
//! `run` writes the history and the connection's account out, `folds` is what the statement's folds make of it, `sends` and
//! `opens` are the acts, `settles` what the ACKs decide, `asleep` the sleep, `token` the client's
//! Initial after a Retry, `whole` the account, and `built` makes every datagram the protection of its packets.
pub mod asked;
pub mod asleep;
pub mod built;
pub mod bytes;
pub mod calm;
pub mod folds;
pub mod http;
pub mod idle;
pub mod lost;
pub mod token;
pub mod opens;
pub mod probe;
pub mod run;
pub mod sends;
pub mod settles;
pub mod state;
pub mod whole;
