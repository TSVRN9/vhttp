//! quic's component contracts (scaffold SC-1a, design §7.1, §9.1, §9.4): the traits `ConnApi` (a connection),
//! `RouteApi` (the CID and reset-token table) and `RecoveryApi` (RFC 9002 loss recovery and congestion control), each
//! with its view, its `wf` (the implementation's), its `mem_len`, and exec methods whose ensures name the step
//! relations of `api_spec` (Task 19) or of the trait's own module, their RFC acceptance clauses, and their cost through
//! `Tracked<&mut Budget>` (§9.1). Each trait has a satisfiability witness `sat_*` (§7.3): one view meeting the
//! invariants `wf` implies and, per method, one input and result meeting its ensures under its requires. No exec body
//! of a trait method lives here: the fills implement the traits (QC-*, QR-*, QREC-*).
pub mod conn;
pub mod cost;
pub mod ld_timer;
/// CONN-IF-2 (Phase 4d, 10a contracts).
pub mod p10a;
pub mod p4d;
pub mod recovery;
pub mod recovery_inv;
pub mod route;
