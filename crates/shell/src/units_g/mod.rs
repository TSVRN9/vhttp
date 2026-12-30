//! The generic `Units` consumer (UNITS-C; RCA C32, docs/rca/2026-12-09-interface-gaps-at-fill.md): `UnitsG<'a, S, R>`
//! implements `Units` over any connection `S: QsNeeds` (`QuicServerApi` and the batch it still lacks, `needs`) and any
//! route table `R: RouteApi`, every provider reached only through its trait. Its proof is the consumer side of the
//! shell's freeze: the provider bodies do not matter.
//!
//! State: the slots by connection id (`ConnId` is the slot's index, ruling UNITS-R1), a ring of free slots, the route
//! table, the timer index and the backlog ring (each slot at most once), the handshake count (T6), the shipped
//! handler, and the view as ghost state, which `wf` ties to every exec part.
pub mod needs;
pub mod owners;
pub mod qsg_needs;
pub mod costs;
pub mod draw;
pub mod events;
pub mod routes;
pub mod tail_view;
pub mod tail;
pub mod impl_units;
pub mod dgram;
pub mod transmit;
pub mod slot_poll;
pub mod state;

/// The shipped server's units: the generic consumer over the route table (`quic::route::table::RouteTable`, fill QR-*)
/// and the connection `S` (`quictls::qsg::QuicServerG`, once `QuicServerApi` carries the `needs` batch, task NEEDS).
/// `Server<'a, ShellUnits<'a, S>>`'s `boot`, `turn` and `run` are the end-to-end statement (`theorem::server_ok`,
/// T1-T8), proved generic over `Units` and here instantiated by `UnitsG`.
pub type ShellUnits<'a, S> = state::UnitsG<'a, S, quic::route::table::RouteTable>;
