//! The generic `Units` consumer (UNITS-C; RCA C32, docs/rca/2026-12-09-interface-gaps-at-fill.md): `UnitsG<'a, S, R>`
//! implements `Units` over any connection `S: QsNeeds` (`QuicServerApi` and the batch it still lacks, `needs`) and any
//! route table `R: RouteApi`, every provider reached only through its trait. Its proof is the consumer side of the
//! shell's freeze: the provider bodies do not matter.
//!
//! State: the slots by connection id (`ConnId` is the slot's index, ruling UNITS-R1), a ring of free slots, the route
//! table, the timer index and the backlog ring (each slot at most once), the handshake count (T6), the shipped
//! handler, and the view as ghost state, which `wf` ties to every exec part.
pub mod needs;
pub mod costs;
pub mod pump_view;
pub mod state;
