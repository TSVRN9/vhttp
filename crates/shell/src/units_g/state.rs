//! `UnitsG`'s state, its invariant (`wf`, over a hole: one slot taken out for a call), and the slot moves every unit
//! makes: take a slot out, put it back with its new view.
use vstd::prelude::*;

use super::needs::QsNeeds;
use crate::backlog::IdRing;
use crate::handler::StaticHandler;
#[allow(unused_imports)]
use crate::theorem::*;
use crate::timers::TimerIndex;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::units_inv;
use quic::api::route::RouteApi;
#[allow(unused_imports)]
use quic::datagram::PathId;
use quic::path::MAX_PATHS;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::{ConnId, MAX_CONNS};
use quic::tp::TransportParams;
#[allow(unused_imports)]
use quictls::api::QuicServerApi;
use tls::config::ServerConfig;

verus! {

/// One connection's slot: the connection, the peer address of each path (aud-s6), and whether its handshake is in
/// progress (T6's count, `handshakes`).
pub struct SlotG<S> {
    pub q: S,
    pub addrs: [Option<Addr>; MAX_PATHS],
    pub hshake: bool,
}

pub struct UnitsG<'a, S, R> {
    pub cfg: &'a ServerConfig,
    pub tp: TransportParams,
    pub slots: Vec<Option<SlotG<S>>>,
    pub free: IdRing,
    pub route: R,
    pub timers: TimerIndex,
    pub backlog: IdRing,
    pub hs: usize,
    pub handler: StaticHandler,
    pub v: Ghost<SpecServer>,
}

/// The paths' addresses, as the view's map.
pub open spec fn addrs_ok(a: [Option<Addr>; MAX_PATHS], m: Map<PathId, Addr>) -> bool {
    &&& forall|p: PathId| #[trigger] m.contains_key(p) <==> (p < MAX_PATHS && a@[p as int] is Some)
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> a@[p as int] == Some(m[p])
}

/// A slot and its view: the connection well formed with that view and memory, the paths' addresses, every path the
/// connection has received on held (N7), and the handshake flag.
pub open spec fn slot_ok<'a, S: QsNeeds<'a>>(g: SlotG<S>, s: SpecSlot) -> bool {
    &&& g.q.wf()
    &&& g.q.view() == s.q
    &&& g.q.mem_len() == s.mem
    &&& addrs_ok(g.addrs, s.addrs)
    &&& S::qs_paths(s.q).subset_of(s.addrs.dom())
    &&& g.hshake == !s.q.v_conn_spec().v_live(PacketKind::OneRtt)
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// The slots and the view's: every slot but `hole` present exactly where the view has it, with its view; `hole`
    /// (a slot taken out for a call) in the view and empty in the table.
    pub open spec fn slots_ok(&self, hole: Option<ConnId>) -> bool {
        &&& self.slots@.len() == MAX_CONNS
        &&& forall|c: ConnId| #[trigger] self.v@.slots.contains_key(c) ==> c < MAX_CONNS
        &&& forall|c: ConnId|
            c < MAX_CONNS && hole != Some(c) ==> (#[trigger] self.slots@[c as int] is Some
                <==> self.v@.slots.contains_key(c))
        &&& forall|c: ConnId|
            #[trigger] self.v@.slots.contains_key(c) && hole != Some(c) ==> slot_ok(
                self.slots@[c as int]->Some_0,
                self.v@.slots[c],
            )
        &&& hole matches Some(h) ==> h < MAX_CONNS && self.slots@[h as int] is None && self.v@.slots.contains_key(h)
    }

    /// The free ring holds exactly the slots the view has not.
    pub open spec fn free_ok(&self) -> bool {
        &&& self.free.wf()
        &&& self.free.cap() == MAX_CONNS
        &&& forall|c: ConnId|
            c < MAX_CONNS ==> (#[trigger] self.free.items().contains(c as u32) <==> !self.v@.slots.contains_key(c))
    }

    /// The route table, the timer index and the backlog ring are the view's.
    pub open spec fn tables_ok(&self) -> bool {
        &&& self.route.wf()
        &&& self.route.view() == self.v@.route
        &&& self.timers.wf()
        &&& self.timers.cap() == MAX_CONNS
        &&& forall|c: ConnId| #[trigger]
            self.v@.timers.contains_key(c) ==> c < MAX_CONNS && self.timers.view().contains_key(c as u32)
                && self.timers.view()[c as u32] == self.v@.timers[c]
        &&& forall|s: u32| #[trigger] self.timers.view().contains_key(s) ==> self.v@.timers.contains_key(s as u64)
        &&& self.backlog.wf()
        &&& self.backlog.cap() == MAX_CONNS
        &&& self.v@.backlog == self.backlog.items().map_values(|s: u32| s as u64)
    }

    /// The configuration, the parameters, the handshake count and the size are the view's; the view meets
    /// `units_inv`.
    pub open spec fn view_ok(&self) -> bool {
        &&& self.cfg.wf()
        &&& self.cfg@ == self.v@.cfg.chains
        &&& self.tp == self.v@.cfg.params
        &&& self.v@.slots.dom().finite()
        &&& self.hs == handshakes(self.v@).len()
        &&& self.v@.size == self.v@.slots.dom().len()
        &&& units_inv(self.v@)
    }

    pub open spec fn inv(&self) -> bool {
        &&& self.slots_ok(None)
        &&& self.free_ok()
        &&& self.tables_ok()
        &&& self.view_ok()
    }

    /// T7: the route table, the timer index and the two rings (their `mem_len`, by capacity), and `recv`'s buffer
    /// (held by `Server`).
    pub open spec fn tables_mem_spec(&self) -> nat {
        self.route.mem_len() + self.timers.cap() * 16 + self.backlog.cap() * 5 + self.free.cap() * 5 + MAX_RECV as nat
    }
}

} // verus!
