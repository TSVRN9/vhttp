//! `UnitsG`'s state, its invariant (`wf`, over a hole: one slot taken out for a call), and the slot moves every unit
//! makes: take a slot out, put it back with its new view.
use vstd::prelude::*;

use super::needs::QsNeeds;
#[cfg(verus_keep_ghost)]
use quic::rfc_resets::tokens_held;
#[cfg(verus_keep_ghost)]
use super::routes::{routes_ok, slots_inv_held};
use crate::backlog::IdRing;
use crate::handler::StaticHandler;
#[allow(unused_imports)]
use crate::theorem::*;
use crate::timers::TimerIndex;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::{cids_drawn, timer_left, units_inv, UnitOut};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wake::{armed, timers_armed};
use quic::admission::RetryKey;
use quic::stateless::ResetKey;
#[allow(unused_imports)]
use quic::api::p10a::AdmissionApi;
use loader::load::names::Names;
#[cfg(verus_keep_ghost)]  // the bound of T7's sum
use loader::load::names::NAMES_MEM;
#[cfg(verus_keep_ghost)]
use tls::config::CFG_MEM;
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

/// T7: a slot of the table, its connection's inline fields included (rustc checks it at the shipped types,
/// qsg_needs.rs): the table is made whole at boot, so an empty slot takes as much.
pub const SLOT_BYTES: usize = 16384;

pub struct UnitsG<'a, S, R> {
    pub cfg: &'a ServerConfig,
    pub tp: TransportParams,
    pub slots: Vec<Option<SlotG<S>>>,
    pub free: IdRing,
    pub route: R,
    pub timers: TimerIndex,
    pub backlog: IdRing,
    /// The keys (address, reset token, slot) of the slots' connections (`units_g::owners`).
    pub owners: Option<quic::route::owners::Trie>,
    pub hs: usize,
    pub handler: StaticHandler,
    /// The Retry token key and the admission decision (`AdmissionApi`).
    pub adm: RetryKey,
    /// The static key of the stateless reset tokens: each connection is given it at `accept`, and the resets for the
    /// datagrams no connection owns are made with it (`unmatched_ok`).
    pub rst: ResetKey,
    /// The certificate's names (RFC 9110 §7.4): what a request's authority must be one of.
    pub names: Names,
    /// The server is stopping: no connection is accepted (`Ev::Stop`).
    pub stop: bool,
    pub v: Ghost<SpecServer>,
}

/// The paths' addresses, as the view's map.
pub open spec fn addrs_ok(a: [Option<Addr>; MAX_PATHS], m: Map<PathId, Addr>) -> bool {
    &&& forall|p: PathId| #[trigger] m.contains_key(p) <==> (p < MAX_PATHS && a@[p as int] is Some)
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> a@[p as int] == Some(m[p])
}

/// A slot and its view: the connection well formed with that view and memory, the paths' addresses, held for
/// the connection's own paths and no other (N7), and the client's reset tokens that the route table holds for it, ones it takes (`tokens_held`).
pub open spec fn slot_base<'a, S: QsNeeds<'a>>(g: SlotG<S>, s: SpecSlot) -> bool {
    &&& g.q.wf()
    &&& g.q.view() == s.q
    &&& g.q.mem_len() == s.mem
    &&& addrs_ok(g.addrs, s.addrs)
    &&& crate::slot_paths::slot_on_paths(s)
    &&& tokens_held(s.q.v_conn_spec())
}

/// `slot_base` and the handshake flag.
pub open spec fn slot_ok<'a, S: QsNeeds<'a>>(g: SlotG<S>, s: SpecSlot) -> bool {
    &&& slot_base(g, s)
    &&& g.hshake == !s.q.v_conn_spec().v_live(PacketKind::OneRtt)
}

/// The timer index and the view's timers: the same deadlines, by slot.
pub open spec fn timers_match(idx: Map<u32, u64>, m: Map<ConnId, u64>) -> bool {
    &&& forall|c: ConnId| #[trigger] m.contains_key(c) ==> c < MAX_CONNS && idx.contains_key(c as u32) && idx[c as u32]
        == m[c]
    &&& forall|s: u32| #[trigger] idx.contains_key(s) ==> m.contains_key(s as u64)
}

/// Slot `s`'s deadline in the index.
pub open spec fn idx_of(idx: Map<u32, u64>, s: u32) -> Option<u64> {
    if idx.contains_key(s) {
        Some(idx[s])
    } else {
        None
    }
}

/// The view's timers after the index moved at slot `c` alone.
pub open spec fn timers_at(m: Map<ConnId, u64>, idx: Map<u32, u64>, c: ConnId) -> Map<ConnId, u64> {
    if idx.contains_key(c as u32) {
        m.insert(c, idx[c as u32])
    } else {
        m.remove(c)
    }
}

/// The backlog ring as the view's sequence.
pub open spec fn ring_view(r: Seq<u32>) -> Seq<ConnId> {
    r.map_values(|s: u32| s as u64)
}

pub proof fn lemma_timers_at(i0: Map<u32, u64>, m0: Map<ConnId, u64>, i1: Map<u32, u64>, c: ConnId)
    requires
        timers_match(i0, m0),
        c < MAX_CONNS,
        forall|s: u32| s != c as u32 ==> (#[trigger] i1.contains_key(s) <==> i0.contains_key(s)),
        forall|s: u32| s != c as u32 && #[trigger] i0.contains_key(s) ==> i1[s] == i0[s],
    ensures
        timers_match(i1, timers_at(m0, i1, c)),
        forall|d: ConnId| d != c ==> (#[trigger] timers_at(m0, i1, c).contains_key(d) <==> m0.contains_key(d)),
        forall|d: ConnId| d != c && #[trigger] m0.contains_key(d) ==> timers_at(m0, i1, c)[d] == m0[d],
{
    let m1 = timers_at(m0, i1, c);
    assert forall|d: ConnId| #[trigger] m1.contains_key(d) implies d < MAX_CONNS && i1.contains_key(d as u32)
        && i1[d as u32] == m1[d] by {
        if d != c {
            assert(m0.contains_key(d));
            assert(d as u32 != c as u32);
        }
    }
    assert forall|s: u32| #[trigger] i1.contains_key(s) implies m1.contains_key(s as u64) by {
        if s != c as u32 {
            assert(i0.contains_key(s));
            assert(s as u64 != c);
        }
    }
}

/// The ring after a unit on slot `c`: popped at its head (the backlog unit) or not, then `c` queued or not. Every
/// entry names a slot of `base`; the entries of `v0` stay but for a popped `c`; a popped `c` is gone unless queued

/// A pushed ring holds what it held and the new slot.
pub proof fn lemma_push_contains(s: Seq<u32>, x: u32)
    ensures
        forall|y: u32| #[trigger] s.push(x).contains(y) == (s.contains(y) || y == x),
{
    assert forall|y: u32| #[trigger] s.push(x).contains(y) == (s.contains(y) || y == x) by {
        if s.contains(y) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
            assert(s.push(x)[i] == y);
        }
        if y == x {
            assert(s.push(x)[s.len() as int] == y);
        }
        if s.push(x).contains(y) {
            let i = choose|i: int| 0 <= i < s.len() + 1 && s.push(x)[i] == y;
            if i < s.len() {
                assert(s[i] == y);
            }
        }
    }
}

/// A ring rotated by one (its head popped and pushed back) holds the same slots.
pub proof fn lemma_rotate_contains(s: Seq<u32>)
    requires
        s.len() > 0,
    ensures
        forall|y: u32| #[trigger] s.drop_first().push(s[0]).contains(y) == s.contains(y),
{
    let r = s.drop_first().push(s[0]);
    assert forall|y: u32| #[trigger] r.contains(y) == s.contains(y) by {
        if s.contains(y) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
            if i == 0 {
                assert(r[s.len() - 1] == y);
            } else {
                assert(r[i - 1] == y);
            }
        }
        if r.contains(y) {
            let i = choose|i: int| 0 <= i < r.len() && r[i] == y;
            if i == s.len() - 1 {
                assert(s[0] == y);
            } else {
                assert(s[i + 1] == y);
            }
        }
    }
}

/// again.
pub proof fn lemma_ring(v0: Seq<ConnId>, i0: Seq<u32>, i1: Seq<u32>, c: u32, popped: bool, base: Map<ConnId, SpecSlot>)
    requires
        v0 == ring_view(i0),
        forall|i: int, j: int| 0 <= i < j < i0.len() ==> i0[i] != i0[j],
        forall|i: int| 0 <= i < v0.len() ==> base.contains_key(#[trigger] v0[i]),
        base.contains_key(c as u64),
        popped ==> i0.len() > 0 && i0[0] == c,
        i1 == (if popped { i0.drop_first() } else { i0 }) || i1 == (if popped { i0.drop_first() } else { i0 }).push(c),
    ensures
        forall|i: int| 0 <= i < ring_view(i1).len() ==> base.contains_key(#[trigger] ring_view(i1)[i]),
        forall|d: ConnId| d != c as u64 && #[trigger] v0.contains(d) ==> ring_view(i1).contains(d),
        backlog_kept(v0, ring_view(i1), Some(c as u64)),
        i1.contains(c) ==> ring_view(i1).contains(c as u64),
        popped && i1 == i0.drop_first() ==> !ring_view(i1).contains(c as u64),
{
    let mid = if popped { i0.drop_first() } else { i0 };
    assert forall|i: int| 0 <= i < ring_view(i1).len() implies base.contains_key(#[trigger] ring_view(i1)[i]) by {
        if i < mid.len() {
            let k = if popped { i + 1 } else { i };
            assert(i1[i] == i0[k]);
            assert(v0[k] == i0[k] as u64);
        } else {
            assert(i1[i] == c);
        }
    }
    assert forall|d: ConnId| d != c as u64 && #[trigger] v0.contains(d) implies ring_view(i1).contains(d) by {
        let k = choose|k: int| 0 <= k < v0.len() && v0[k] == d;
        if popped {
            assert(k > 0);
            assert(ring_view(i1)[k - 1] == d);
        } else {
            assert(ring_view(i1)[k] == d);
        }
    }
    assert(backlog_kept(v0, ring_view(i1), Some(c as u64))) by {
        reveal(backlog_kept);
        assert forall|d: ConnId| d != c as u64 implies (#[trigger] ring_view(i1).contains(d) <==> v0.contains(d)) by {
            if ring_view(i1).contains(d) {
                let k = choose|k: int| 0 <= k < ring_view(i1).len() && ring_view(i1)[k] == d;
                assert(k < mid.len());
                assert(v0[if popped { k + 1 } else { k }] == d);
            }
        }
    }
    if i1.contains(c) {
        let k = choose|k: int| 0 <= k < i1.len() && i1[k] == c;
        assert(ring_view(i1)[k] == c as u64);
    }
    if popped && i1 == i0.drop_first() && ring_view(i1).contains(c as u64) {
        let k = choose|k: int| 0 <= k < ring_view(i1).len() && ring_view(i1)[k] == c as u64;
        assert(i0[k + 1] == c);
        assert(i0[0] == c);
    }
}

/// `lemma_ring`'s ring, as the schedule reads it (`fair`).
pub proof fn lemma_ring_popped(i0: Seq<u32>, i1: Seq<u32>, c: u32, popped: bool)
    requires
        popped ==> i0.len() > 0 && i0[0] == c,
        i1 == (if popped { i0.drop_first() } else { i0 }) || i1 == (if popped { i0.drop_first() } else { i0 }).push(c),
    ensures
        popped ==> crate::fair::ring_popped(ring_view(i0), ring_view(i1), c as u64),
        !popped ==> crate::fair::ring_grew(ring_view(i0), ring_view(i1)),
{
    let m = if popped { i0.drop_first() } else { i0 };
    if popped {
        assert(ring_view(m) =~= ring_view(i0).drop_first());
    }
    assert(ring_view(m.push(c)) =~= ring_view(m).push(c as u64));
    reveal(crate::fair::ring_grew);
}

/// What a datagram unit on pool `p` leaves of its slot's timer and of the route table.
pub open spec fn dgram_end(old: SpecServer, now: u64, r: UnitOut, new: SpecServer, p: Seq<u8>) -> bool {
    &&& timer_left(old, now, r, new)
    &&& old.slots.contains_key(r.1@) ==> cids_drawn(old.route, new.route, p, N_RANGES as int)
}

/// The server's own transport parameters are ones a connection can run with: none is refused for them. They give each of the
/// client's one-way streams the bytes HTTP/3 needs, let it send requests (`crate::master::params_ok`), and name no connection.
#[verifier::opaque]
pub open spec fn own_tp_ok(tp: TransportParams) -> bool {
    &&& quic::handshake::local_tp_ok(tp@) && tp@.initial_max_stream_data_uni >= 1024 && tp@.original_destination_connection_id is None
    &&& tp@.initial_max_streams_bidi >= 100 && tp@.initial_max_stream_data_bidi_remote > 0 && tp@.initial_max_data == quic::ring::LOCAL_MAX_DATA
    &&& 0 < tp@.max_idle_timeout <= crate::master::idle_most()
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

    /// The free ring holds exactly the slots the view has not (so it is empty exactly when every slot is taken).
    pub open spec fn free_ok(&self) -> bool {
        &&& self.free.wf()
        &&& self.free.cap() == MAX_CONNS
        &&& self.free.items().len() + self.v@.slots.dom().len() == MAX_CONNS
        &&& forall|c: ConnId|
            c < MAX_CONNS ==> (#[trigger] self.free.items().contains(c as u32) <==> !self.v@.slots.contains_key(c))
    }

    /// The route table, the timer index and the backlog ring are the view's.
    pub open spec fn tables_ok(&self) -> bool {
        &&& self.route.wf()
        &&& self.route.view() == self.v@.route
        &&& self.timers.wf()
        &&& self.timers.cap() == MAX_CONNS
        &&& timers_match(self.timers.view(), self.v@.timers)
        &&& self.backlog.wf()
        &&& self.backlog.cap() == MAX_CONNS
        &&& self.v@.backlog == ring_view(self.backlog.items())
    }

    /// The configuration, the parameters, the handshake count and the size are the view's; the view meets
    /// `units_inv`.
    pub open spec fn view_ok(&self) -> bool {
        &&& self.cfg.wf()
        &&& self.cfg@ == self.v@.cfg.chains
        &&& self.names_ok()
        &&& self.cfg.mem_len() <= CFG_MEM
        &&& self.tp == self.v@.cfg.params
        &&& quic::tp::tp_cids_ok(self.tp@)
        &&& own_tp_ok(self.tp)
        &&& self.adm.key() == self.v@.cfg.retry_key
        &&& self.rst.key() == self.v@.cfg.reset_key
        &&& self.v@.slots.dom().finite()
        &&& self.hs == handshakes(self.v@).len()
        &&& self.v@.size == self.v@.slots.dom().len()
        &&& units_inv(self.v@)
    }

    /// The names are the certificate's.
    pub open spec fn names_ok(&self) -> bool {
        &&& self.names.wf()
        &&& self.names@ == cert_names(self.v@.cfg)
        &&& self.stop == self.v@.stop
        &&& self.names.mem() <= NAMES_MEM
    }

    pub open spec fn inv(&self) -> bool {
        &&& self.slots_ok(None)
        &&& self.free_ok()
        &&& self.tables_ok()
        &&& super::owners::held_ok(self.owners, self.slots@)
        &&& self.view_ok()
        &&& routes_ok::<S>(self.v@.slots, self.v@.route)
        &&& timers_armed(self.v@)
    }

    /// Every slot's connection keeps its own invariant.
    pub proof fn lemma_slots_inv(&self)
        requires
            self.inv(),
        ensures
            slots_inv_held(self.v@),
    {
        assert forall|c: ConnId| #[trigger] self.v@.slots.contains_key(c) implies quictls::api::qs_inv(self.v@.slots[c].q) by {
            assert(slot_ok(self.slots@[c as int]->Some_0, self.v@.slots[c]));
            self.slots@[c as int]->Some_0.q.lemma_wf();
        }
    }

    /// T7: the slot table, the route table, the timer index and the two rings (their `mem_len`, by capacity), our transport
    /// parameters' buffers, `recv`'s buffer (held by `Server`), and the certificate's names and the loaded
    /// configuration (the operator's chains and keys, `cfg`).
    pub open spec fn tables_mem_spec(&self) -> nat {
        self.slots@.len() * (SLOT_BYTES as nat) + self.route.mem_len() + self.timers.cap() * 16 + self.backlog.cap() * 5 + self.free.cap() * 5
            + self.owners->0.mem_len() + self.tp.mem_len() + MAX_RECV as nat + self.names.mem() + self.cfg.mem_len()
    }

    /// The state after a unit on slot `c` (`z`, from `a`): the slot table changed at `c` alone (`x` there), every
    /// other slot framed, and the rest of the invariant established at the call site.
    pub proof fn lemma_inv_after(a: Self, z: Self, c: ConnId, x: Option<SlotG<S>>)
        requires
            a.inv(),
            c < MAX_CONNS,
            z.slots@ == a.slots@.update(c as int, x),
            x is Some <==> z.v@.slots.contains_key(c),
            x matches Some(g) ==> slot_ok(g, z.v@.slots[c]),
            units_frame(a.v@, z.v@, Some(c)),
            z.cfg == a.cfg,
            z.names == a.names,
            z.stop == a.stop && z.rst == a.rst,
            z.tp == a.tp && z.adm == a.adm,
            z.v@.cfg == a.v@.cfg,
            z.v@.stop == a.v@.stop,
            z.v@.slots.dom().finite(),
            z.v@.size == z.v@.slots.dom().len(),
            units_inv(z.v@),
            z.hs == handshakes(z.v@).len(),
            z.free_ok(),
            z.tables_ok(),
            super::owners::held_ok(z.owners, z.slots@),
            routes_ok::<S>(z.v@.slots, z.v@.route),
            z.v@.slots.contains_key(c) ==> armed(z.v@, c),
        ensures
            z.inv(),
    {
        assert forall|d: ConnId| #[trigger] z.v@.slots.contains_key(d) implies d < MAX_CONNS by {
            if d != c {
                assert(a.v@.slots.contains_key(d));
            }
        }
        assert forall|d: ConnId| d < MAX_CONNS implies (#[trigger] z.slots@[d as int] is Some
            <==> z.v@.slots.contains_key(d)) by {
            if d != c {
                assert(z.slots@[d as int] == a.slots@[d as int]);
            }
        }
        assert forall|d: ConnId| #[trigger] z.v@.slots.contains_key(d) implies slot_ok(
            z.slots@[d as int]->Some_0,
            z.v@.slots[d],
        ) by {
            if d != c {
                assert(a.v@.slots.contains_key(d));
                assert(z.slots@[d as int] == a.slots@[d as int]);
            }
        }
        assert(z.slots_ok(None));
        assert(z.view_ok());
        assert forall|d: ConnId| #[trigger] z.v@.slots.contains_key(d) implies armed(z.v@, d) by {
            if d != c {
                assert(a.v@.slots.contains_key(d));
                assert(armed(a.v@, d));
                assert(z.v@.timers.contains_key(d) <==> a.v@.timers.contains_key(d));
            }
        }
    }
}

} // verus!
