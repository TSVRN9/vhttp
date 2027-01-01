//! `impl Units for UnitsG` (UNITS-2): the units' bodies, generic over the connection (`S: QsNeeds`) and the route
//! table (`R: RouteApi`), each provider reached only through its trait. A unit takes its slot out of the table (a
//! hole), makes its main call, then `finish`: the shell's own calls (`tail`), the slot's bookkeeping (`settle`) or,
//! for the backlog unit, its removal once droppable; the views are built from what the calls returned
//! (`tail_view`).
use byteq::wipe::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use quic::route::find_key;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::qs_told;

use super::costs::*;
use super::events::*;
use super::needs::*;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use super::qsg_needs::lemma_qsg_paths;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_view::qs_paths_same;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crate::slot_paths::*;
use super::state::*;
use super::draw::*;
use super::tail::*;
#[allow(unused_imports)]
use super::routes::*;
#[cfg(verus_keep_ghost)]
use super::tail_view::*;
use crate::backlog::IdRing;
#[cfg(verus_keep_ghost)]
use crate::fair::*;
use crate::handler::StaticHandler;
#[cfg(verus_keep_ghost)]
use crate::compose::slot_tail;
#[cfg(verus_keep_ghost)]
use crate::io::rand_of;
use crate::io::{Io, Pool, OPEN_LEN, RAND_POOL};
#[cfg(verus_keep_ghost)]
use loader::load::{args::files_of, config_of};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use loader::load::c_load;
use loader::load::load;
use loader::load::LoadErr;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crate::dropped::{lemma_chain_calm, lemma_pump_less, lemma_tail_left, pump_less, slot_fit, slot_sound, slots_sound, tail_left};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::conn_ended;
use crate::timers::TimerIndex;
#[cfg(verus_keep_ghost)]
use crate::timers::kle;
#[cfg(verus_keep_ghost)]
use crate::wake::{armed, lemma_not_due_ready, lemma_timeout_calm, lemma_timeout_woken, ready, redraw_calm, served_calm, timer_ran, woken};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::qs_next_timeout_kp;
#[allow(unused_imports)]
use quic::route::SpecTable;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{pump_step, qs_ev_cap, timeout_step};
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use crate::units::*;
use byteq::budget::{mint, tick, Budget};
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::{room, Live};
use byteq::capvec::CapVec;
use quic::admission::RetryKey;
use quic::stateless::ResetKey;
use quic::api::route::RouteApi;
#[cfg(verus_keep_ghost)]
use quic::api::route::route_size;
use quic::conn::RAND_LEN;
#[cfg(verus_keep_ghost)]
use quic::datagram::MAX_DATAGRAM;
#[allow(unused_imports)]
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::path::MAX_PATHS;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
use quic::route::{ConnId, MAX_CONNS};
use quic::tp::{default_transport_params, TransportParams};
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]
use quictls::api::{mem_qs, qs_rand, x_qs_bytes, x_qs_call};
use quictls::glue::Rand;
use tls::codes::TlsRand;
use tls::config::ServerConfig;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::*;

verus! {

impl<'a, S, R> crate::units::private::Sealed for UnitsG<'a, S, R> {

}

/// `RAND_LEN` bytes of the pool from `off`.
pub(crate) fn pool_part(p: &Pool, off: usize) -> (r: [u8; RAND_LEN])
    requires
        off + RAND_LEN <= OPEN_LEN,
    ensures
        r@ == p@.subrange(off as int, off + RAND_LEN),
{
    let mut r = [0u8; RAND_LEN];
    let mut i: usize = 0;
    while i < RAND_LEN
        invariant
            i <= RAND_LEN,
            off + RAND_LEN <= OPEN_LEN,
            forall|j: int| 0 <= j < i ==> r@[j] == p@[off + j],
        decreases RAND_LEN - i,
    {
        r[i] = p.open[off + i];
        i += 1;
    }
    assert(r@ =~= p@.subrange(off as int, off + RAND_LEN));
    r
}

/// The pool split the way `rand_of` reads it.
pub(crate) fn pool_rand(p: &Pool) -> (r: Rand)
    ensures
        qs_rand(r) == rand_of(p@),
{
    let mut tls = TlsRand { hello: [0; 32], scalar: [0; 32], salt: [0; 32] };
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> tls.hello@[j] == p.open@[3 * RAND_LEN + j],
            forall|j: int| 0 <= j < i ==> tls.scalar@[j] == p.sec@[j],
            forall|j: int| 0 <= j < i ==> tls.salt@[j] == p.sec@[32 + j],
        decreases 32 - i,
    {
        tls.hello[i] = p.open[3 * RAND_LEN + i];
        tls.scalar[i] = p.sec[i];
        tls.salt[i] = p.sec[32 + i];
        i += 1;
    }
    assert(tls@ =~= rand_of(p@).tls);
    Rand { conn: pool_part(p, 0), refeed: pool_part(p, RAND_LEN), complete: pool_part(p, 2 * RAND_LEN), tls }
}

/// `accept`'s random input: the pool, with the server's reset key where the connection takes its own from.
pub(crate) fn pool_rand_keyed(p: &Pool, key: &[u8; 16]) -> (r: Rand)
    ensures
        qs_rand(r) == rand_keyed(rand_of(p@), key@),
{
    let mut r = pool_rand(p);
    let ghost r0 = r;
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            r.conn@.len() == RAND_LEN,
            r.refeed == r0.refeed && r.complete == r0.complete && r.tls == r0.tls,
            forall|j: int| 0 <= j < i ==> r.conn@[8 + j] == key@[j],
            forall|j: int| 0 <= j < RAND_LEN && !(8 <= j < 8 + i) ==> r.conn@[j] == r0.conn@[j],
        decreases 16 - i,
    {
        r.conn[8 + i] = key[i];
        i += 1;
    }
    assert(r.conn@ =~= rand_keyed(rand_of(p@), key@).conn);
    r
}

/// Path 0 is at another address of the server's than `from` (`theorem::elsewhere`).
pub open spec fn path_astray(a: [Option<Addr>; MAX_PATHS], from: Addr) -> bool {
    a@[0] matches Some(x) && x.local != from.local
}

/// Path `p` holds `from`; or it is free, and no path holds `from`.
pub open spec fn path_free(a: [Option<Addr>; MAX_PATHS], from: Addr, p: int) -> bool {
    &&& !path_astray(a, from)
    &&& a@[p] == Some(from) || a@[p] is None && forall|q: int| 0 <= q < MAX_PATHS ==> #[trigger] a@[q] != Some(from)
}

/// The path a datagram from `from` takes: the one holding `from`, else the first free one; `None` when every path
/// holds another address (aud-s6), or the datagram came to another address of the server's than the connection's first did.
pub(crate) fn path_for(a: &[Option<Addr>; MAX_PATHS], from: &Addr, Tracked(b): Tracked<&mut Budget>) -> (r: Option<usize>)
    requires
        old(b).n() >= PATH_SCAN,
    ensures
        old(b).n() - final(b).n() <= PATH_SCAN,
        r matches Some(p) ==> p < MAX_PATHS && path_free(*a, *from, p as int),
        r is None ==> path_astray(*a, *from) || forall|p: int| 0 <= p < MAX_PATHS ==> #[trigger] a@[p] is Some && a@[p] != Some(*from),
        final(b).asked() <= old(b).asked(),
{
    tick(Tracked(b), ADDR_CMP);
    if let Some(x) = &a[0] {
        if !bytes_eq(&x.local, &from.local) {
            return None;
        }
    }
    let ghost b0 = b.n();
    let mut free: Option<usize> = None;
    let mut i: usize = 0;
    while i < MAX_PATHS
        invariant
            b.asked() <= old(b).asked(),
            i <= MAX_PATHS,
            b0 == old(b).n() - ADDR_CMP,
            b0 >= MAX_PATHS * ADDR_CMP,
            b0 - b.n() == i * ADDR_CMP,
            !path_astray(*a, *from),
            free matches Some(p) ==> p < i && a@[p as int] is None,
            free is None ==> forall|p: int| 0 <= p < i ==> #[trigger] a@[p] is Some,
            forall|p: int| 0 <= p < i ==> #[trigger] a@[p] != Some(*from),
        decreases MAX_PATHS - i,
    {
        tick(Tracked(b), ADDR_CMP);
        match &a[i] {
            Some(x) => {
                if addr_eq(x, from) {
                    return Some(i);
                }
            },
            None => {
                if free.is_none() {
                    free = Some(i);
                }
            },
        }
        i += 1;
    }
    free
}

pub(crate) fn addr_eq(x: &Addr, y: &Addr) -> (r: bool)
    ensures
        r == (*x == *y),
{
    bytes_eq(&x.b, &y.b) && bytes_eq(&x.local, &y.local) && bytes_eq(&x.link, &y.link)
}

fn bytes_eq<const N: usize>(x: &[u8; N], y: &[u8; N]) -> (r: bool)
    ensures
        r == (*x == *y),
{
    let mut i: usize = 0;
    while i < N
        invariant
            i <= N,
            forall|j: int| 0 <= j < i ==> x@[j] == y@[j],
        decreases N - i,
    {
        if x[i] != y[i] {
            return false;
        }
        i += 1;
    }
    assert(x@ =~= y@);
    assert(*x =~= *y);
    true
}

/// Our transport parameters (today's `crates/server` `local_params`): the receive windows `local_tp_ok` pins.
pub(crate) fn local_tp() -> (r: TransportParams)
    ensures
        quic::tp::tp_cids_ok(r@),
        own_tp_ok(r),
{
    proof {
        quic::ring::lemma_local_windows_ok(
            quic::ring::LOCAL_MAX_DATA,
            0,
            quic::ring::MAX_RECV_WINDOW,
            quic::ring::MAX_RECV_WINDOW,
        );
    }
    let mut t = default_transport_params();
    t.max_idle_timeout = 30000;
    t.initial_max_data = quic::ring::LOCAL_MAX_DATA;
    t.initial_max_stream_data_bidi_remote = quic::ring::MAX_RECV_WINDOW;
    t.initial_max_stream_data_uni = quic::ring::MAX_RECV_WINDOW;
    t.initial_max_streams_bidi = quic::streams::MAX_LOCAL_STREAMS;
    t.initial_max_streams_uni = quic::streams::MAX_LOCAL_UNI;
    t.active_connection_id_limit = 2;
    t.disable_active_migration = true;
    proof {
        reveal(own_tp_ok);
        assert(1u64 << 60 == 0x1000_0000_0000_0000 && 1u64 << 14 == 0x4000) by (bit_vector);
        assert(quic::tp::server_tp_wf(quic::handshake::local_fill(t@)));
    }
    t
}

/// The state a unit on slot `c` runs against: `a` with slot `c` taken out (or not yet there), the route table and
/// timer index unchanged, the ring as `a`'s (or popped at `c`, the backlog unit), the free ring and the handshake
/// count matching `base0`, the main step's view template (`finish`).
pub open spec fn holed<'a, S: QsNeeds<'a>, R: RouteApi>(
    a: UnitsG<'a, S, R>,
    z: UnitsG<'a, S, R>,
    c: ConnId,
    g: SlotG<S>,
    pumped: bool,
    base0: SpecServer,
) -> bool {
    &&& holed_tables(a, z, c, pumped, base0)
    &&& holed_view(a, c, base0)
    &&& z.route == a.route
    &&& g.hshake == handshakes(a.v@).contains(c)
    &&& g.q.wf()
    &&& addrs_ok(g.addrs, base0.slots[c].addrs)
    &&& slot_on_paths(base0.slots[c])
    &&& base0.slots[c].q == g.q.view() && slot_from(a.v@.cfg.reset_key, base0.slots[c])
}

/// `holed`'s part on the tables but the route table.
pub open spec fn holed_tables<'a, S: QsNeeds<'a>, R: RouteApi>(
    a: UnitsG<'a, S, R>,
    z: UnitsG<'a, S, R>,
    c: ConnId,
    pumped: bool,
    base0: SpecServer,
) -> bool {
    &&& a.inv()
    &&& c < MAX_CONNS
    &&& z.slots@ == a.slots@.update(c as int, None)
    &&& super::owners::held_ok(z.owners, z.slots@)
    &&& z.cfg == a.cfg && z.names == a.names && z.stop == a.stop && z.rst == a.rst && z.tp == a.tp && z.adm == a.adm
    &&& z.timers == a.timers
    &&& z.v == a.v
    &&& z.backlog.wf() && z.backlog.cap() == MAX_CONNS
    &&& if pumped {
        &&& a.backlog.items().len() > 0
        &&& a.backlog.items()[0] == c as u32
        &&& z.backlog.items() == a.backlog.items().drop_first()
    } else {
        z.backlog.items() == a.backlog.items()
    }
    &&& z.free.wf() && z.free.cap() == MAX_CONNS
    &&& z.free.items().len() + base0.slots.dom().len() == MAX_CONNS
    &&& forall|d: ConnId| d < MAX_CONNS ==> (#[trigger] z.free.items().contains(d as u32) <==> !base0.slots.contains_key(d))
    &&& z.hs == a.hs
}

/// `holed`'s part on the view template: `a`'s view but for slot `c` and a longer history.
pub open spec fn holed_view<'a, S: QsNeeds<'a>, R: RouteApi>(a: UnitsG<'a, S, R>, c: ConnId, base0: SpecServer) -> bool {
    &&& base0.cfg == a.v@.cfg && base0.stop == a.v@.stop && base0.last_now == a.v@.last_now
    &&& base0.slots.contains_key(c)
    &&& base0.slots.dom() == a.v@.slots.dom().insert(c)
    &&& forall|d: ConnId| d != c && #[trigger] a.v@.slots.contains_key(d) ==> base0.slots[d] == a.v@.slots[d]
    &&& base0.timers == a.v@.timers && base0.route == a.v@.route && base0.backlog == a.v@.backlog
    &&& base0.size == base0.slots.dom().len()
    &&& base0.slots.dom().len() <= MAX_CONNS
    &&& base0.hist.len() >= a.v@.hist.len()
    &&& base0.hist.take(a.v@.hist.len() as int) == a.v@.hist
}

/// The first view of a unit's tail against its template `base0`: slot `c` as the main call left it.
pub open spec fn first_view(old: SpecServer, base0: SpecServer, v0: SpecServer, c: ConnId) -> bool {
    &&& v0.slots.dom() == base0.slots.dom()
    &&& v0.slots[c].q == base0.slots[c].q
    &&& v0.slots[c].addrs == base0.slots[c].addrs
    &&& v0.slots[c].started == base0.slots[c].started
    &&& v0.route == base0.route
    &&& v0.hist == base0.hist
    &&& units_frame(old, v0, Some(c))
}

/// The template the tail's views are read from once slot `c` is settled (`put_back`): its slot, and the timers and
/// ring of `z`.
pub open spec fn back_base<'a, S: QsNeeds<'a>, R: RouteApi>(
    old: SpecServer,
    z: UnitsG<'a, S, R>,
    c: ConnId,
    base0: SpecServer,
    sl: SpecSlot,
) -> SpecServer {
    SpecServer {
        slots: base0.slots.insert(c, sl),
        timers: timers_at(old.timers, z.timers.view(), c),
        backlog: ring_view(z.backlog.items()),
        ..base0
    }
}

/// The handshake count is within the slots (`settle`'s bound).
pub proof fn lemma_hs_cap(v: SpecServer)
    requires
        v.slots.dom().finite(),
        v.slots.dom().len() <= MAX_CONNS,
    ensures
        handshakes(v).len() <= MAX_CONNS,
{
    vstd::set_lib::lemma_len_subset(handshakes(v), v.slots.dom());
}

/// T6's count: the handshake set moved by `c` alone.
proof fn lemma_count(v0: SpecServer, w: SpecServer, c: ConnId)
    requires
        v0.slots.dom().finite(),
        units_frame(v0, w, Some(c)),
    ensures
        handshakes(w).len() as int == handshakes(v0).len() as int - (if handshakes(v0).contains(c) {
            1int
        } else {
            0int
        }) + (if w.slots.contains_key(c) && in_handshake(w.slots[c].q) {
            1int
        } else {
            0int
        }),
{
    let h0 = handshakes(v0);
    let h1 = handshakes(w);
    assert(h0.subset_of(v0.slots.dom()));
    vstd::set_lib::lemma_len_subset(h0, v0.slots.dom());
    assert(h1.remove(c) =~= h0.remove(c)) by {
        assert forall|d: ConnId| d != c implies h1.contains(d) == h0.contains(d) by {
            if v0.slots.contains_key(d) {
                assert(w.slots[d] == v0.slots[d]);
            }
            if w.slots.contains_key(d) {
                assert(v0.slots.contains_key(d));
            }
        }
    }
    if h1.contains(c) {
        assert(h1 =~= h0.remove(c).insert(c));
    } else {
        assert(h1 =~= h0.remove(c));
    }
}

/// The timer's step leaves its slot ready for the unit's tail: its CIDs are the pool's, or none were drawn (not `ids`); its
/// paths and deadline kept.
proof fn lemma_timer_pre<'a, S: QsNeeds<'a>>(v0: SpecServer, c: ConnId, q: SpecQuicServer, now: u64, rnd: Seq<u8>, ids: bool, ev: Seq<AppEvent>)
    requires
        units_inv(v0),
        routes_ok::<S>(v0.slots, v0.route),
        v0.slots.contains_key(c),
        rnd.len() == RAND_POOL,
        ids ==> part_fresh(rnd, v0.route),
        !ids ==> quictls::drawn::draws_of(q) == quictls::drawn::draws_of(v0.slots[c].q),
        timeout_step(v0.slots[c].q, now, rand_of(rnd).conn, q, ev),
    ensures
        slot_from(v0.cfg.reset_key, SpecSlot { q, ..v0.slots[c] }),
        qs_paths_same(v0.slots[c].q, q),
        tail_pre::<S>(v0.route, c, q, timer_ks(rnd, ids)),
{
    let q0 = v0.slots[c].q;
    let ks = timer_ks(rnd, ids);
    quictls::api::lemma_accept_kept(q0, q);
    lemma_slot_at(v0, c, q);
    lemma_qsg_paths(q0, q, 0);
    S::lemma_routed(q0, q, arbitrary(), arbitrary(), arbitrary(), now, arbitrary(), rand_of(rnd).conn, ev, arbitrary(),
        arbitrary(), arbitrary(), arbitrary());
    S::lemma_issues(q0, q, arbitrary(), arbitrary(), now, arbitrary(), rand_of(rnd).conn, ev, arbitrary(), arbitrary(),
        arbitrary(), arbitrary());
    if ids {
        lemma_ks_part(rnd, v0.route);
    } else {
        assert(ks_fresh(v0.route, ks));
    }
    lemma_pre_slot::<S>(v0, c, q, ks);
}

/// The ranges a timer unit may issue: its part's, or none.
spec fn timer_ks(rnd: Seq<u8>, ids: bool) -> Seq<Seq<u8>> {
    if ids {
        part_ranges(rand_of(rnd).conn)
    } else {
        Seq::empty()
    }
}

/// `lemma_timer_pre` for the backlog's step.
proof fn lemma_pump_pre<'a, S: QsNeeds<'a>>(v0: SpecServer, c: ConnId, q: SpecQuicServer, mem: nat, now: u64, rnd: Seq<u8>, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        units_inv(v0),
        routes_ok::<S>(v0.slots, v0.route),
        v0.slots.contains_key(c),
        rnd.len() == RAND_POOL,
        fresh_pool(rnd, v0.route, None),
        pump_step(v0.slots[c].q, now, rand_of(rnd), q, ev, prog),
        slot_on_paths(v0.slots[c]),
    ensures
        slot_from(v0.cfg.reset_key, SpecSlot { q, ..v0.slots[c] }),
        slot_on_paths(SpecSlot { q, mem, ..v0.slots[c] }),
        tail_pre::<S>(v0.route, c, q, rand_ranges(rand_of(rnd))),
{
    let q0 = v0.slots[c].q;
    let ks = rand_ranges(rand_of(rnd));
    quictls::api::lemma_accept_kept(q0, q);
    lemma_slot_at(v0, c, q);
    lemma_qsg_paths(q0, q, 0);
    S::lemma_routed(q0, q, arbitrary(), arbitrary(), arbitrary(), now, rand_of(rnd), arbitrary(), ev, prog, arbitrary(),
        arbitrary(), arbitrary());
    S::lemma_issues(q0, q, arbitrary(), arbitrary(), now, rand_of(rnd), arbitrary(), ev, prog, arbitrary(), arbitrary(),
        arbitrary());
    lemma_ks_pool(rnd, v0.route, None, ks);
    lemma_pre_slot::<S>(v0, c, q, ks);
}

/// `lemma_timer_pre` for a stopping server's step, which issues no CID.
proof fn lemma_part_pre<'a, S: QsNeeds<'a>>(v0: SpecServer, c: ConnId, q: SpecQuicServer, end: bool, now: u64)
    requires
        units_inv(v0),
        routes_ok::<S>(v0.slots, v0.route),
        v0.slots.contains_key(c),
        part_step(v0.slots[c].q, end, now, q),
    ensures
        slot_from(v0.cfg.reset_key, SpecSlot { q, ..v0.slots[c] }),
        qs_paths_same(v0.slots[c].q, q),
        tail_pre::<S>(v0.route, c, q, Seq::empty()),
{
    let q0 = v0.slots[c].q;
    quictls::api::lemma_accept_kept(q0, q);
    lemma_slot_at(v0, c, q);
    S::lemma_part(q0, q, end, now);
    lemma_pre_slot::<S>(v0, c, q, Seq::empty());
}

/// A part fresh as it stands (`part_fresh`) is a fresh `conn` of the unit's randomness, and no other is.
proof fn lemma_conn_fresh(p: Seq<u8>, t: SpecTable)
    requires
        p.len() == RAND_POOL,
    ensures
        conn_fresh(t, rand_of(p).conn) == part_fresh(p, t),
{
    let c = rand_of(p).conn;
    assert forall|j: int| 0 <= j < 4 implies #[trigger] c.subrange(24 * j, 24 * j + 8) == cand(p, j) by {
        assert(c.subrange(24 * j, 24 * j + 8) =~= cand(p, j));
    }
    assert forall|j: int| 0 <= j < 4 implies #[trigger] cand(p, j) == c.subrange(24 * j, 24 * j + 8) by {}
}

/// The timer unit's step (`unit_step`'s `Timer` arm) from its main step's view `s1`.
proof fn lemma_timer_end(v0: SpecServer, s1: SpecServer, cc: ConnId, now: u64, rs: SpecRand, ev: Seq<AppEvent>)
    requires
        v0.slots.dom().finite(),
        v0.slots.dom().len() <= MAX_CONNS,
        v0.timers.contains_key(cc) && v0.timers[cc] <= now,
        v0.slots.contains_key(cc),
        s1.slots.dom() == v0.slots.dom().insert(cc),
        timeout_step(v0.slots[cc].q, now, rs.conn, s1.slots[cc].q, ev),
        units_frame(v0, s1, Some(cc)),
        s1.slots[cc].started == v0.slots[cc].started,
        s1.slots[cc].addrs == v0.slots[cc].addrs,
        s1.hist == v0.hist,
        s1.route == v0.route,
        conn_fresh(v0.route, rs.conn) && s1.slots[cc].q.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::conn_paths::v_short_refused(
            v0.slots[cc].q.h3s.conn, s1.slots[cc].q.h3s.conn, rs.conn),
        !conn_fresh(v0.route, rs.conn) ==> s1.slots[cc].q.h3s.conn.cids.issued_g == v0.slots[cc].q.h3s.conn.cids.issued_g,
    ensures
        unit_step(v0, Unit::Timer { now, rnd: rs }, s1),
        admitted_ok(v0, s1),
{
    assert(s1.slots.dom() =~= v0.slots.dom());
    assert(s1.slots.contains_key(cc));
    let u = Unit::Timer { now, rnd: rs };
    match u {
        Unit::Timer { now: n2, rnd: r2 } => {
            assert(n2 == now && r2 == rs);
            assert(timeout_step(v0.slots[cc].q, n2, r2.conn, s1.slots[cc].q, ev));
        },
        _ => {},
    }
}

/// The template a unit on held slot `cc` runs against once its main step left the connection at `q`.
pub open spec fn slot_left(v0: SpecServer, cc: ConnId, q: SpecQuicServer, mem: nat) -> SpecServer {
    SpecServer { slots: v0.slots.insert(cc, SpecSlot { q, mem, ..v0.slots[cc] }), ..v0 }
}

/// `holed`, for a slot taken out (`take_slot`) and nothing else moved.
#[verifier::spinoff_prover]
proof fn lemma_taken_holed<'a, S: QsNeeds<'a>, R: RouteApi>(a: UnitsG<'a, S, R>, z: UnitsG<'a, S, R>, c: usize, g0: SlotG<S>, g: SlotG<S>)
    requires
        a.inv(),
        a.v@.slots.contains_key(c as u64),
        c < a.slots@.len(),
        a.slots@[c as int] == Some(g0),
        z == (UnitsG { slots: z.slots, owners: z.owners, ..a }),
        super::owners::held_ok(z.owners, z.slots@),
        z.slots@ == a.slots@.update(c as int, None),
        g.hshake == g0.hshake && g.addrs == g0.addrs,
        g.q.wf(),
        slot_from(a.v@.cfg.reset_key, SpecSlot { q: g.q.view(), ..a.v@.slots[c as u64] }),
        qs_paths_same(a.v@.slots[c as u64].q, g.q.view()),
    ensures
        holed(a, z, c as u64, g, false, slot_left(a.v@, c as u64, g.q.view(), g.q.mem_len())),
{
    let v0 = a.v@;
    let cc = c as u64;
    let base0 = slot_left(v0, cc, g.q.view(), g.q.mem_len());
    assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
    assert(v0.slots.dom().insert(cc) =~= v0.slots.dom());
    assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
}

/// `holed`, for the ring's first slot taken out with its place in the ring (`pump_unit`).
#[verifier::spinoff_prover]
proof fn lemma_popped_holed<'a, S: QsNeeds<'a>, R: RouteApi>(a: UnitsG<'a, S, R>, z: UnitsG<'a, S, R>, c: usize, g0: SlotG<S>, g: SlotG<S>)
    requires
        a.inv(),
        a.v@.slots.contains_key(c as u64),
        c < a.slots@.len(),
        a.slots@[c as int] == Some(g0),
        z == (UnitsG { slots: z.slots, owners: z.owners, backlog: z.backlog, ..a }),
        super::owners::held_ok(z.owners, z.slots@),
        z.slots@ == a.slots@.update(c as int, None),
        z.backlog.wf() && z.backlog.cap() == MAX_CONNS,
        a.backlog.items().len() > 0 && a.backlog.items()[0] == c as u32,
        z.backlog.items() == a.backlog.items().drop_first(),
        g.hshake == g0.hshake && g.addrs == g0.addrs,
        g.q.wf(),
        slot_from(a.v@.cfg.reset_key, SpecSlot { q: g.q.view(), ..a.v@.slots[c as u64] }),
        slot_on_paths(SpecSlot { q: g.q.view(), mem: g.q.mem_len(), ..a.v@.slots[c as u64] }),
    ensures
        holed(a, z, c as u64, g, true, slot_left(a.v@, c as u64, g.q.view(), g.q.mem_len())),
{
    let v0 = a.v@;
    let cc = c as u64;
    let base0 = slot_left(v0, cc, g.q.view(), g.q.mem_len());
    assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
    assert(v0.slots.dom().insert(cc) =~= v0.slots.dom());
    assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
}

/// The backlog unit's main call, within its budget.
#[verifier::spinoff_prover]
fn pump_call<'a, S: QsNeeds<'a>>(q: &mut S, now: u64, rnd: &Pool, Tracked(b): Tracked<&mut Budget>) -> (r: (
    CapVec<AppEvent>,
    Ghost<(nat, nat, nat)>,
))
    requires
        old(q).wf(),
        old(b).n() >= x_q(3 * quic::conn::B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat),
    ensures
        final(q).wf(),
        r.0.wf(),
        r.0.cap() <= qs_ev_cap(),
        pump_step(old(q).view(), now, rand_of(rnd@), final(q).view(), r.0@, r.1@),
        quic::rfc_resets::tokens_held(old(q).view().v_conn_spec()) ==> slot_sound(old(q).view()),
        old(b).n() - final(b).n() <= x_q(3 * quic::conn::B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat),
        S::capped() ==> final(b).asked() <= old(b).asked() + m_pump(),
{
    let rr = pool_rand(rnd);
    let ghost q0 = q.view();
    proof {
        q.lemma_wf();
        lemma_q_le(
            3 * quic::conn::B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + quictls::api::qs_events(q0),
            3 * quic::conn::B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat,
            q.mem_len(),
        );
    }
    assert(quic::rfc_resets::tokens_held(q0.v_conn_spec()) ==> slot_sound(q0)) by {
        reveal(slot_sound);
    }
    q.pump_backlog(now, &rr, Tracked(b))
}

/// What a connection's own invariant gives the shell (apart, for the rlimit of `pump_unit`).
#[verifier::spinoff_prover]
proof fn lemma_wf_fit<'a, S: QsNeeds<'a>>(q: S)
    requires
        q.wf(),
    ensures
        slot_fit(q.view()),
{
    q.lemma_wf();
    reveal(slot_fit);
}

/// A stopping server's step (`unit_step`'s `Part` arm) from its main step's view `s1`.
#[verifier::spinoff_prover]
proof fn lemma_part_end(v0: SpecServer, s1: SpecServer, cc: ConnId, end: bool, now: u64)
    requires
        v0.stop,
        v0.slots.dom().finite(),
        v0.slots.dom().len() <= MAX_CONNS,
        v0.slots.contains_key(cc),
        s1.slots.dom() == v0.slots.dom().insert(cc),
        part_step(v0.slots[cc].q, end, now, s1.slots[cc].q),
        units_frame(v0, s1, Some(cc)),
        s1.slots[cc].started == v0.slots[cc].started,
        s1.slots[cc].addrs == v0.slots[cc].addrs,
        s1.hist == v0.hist,
        s1.route == v0.route,
    ensures
        unit_ok(v0, Unit::Part { c: cc, end, now }, s1),
{
    hide(part_step);
    assert(s1.slots.dom() =~= v0.slots.dom());
    assert(s1.slots.contains_key(cc));
}

/// The backlog unit's step (`unit_step`'s `Pump` arm) from its main step's view `s1`.
proof fn lemma_pump_end(
    v0: SpecServer,
    s1: SpecServer,
    cc: ConnId,
    now: u64,
    rs: SpecRand,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
)
    requires
        v0.slots.dom().finite(),
        v0.slots.dom().len() <= MAX_CONNS,
        v0.backlog.len() > 0 && v0.backlog[0] == cc,
        v0.slots.contains_key(cc),
        slot_sound(v0.slots[cc].q),
        slot_fit(s1.slots[cc].q),
        s1.slots.dom() == v0.slots.dom().insert(cc),
        pump_step(v0.slots[cc].q, now, rs, s1.slots[cc].q, ev, prog),
        units_frame(v0, s1, Some(cc)),
        s1.slots[cc].started == v0.slots[cc].started,
        s1.slots[cc].addrs == v0.slots[cc].addrs,
        s1.hist == v0.hist,
        s1.route == v0.route,
    ensures
        unit_step(v0, Unit::Pump { now, rnd: rs }, s1),
        admitted_ok(v0, s1),
        head_pumped(v0, now, rs, cc, s1),
{
    assert(s1.slots.dom() =~= v0.slots.dom());
    lemma_head_pumped(v0, s1, cc, now, rs, ev, prog);
    assert(s1.slots.contains_key(cc));
    assert(v0.backlog.contains(cc));
    let u = Unit::Pump { now, rnd: rs };
    match u {
        Unit::Pump { now: n2, rnd: r2 } => {
            assert(n2 == now && r2 == rs);
            assert(pump_step(v0.slots[cc].q, n2, r2, s1.slots[cc].q, ev, prog));
        },
        _ => {},
    }
}

/// What `pump_unit` says of its result, from what `finish` says: `s1` its main step's view, `z` the view after it.
#[verifier::spinoff_prover]
proof fn lemma_pump_done(
    v0: SpecServer,
    s1: SpecServer,
    z: SpecServer,
    cc: ConnId,
    now: u64,
    rnd: Seq<u8>,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
)
    requires
        v0.slots.dom().finite(),
        v0.slots.dom().len() <= MAX_CONNS,
        v0.backlog.len() > 0 && v0.backlog[0] == cc,
        v0.slots.contains_key(cc),
        s1.slots.dom() == v0.slots.dom().insert(cc),
        pump_step(v0.slots[cc].q, now, rand_of(rnd), s1.slots[cc].q, ev, prog),
        units_frame(v0, s1, Some(cc)),
        s1.slots[cc].started == v0.slots[cc].started,
        s1.slots[cc].addrs == v0.slots[cc].addrs,
        s1.hist == v0.hist,
        s1.route == v0.route,
        rnd.len() == RAND_POOL,
        cids_in(v0.route, z.route, rand_ranges(rand_of(rnd))),
        slot_sound(v0.slots[cc].q),
        slot_fit(s1.slots[cc].q),
        z.slots.contains_key(cc) ==> {
            let q = z.slots[cc].q;
            &&& tail_left(s1.slots[cc].q, q) && slot_sound(q)
            &&& !drained(q)
        },
    ensures
        unit_ok(v0, Unit::Pump { now, rnd: rand_of(rnd) }, s1),
        head_pumped(v0, now, rand_of(rnd), cc, s1),
        cids_drawn(v0.route, z.route, rnd, N_RANGES as int),
        pump_less(v0, z, cc),
{
    lemma_pump_end(v0, s1, cc, now, rand_of(rnd), ev, prog);
    lemma_cids_drawn(v0.route, z.route, rnd, N_RANGES as int);
    lemma_head_pumped(v0, s1, cc, now, rand_of(rnd), ev, prog);
    lemma_pump_less(v0, s1.slots[cc].q, z, cc, now, rand_of(rnd), ev, prog);
}

/// A unit's result against the view `old` before it: the tail, the frames, the request answered (`unit_served`).
pub open spec fn unit_end(old: SpecServer, r: UnitOut, new: SpecServer) -> bool {
    &&& unit_left(old, r, new)
    &&& unit_served(old, r.1@, r.2@)
}

/// The tail and the frames.
pub open spec fn unit_left(old: SpecServer, r: UnitOut, new: SpecServer) -> bool {
    &&& tail_ok(r, new)
    &&& units_frame(old, new, Some(r.1@))
    &&& unit_frame(old, new, r.0)
}

/// A kept slot's `timer_left`: its timer is its connection's `next_timeout` (`timers_armed`).
pub(crate) proof fn lemma_left_kept(old: SpecServer, r: UnitOut, new: SpecServer)
    requires
        r.0 == Some(r.1@),
        new.slots.contains_key(r.1@),
        crate::wake::timers_armed(new),
    ensures
        forall|t: u64| #[trigger] timer_left(old, t, r, new),
{
    let c = r.1@;
    assert forall|t: u64| #[trigger] timer_left(old, t, r, new) by {
        if !slot_due(new, c, t) {
            lemma_not_due_ready(new, c, t);
        }
    }
}

/// A unit that moves the history alone leaves every timer and the route table.
pub(crate) proof fn lemma_left_same(old: SpecServer, r: UnitOut, new: SpecServer)
    requires
        r.0 is None,
        new.slots == old.slots,
        new.timers == old.timers,
        new.route == old.route,
    ensures
        forall|t: u64, p: Seq<u8>| #[trigger] dgram_end(old, t, r, new, p),
{
}

/// `part_step` on connection `q`: the GOAWAY, or the end.
fn part_call<'a, S: QsNeeds<'a>>(q: &mut S, end: bool, now: u64, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<AppEvent>)
    requires
        old(q).wf(),
        end ==> qs_told(old(q).view()),
        old(b).n() >= x_q(QS_EVENTS_CAP as nat),
    ensures
        final(q).wf(),
        part_step(old(q).view(), end, now, final(q).view()),
        qs_told(final(q).view()),
        end ==> !conn_open(final(q).view()),
        ev.wf(),
        ev.cap() == 0,
        old(b).n() - final(b).n() <= x_q(QS_EVENTS_CAP as nat),
        S::capped() ==> final(b).asked() <= old(b).asked() + m_goaway() + m_small(),
{
    proof {
        q.lemma_wf();
        lemma_part_cost(q.mem_len());
    }
    if end || !q.h3_started(Tracked(b)) || !q.is_open(Tracked(b)) {
        q.end(now, Tracked(b));
        CapVec::new(0)
    } else {
        q.goaway(Tracked(b))
    }
}

/// Whether the backlog unit drops connection `q` (N3). N8: a drained connection is droppable, so it does.
fn droppable<'a, S: QsNeeds<'a>>(q: &S, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        q.wf(),
        old(b).n() >= x_q(0),
    ensures
        r == slot_droppable(q.view()),
        drained(q.view()) ==> r,
        old(b).n() - final(b).n() <= x_q(0),
        S::capped() ==> final(b).asked() <= old(b).asked(),
{
    proof {
        q.lemma_wf();
        lemma_q_le(0, 0, q.mem_len());
        if drained(q.view()) {
            quictls::api::lemma_drained_droppable(q.view());
        }
    }
    q.is_droppable(Tracked(b))
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// Slot `c`'s entry out of the table, a hole left: one move in a table made at its full length at boot (nothing
    /// shifts, nothing grows).
    pub(crate) fn take_slot(&mut self, c: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Option<SlotG<S>>)
        requires
            c < old(self).slots@.len(),
            super::owners::held_ok(old(self).owners, old(self).slots@),
            old(self).slots@[c as int] matches Some(g) ==> g.q.wf(),
            old(b).n() >= X_OWN + 1,
        ensures
            r == old(self).slots@[c as int],
            super::owners::held_ok(final(self).owners, final(self).slots@),
            final(self).owners->0.mem_len() == old(self).owners->0.mem_len(),
            final(self).slots@ == old(self).slots@.update(c as int, None),
            final(self).cfg == old(self).cfg && final(self).names == old(self).names && final(self).stop == old(self).stop && final(self).rst == old(self).rst && final(self).tp == old(self).tp && final(self).adm == old(self).adm && final(self).free == old(self).free,
            final(self).route == old(self).route && final(self).timers == old(self).timers,
            final(self).backlog == old(self).backlog && final(self).hs == old(self).hs && final(self).v == old(self).v,
            final(self).handler == old(self).handler,
            old(b).n() - final(b).n() <= X_OWN + 1,
            final(b).asked() <= old(b).asked(),
    {
        proof {
            reveal(super::owners::held_ok);
        }
        tick(Tracked(b), 1);
        let ghost s0 = self.slots@;
        let mut tmp: Option<SlotG<S>> = None;
        self.slots.set_and_swap(c, &mut tmp);
        proof {
            assert(s0.len() == MAX_CONNS);
        }
        match &tmp {
            Some(g) => {
                if let Some(t) = self.owners.take() {
                    self.owners = Some(super::owners::drop_keys(t, g, c, Ghost(s0), Tracked(b)));
                }
            },
            None => {
                proof {
                    assert(self.slots@ =~= s0);
                }
            },
        }
        tmp
    }

    /// `x` into slot `c` of the table: one move, as `take_slot`.
    pub(crate) fn set_slot(&mut self, c: usize, x: Option<SlotG<S>>, Tracked(b): Tracked<&mut Budget>)
        requires
            c < old(self).slots@.len(),
            super::owners::held_ok(old(self).owners, old(self).slots@),
            old(self).slots@[c as int] is None,
            x matches Some(g) ==> g.q.wf(),
            old(b).n() >= set_cost(x),
        ensures
            super::owners::held_ok(final(self).owners, final(self).slots@),
            final(self).owners->0.mem_len() == old(self).owners->0.mem_len(),
            final(self).slots@ == old(self).slots@.update(c as int, x),
            final(self).cfg == old(self).cfg && final(self).names == old(self).names && final(self).stop == old(self).stop && final(self).rst == old(self).rst && final(self).tp == old(self).tp && final(self).adm == old(self).adm && final(self).free == old(self).free,
            final(self).route == old(self).route && final(self).timers == old(self).timers,
            final(self).backlog == old(self).backlog && final(self).hs == old(self).hs && final(self).v == old(self).v,
            final(self).handler == old(self).handler,
            old(b).n() - final(b).n() <= set_cost(x),
            final(b).asked() <= old(b).asked(),
    {
        proof {
            reveal(super::owners::held_ok);
        }
        tick(Tracked(b), 1);
        let ghost s0 = self.slots@;
        match &x {
            Some(g) => {
                if let Some(t) = self.owners.take() {
                    self.owners = Some(super::owners::add_keys(t, g, c, Ghost(s0), Tracked(b)));
                }
            },
            None => {
                proof {
                    assert(s0.update(c as int, x) =~= s0);
                }
            },
        }
        self.slots.set(c, x);
    }

    /// The rest of a unit after its main call on slot `c` returned `ev` (`g` the slot, out of the table): the shell's
    /// own calls (`tail`), then the slot's bookkeeping (`settle`) and its return to the table, or, for the backlog
    /// unit (`pumped`), its removal once droppable (N3; its table entries, timer and slot freed, `drop_empty`).
    #[verifier::spinoff_prover]
    pub(crate) fn finish(
        &mut self,
        c: usize,
        g: SlotG<S>,
        pumped: bool,
        ev: CapVec<AppEvent>,
        Ghost(a): Ghost<Self>,
        Ghost(base0): Ghost<SpecServer>,
        Ghost(ks): Ghost<Seq<Seq<u8>>>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            holed(a, *old(self), c as u64, g, pumped, base0),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            old(b).n() >= x_back(),
            tail_pre::<S>(a.v@.route, c as u64, g.q.view(), ks),
        ensures
            final(self).inv(),
            unit_end(a.v@, r, final(self).view_spec()),
            r.1@ == c as u64,
            !pumped ==> r.0 == Some(c as u64),
            r.0 matches Some(x) ==> x == c as u64,
            pumped ==> ring_popped(a.v@.backlog, final(self).v@.backlog, c as u64),
            !pumped ==> ring_grew(a.v@.backlog, final(self).v@.backlog),
            pumped ==> tail_served(c as u64, r.2@),
            r.0 is None ==> !final(self).v@.slots.contains_key(c as u64),
            pumped && r.0 is Some ==> final(self).v@.slots.contains_key(c as u64) && !drained(
                final(self).v@.slots[c as u64].q,
            ),
            // an ended connection kept is retired, with no more left of it (`dropped`)
            r.0 is Some ==> {
                let q = final(self).v@.slots[c as u64].q;
                tail_left(g.q.view(), q) && slot_sound(q) && (conn_ended(q) ==> q.v_conn_spec().v_closed_retired())
            },
            r.0 is Some ==> quictls::api_spec::qs_ensures::qs_swept(final(self).v@.slots[c as u64].q),
            // nor does the tail leave a redraw due that was not
            forall|t: u64|
                r.0 is Some && #[trigger] redraw_calm(g.q.view(), t) ==> redraw_calm(final(self).v@.slots[c as u64].q, t),
            forall|t: u64|
                t < u64::MAX && r.0 is Some && #[trigger] woken(g.q.view(), t)
                    ==> ready(final(self).v@.slots[c as u64].q, t),
            forall|t: u64| #[trigger] timer_left(a.v@, t, r, final(self).v@),
            cids_in(a.v@.route, final(self).v@.route, ks),
            final(self).v@.hist == base0.hist,
            ({
                let v0 = r.2@[0];
                &&& v0.slots.dom() == base0.slots.dom()
                &&& v0.slots[c as u64].q == g.q.view()
                &&& v0.slots[c as u64].addrs == base0.slots[c as u64].addrs
                &&& v0.slots[c as u64].started == base0.slots[c as u64].started
                &&& v0.route == base0.route
                &&& v0.hist == base0.hist
                &&& units_frame(a.v@, v0, Some(c as u64))
            }),
            old(b).n() - final(b).n() <= x_back(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_tail(),
    {
        let ghost b0 = b.n();
        let ghost cc = c as u64;
        let ghost z0 = *self;
        let ghost g0 = g;
        let mut g = g;
        proof {
            lemma_envelope_values();
            lemma_ev_drop_values();
        }
        drop_events(ev, QS_EV_CAP, Tracked(b));
        let (Ghost(qs), Ghost(ts)) = tail(&mut g.q, &mut self.route, &mut self.handler, &self.names, c as u64, Ghost(ks), Tracked(b));
        proof {
            g.q.lemma_wf();
            lemma_q_le(0, 0, g.q.mem_len());
        }
        assert(slot_sound(g.q.view())) by {
            reveal(slot_sound);
        }
        let kept = !pumped || !droppable(&g.q, Tracked(b));
        proof {
            lemma_chain_hs(a.names@, qs, ts, cc);
            lemma_tail_left(a.names@, qs, ts, cc);
            assert forall|t: u64| #[trigger] redraw_calm(qs[0], t) implies redraw_calm(qs.last(), t) by {
                lemma_chain_calm(a.names@, qs, ts, cc, t, qs.len() - 1);
            }
        }
        let ghost q1 = qs[0];
        let ghost t1 = ts.last();
        proof {
            self.route.lemma_wf();
            Self::lemma_mid_made(z0, *self, a, c, g0, g, pumped, base0, qs, ts);
        }
        assert(self.mid(a, c, g, pumped, base0, qs, ts));
        if kept {
            let r = self.finish_kept(c, g, pumped, Ghost(a), Ghost(base0), Ghost(qs), Ghost(ts), Tracked(b));
            proof {
                lemma_left_kept(a.v@, r, self.v@);
                lemma_unit_served(a.v@, cc, qs, r.2@);
                if pumped {
                    lemma_tail_served(cc, qs, r.2@);
                }
            }
            r
        } else {
            let r = self.finish_gone(c, g, Ghost(a), Ghost(base0), Ghost(qs), Ghost(ts), Tracked(b));
            proof {
                lemma_cids_gone(a.v@.route, t1, self.v@.route, ks, cc);
                lemma_tail_served(cc, qs, r.2@);
                lemma_unit_served(a.v@, cc, qs, r.2@);
            }
            r
        }
    }

    /// `finish` between the tail and the slot's return: `holed` but for the route table, moved along `ts`, and slot
    /// `c`'s connection, moved along `qs`.
    pub open spec fn mid(
        &self,
        a: Self,
        c: usize,
        g: SlotG<S>,
        pumped: bool,
        base0: SpecServer,
        qs: Seq<SpecQuicServer>,
        ts: Seq<SpecTable>,
    ) -> bool {
        &&& holed_tables(a, *self, c as u64, pumped, base0)
        &&& holed_view(a, c as u64, base0)
        &&& slot_from(a.v@.cfg.reset_key, base0.slots[c as u64])
        &&& g.hshake == handshakes(a.v@).contains(c as u64)
        &&& g.q.wf()
        &&& g.q.view() == qs.last()
        &&& addrs_ok(g.addrs, base0.slots[c as u64].addrs)
        &&& slot_on_paths(SpecSlot { q: qs.last(), ..base0.slots[c as u64] })
        &&& tail_chain(a.names@, qs, ts, c as u64)
        &&& qs[0] == base0.slots[c as u64].q
        &&& ts[0] == a.v@.route
        &&& tail_post::<S>(a.v@.route, c as u64, qs.last(), ts.last())
        &&& quictls::api::accept_kept(qs[0], qs.last())
        &&& self.route.wf()
        &&& self.route.view() == ts.last()
        &&& quic::rfc_resets::tokens_held(qs.last().v_conn_spec())
    }

    /// The tail makes `mid` of `holed`: it moves the route table and slot `c`'s connection alone.
    #[verifier::spinoff_prover]
    proof fn lemma_mid_made(o: Self, z: Self, a: Self, c: usize, g0: SlotG<S>, g: SlotG<S>, pumped: bool, base0: SpecServer, qs: Seq<SpecQuicServer>,
        ts: Seq<SpecTable>)
        requires
            holed(a, o, c as u64, g0, pumped, base0),
            z == (UnitsG { route: z.route, handler: z.handler, ..o }),
            g == (SlotG { q: g.q, ..g0 }),
            g.q.wf(),
            g.q.view() == qs.last(),
            qs_paths_same(g0.q.view(), g.q.view()),
            tail_chain(a.names@, qs, ts, c as u64),
            qs[0] == g0.q.view(),
            ts[0] == o.route.view(),
            tail_post::<S>(o.route.view(), c as u64, qs.last(), ts.last()),
            quictls::api::accept_kept(qs[0], qs.last()),
            z.route.wf(),
            z.route.view() == ts.last(),
            quic::rfc_resets::tokens_held(qs.last().v_conn_spec()),
        ensures
            z.mid(a, c, g, pumped, base0, qs, ts),
    {
    }

    /// `finish`'s end for a slot that stays: its bookkeeping (`settle`), then its return to the table.
    #[verifier::spinoff_prover]
    pub(crate) fn finish_kept(
        &mut self,
        c: usize,
        g: SlotG<S>,
        pumped: bool,
        Ghost(a): Ghost<Self>,
        Ghost(base0): Ghost<SpecServer>,
        Ghost(qs): Ghost<Seq<SpecQuicServer>>,
        Ghost(ts): Ghost<Seq<SpecTable>>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).mid(a, c, g, pumped, base0, qs, ts),
            old(b).n() >= 4 * x_q(0) + x_tm() + 1 + X_OWN,
        ensures
            final(self).inv(),
            unit_left(a.v@, r, final(self).view_spec()),
            r.1@ == c as u64,
            r.0 == Some(c as u64),
            pumped ==> ring_popped(a.v@.backlog, final(self).v@.backlog, c as u64),
            !pumped ==> ring_grew(a.v@.backlog, final(self).v@.backlog),
            final(self).v@.slots.contains_key(c as u64) && final(self).v@.slots[c as u64].q == qs.last(),
            final(self).v@.route == ts.last(),
            final(self).v@.slots[c as u64].addrs == base0.slots[c as u64].addrs,
            final(self).v@.slots[c as u64].started == base0.slots[c as u64].started,
            final(self).v@.hist == base0.hist,
            first_view(a.v@, base0, r.2@[0], c as u64),
            tail_shows(c as u64, qs, r.2@),
            old(b).n() - final(b).n() <= 4 * x_q(0) + x_tm() + 1 + X_OWN,
            S::capped() ==> final(b).asked() <= old(b).asked(),
    {
        let ghost cc = c as u64;
        let ghost i1 = self.backlog.items();
        let mut g = g;
        let ghost g0 = g;
        let ghost z = *self;
        proof {
            Self::lemma_mid_settle(z, a, c, g, pumped, base0, qs, ts);
            g.q.lemma_wf();
        }
        settle(&mut g, &mut self.timers, &mut self.backlog, &mut self.hs, c as u32, Tracked(b));
        let ghost sl = SpecSlot { q: qs.last(), mem: g.q.mem_len(), ..base0.slots[cc] };
        let ghost base = back_base(a.v@, *self, cc, base0, sl);
        proof {
            Self::lemma_kept_pre(z, *self, a, c, g0, g, pumped, base0, sl, qs, ts);
        }
        self.put_back(c, Some(g), pumped, true, Ghost(a), Ghost(base0), Ghost(base), Ghost(qs), Ghost(ts), Ghost(ts.last()), Ghost(i1), Ghost(g0.hshake), Tracked(b))
    }

    /// What `settle` needs of `mid`.
    #[verifier::spinoff_prover]
    proof fn lemma_mid_settle(o: Self, a: Self, c: usize, g: SlotG<S>, pumped: bool, base0: SpecServer, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>)
        requires
            o.mid(a, c, g, pumped, base0, qs, ts),
        ensures
            c < MAX_CONNS,
            g.q.wf(),
            g.q.view() == qs.last(),
            o.timers.wf() && o.timers.cap() == MAX_CONNS,
            o.backlog.wf() && o.backlog.cap() == MAX_CONNS,
            o.hs <= MAX_CONNS,
            g.hshake ==> o.hs >= 1,
    {
        lemma_hs_cap(a.v@);
    }

    /// What `put_back` needs once `settle` took `o` to `z` and slot `c` from `g0` to `g`.
    #[verifier::spinoff_prover]
    proof fn lemma_kept_pre(
        o: Self,
        z: Self,
        a: Self,
        c: usize,
        g0: SlotG<S>,
        g: SlotG<S>,
        pumped: bool,
        base0: SpecServer,
        sl: SpecSlot,
        qs: Seq<SpecQuicServer>,
        ts: Seq<SpecTable>,
    )
        requires
            o.mid(a, c, g0, pumped, base0, qs, ts),
            g.q == g0.q && g.addrs == g0.addrs,
            sl == (SpecSlot { q: qs.last(), mem: g.q.mem_len(), ..base0.slots[c as u64] }),
            sl.mem <= mem_qs(),
            g.hshake == !g.q.view().v_conn_spec().v_live(PacketKind::OneRtt),
            z.hs as int == o.hs as int - (if g0.hshake { 1int } else { 0int }) + (if g.hshake { 1int } else { 0int }),
            z.timers.wf() && z.timers.cap() == MAX_CONNS,
            forall|s: u32| s != c as u32 ==> (#[trigger] z.timers.view().contains_key(s) <==> o.timers.view().contains_key(s)),
            forall|s: u32| s != c as u32 && #[trigger] o.timers.view().contains_key(s) ==> z.timers.view()[s] == o.timers.view()[s],
            qs_next_timeout_kp(g.q.view(), idx_of(z.timers.view(), c as u32)),
            z.backlog.wf() && z.backlog.cap() == MAX_CONNS,
            z.backlog.items() == o.backlog.items() || z.backlog.items() == o.backlog.items().push(c as u32),
            work_due(g.q.view()) ==> z.backlog.items().contains(c as u32),
            quictls::api::hs_open(g.q.view()) ==> z.timers.view().contains_key(c as u32) && z.timers.view()[c as u32]
                <= g.q.view().v_conn_spec().v_hs_dl_spec(),
            z.slots == o.slots,
            z.owners == o.owners,
            z.free == o.free,
            z.route == o.route,
            z.cfg == o.cfg && z.names == o.names && z.stop == o.stop && z.rst == o.rst && z.tp == o.tp && z.adm == o.adm,
        ensures
            z.back_pre(a, c, Some(g), pumped, true, base0, back_base(a.v@, z, c as u64, base0, sl), qs, ts, ts.last(), o.backlog.items(), g0.hshake),
    {
        g.q.lemma_wf();
    }

    /// `finish`'s end for a droppable slot of the backlog unit (N3): `drop_slot`, then the hole in the table.
    #[verifier::spinoff_prover]
    fn finish_gone(
        &mut self,
        c: usize,
        g: SlotG<S>,
        Ghost(a): Ghost<Self>,
        Ghost(base0): Ghost<SpecServer>,
        Ghost(qs): Ghost<Seq<SpecQuicServer>>,
        Ghost(ts): Ghost<Seq<SpecTable>>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).mid(a, c, g, true, base0, qs, ts),
            slot_droppable(qs.last()),
            old(b).n() >= quic::api::route::x_route_remove(crate::cost::ROUTE_N as nat) + x_tm() + x_q(0) + 1,
        ensures
            final(self).inv(),
            unit_left(a.v@, r, final(self).view_spec()),
            r.1@ == c as u64,
            r.0 is None,
            !final(self).v@.slots.contains_key(c as u64),
            quic::api::route::route_step_remove_conn(ts.last(), final(self).v@.route, c as u64),
            ring_popped(a.v@.backlog, final(self).v@.backlog, c as u64),
            final(self).v@.hist == base0.hist,
            first_view(a.v@, base0, r.2@[0], c as u64),
            tail_shows(c as u64, qs, r.2@),
            old(b).n() - final(b).n() <= quic::api::route::x_route_remove(crate::cost::ROUTE_N as nat) + x_tm() + x_q(0) + 1,
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_route_remove(),
    {
        let ghost cc = c as u64;
        let ghost i1 = self.backlog.items();
        let ghost gh0 = g.hshake;
        let ghost sl = SpecSlot { q: qs.last(), mem: g.q.mem_len(), ..base0.slots[cc] };
        let ghost z = *self;
        proof {
            Self::lemma_mid_drop(z, a, c, g, base0, qs, ts);
            g.q.lemma_wf();
        }
        self.drop_slot(c, g, Ghost(base0), Tracked(b));
        let ghost base = back_base(a.v@, *self, cc, base0, sl);
        proof {
            Self::lemma_gone_pre(z, *self, a, c, g, base0, sl, qs, ts);
        }
        self.put_back(c, None, true, false, Ghost(a), Ghost(base0), Ghost(base), Ghost(qs), Ghost(ts), Ghost(self.route.view()), Ghost(i1), Ghost(gh0), Tracked(b))
    }

    /// What `drop_slot` needs of `mid`.
    proof fn lemma_mid_drop(o: Self, a: Self, c: usize, g: SlotG<S>, base0: SpecServer, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>)
        requires
            o.mid(a, c, g, true, base0, qs, ts),
            slot_droppable(qs.last()),
        ensures
            c < MAX_CONNS,
            o.route.wf(),
            o.route.view() == ts.last(),
            o.timers.wf() && o.timers.cap() == MAX_CONNS,
            o.free.wf() && o.free.cap() == MAX_CONNS,
            o.free.items().len() + base0.slots.dom().len() == MAX_CONNS,
            forall|d: ConnId| d < MAX_CONNS ==> (#[trigger] o.free.items().contains(d as u32) <==> !base0.slots.contains_key(d)),
            base0.slots.contains_key(c as u64),
            g.hshake ==> o.hs >= 1,
            g.q.wf(),
            g.q.view() == qs.last(),
            a.backlog.wf() && a.backlog.items().len() > 0,
            o.v == a.v,
    {
    }

    /// What `put_back` needs once `drop_slot` took slot `c` of `o` away, leaving `z`.
    #[verifier::spinoff_prover]
    proof fn lemma_gone_pre(o: Self, z: Self, a: Self, c: usize, g: SlotG<S>, base0: SpecServer, sl: SpecSlot, qs: Seq<SpecQuicServer>, ts: Seq<SpecTable>)
        requires
            o.mid(a, c, g, true, base0, qs, ts),
            slot_droppable(qs.last()),
            sl == (SpecSlot { q: qs.last(), mem: sl.mem, ..base0.slots[c as u64] }),
            sl.mem <= mem_qs(),
            z.route.wf(),
            quic::api::route::route_step_remove_conn(o.route.view(), z.route.view(), c as u64),
            z.timers.wf() && z.timers.cap() == MAX_CONNS,
            forall|s: u32| s != c as u32 ==> (#[trigger] z.timers.view().contains_key(s) <==> o.timers.view().contains_key(s)),
            forall|s: u32| s != c as u32 && #[trigger] o.timers.view().contains_key(s) ==> z.timers.view()[s] == o.timers.view()[s],
            !z.timers.view().contains_key(c as u32),
            z.free.wf() && z.free.cap() == MAX_CONNS,
            z.free.items().len() + base0.slots.dom().len() == MAX_CONNS + 1,
            forall|d: ConnId|
                d < MAX_CONNS ==> (#[trigger] z.free.items().contains(d as u32) <==> (!base0.slots.contains_key(d) || d == c as u64)),
            z.hs as int == o.hs as int - (if g.hshake { 1int } else { 0int }),
            z.slots == o.slots,
            z.owners == o.owners,
            z.backlog == o.backlog,
            z.cfg == o.cfg && z.names == o.names && z.stop == o.stop && z.rst == o.rst && z.tp == o.tp && z.adm == o.adm,
        ensures
            z.back_pre(a, c, None, true, false, base0, back_base(a.v@, z, c as u64, base0, sl), qs, ts, z.route.view(), o.backlog.items(), g.hshake),
    {
    }

    /// The backlog unit's drop of slot `c`, droppable (N3): its table entries, its timer, its slot freed, and its
    /// connection dropped (`drop_empty`).
    fn drop_slot(&mut self, c: usize, g: SlotG<S>, Ghost(base0): Ghost<SpecServer>, Tracked(b): Tracked<&mut Budget>)
        requires
            c < MAX_CONNS,
            old(self).route.wf(),
            old(self).timers.wf() && old(self).timers.cap() == MAX_CONNS,
            old(self).free.wf() && old(self).free.cap() == MAX_CONNS,
            old(self).free.items().len() + base0.slots.dom().len() == MAX_CONNS,
            forall|d: ConnId|
                d < MAX_CONNS ==> (#[trigger] old(self).free.items().contains(d as u32) <==> !base0.slots.contains_key(d)),
            base0.slots.contains_key(c as u64),
            g.hshake ==> old(self).hs >= 1,
            g.q.wf(),
            slot_droppable(g.q.view()),
            old(b).n() >= quic::api::route::x_route_remove(crate::cost::ROUTE_N as nat) + x_tm() + x_q(0),
        ensures
            final(self).route.wf(),
            quic::api::route::route_step_remove_conn(old(self).route.view(), final(self).route.view(), c as u64),
            final(self).timers.wf() && final(self).timers.cap() == MAX_CONNS,
            forall|s: u32|
                s != c as u32 ==> (#[trigger] final(self).timers.view().contains_key(s) <==> old(self).timers.view().contains_key(s)),
            forall|s: u32|
                s != c as u32 && #[trigger] old(self).timers.view().contains_key(s) ==> final(self).timers.view()[s]
                    == old(self).timers.view()[s],
            !final(self).timers.view().contains_key(c as u32),
            final(self).free.wf() && final(self).free.cap() == MAX_CONNS,
            final(self).free.items().len() + base0.slots.dom().len() == MAX_CONNS + 1,
            forall|d: ConnId|
                d < MAX_CONNS ==> (#[trigger] final(self).free.items().contains(d as u32) <==> (!base0.slots.contains_key(d)
                || d == c as u64)),
            final(self).hs as int == old(self).hs as int - (if g.hshake { 1int } else { 0int }),
            final(self).slots == old(self).slots,
            final(self).owners == old(self).owners,
            final(self).backlog == old(self).backlog,
            final(self).v == old(self).v,
            final(self).cfg == old(self).cfg && final(self).names == old(self).names && final(self).stop == old(self).stop && final(self).rst == old(self).rst && final(self).tp == old(self).tp && final(self).adm == old(self).adm,
            old(b).n() - final(b).n() <= quic::api::route::x_route_remove(crate::cost::ROUTE_N as nat) + x_tm() + x_q(0),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_route_remove(),
    {
        proof {
            self.route.lemma_wf();
            lemma_route_size(self.route.view());
            self.timers.lemma_count_cap();
            crate::timers::lemma_tcost_le_cap(self.timers.count(), self.timers.cap());
            g.q.lemma_wf();
            lemma_q_le(0, 0, g.q.mem_len());
        }
        self.route.remove_conn(c as u64, Tracked(b));
        self.timers.remove(c as u32, Tracked(b));
        let ghost f0 = self.free.items();
        proof {
            assert(!f0.contains(c as u32));
        }
        self.free.push(c as u32, Tracked(b));
        proof {
            assert(self.free.items() == f0.push(c as u32));
            lemma_push_contains(f0, c as u32);
            assert forall|d: ConnId| d < MAX_CONNS implies (#[trigger] self.free.items().contains(d as u32) <==> (
                !base0.slots.contains_key(d) || d == c as u64)) by {
                assert(f0.contains(d as u32) <==> !base0.slots.contains_key(d));
            }
        }
        if g.hshake {
            self.hs = self.hs - 1;
        }
        let SlotG { q, .. } = g;
        q.drop_empty(Tracked(b));
    }

    pub open spec fn view_spec(&self) -> SpecServer {
        self.v@
    }

    /// `lemma_finish`'s premises on the state before slot `c` goes back (`x` there) and the view moves.
    pub open spec fn back_pre(
        &self,
        a: Self,
        c: usize,
        x: Option<SlotG<S>>,
        pumped: bool,
        kept: bool,
        base0: SpecServer,
        base: SpecServer,
        qs: Seq<SpecQuicServer>,
        ts: Seq<SpecTable>,
        td: SpecTable,
        i1: Seq<u32>,
        gh0: bool,
    ) -> bool {
        &&& a.inv()
        &&& c < MAX_CONNS
        &&& base0.slots.contains_key(c as u64)
        &&& base0.slots.dom() == a.v@.slots.dom().insert(c as u64)
        &&& base0.cfg == a.v@.cfg && base0.stop == a.v@.stop && base0.last_now == a.v@.last_now
        &&& forall|d: ConnId| d != c as u64 && #[trigger] a.v@.slots.contains_key(d) ==> base0.slots[d] == a.v@.slots[d]
        &&& base0.timers == a.v@.timers && base0.route == a.v@.route && base0.backlog == a.v@.backlog
        &&& base0.size == base0.slots.dom().len()
        &&& base0.slots.dom().len() <= MAX_CONNS
        &&& self.slots@ == a.slots@.update(c as int, None)
        &&& super::owners::held_ok(self.owners, self.slots@)
        &&& self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.rst == a.rst && self.tp == a.tp && self.adm == a.adm
        &&& tail_chain(a.names@, qs, ts, c as u64)
        &&& ts[0] == a.v@.route
        &&& qs[0] == base0.slots[c as u64].q
        &&& self.route.wf()
        &&& tail_post::<S>(a.v@.route, c as u64, qs.last(), ts.last())
        &&& base == (SpecServer {
            slots: base0.slots.insert(c as u64, SpecSlot { q: qs.last(), mem: base.slots[c as u64].mem, ..base0.slots[c as u64] }),
            timers: timers_at(a.v@.timers, self.timers.view(), c as u64),
            backlog: ring_view(self.backlog.items()),
            ..base0
        })
        &&& base.slots[c as u64].mem <= mem_qs()
        &&& kept <==> x is Some
        &&& !pumped ==> kept
        &&& x matches Some(g) ==> {
            &&& slot_base(g, base.slots[c as u64])
            &&& g.hshake == !qs.last().v_conn_spec().v_live(PacketKind::OneRtt)
        }
        &&& kept ==> slot_inv(a.v@.cfg.reset_key, base.slots[c as u64], c as u64, base.timers)
        &&& kept ==> self.route.view() == ts.last()
        &&& !kept ==> td == self.route.view() && quic::api::route::route_step_remove_conn(ts.last(), td, c as u64)
            && slot_droppable(qs.last())
        &&& self.timers.wf() && self.timers.cap() == MAX_CONNS
        &&& forall|s: u32|
            s != c as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s))
        &&& forall|s: u32|
            s != c as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                == a.timers.view()[s]
        &&& !kept ==> !self.timers.view().contains_key(c as u32)
        &&& kept ==> qs_next_timeout_kp(qs.last(), idx_of(self.timers.view(), c as u32))
        &&& self.backlog.wf() && self.backlog.cap() == MAX_CONNS
        &&& i1 == (if pumped { a.backlog.items().drop_first() } else { a.backlog.items() })
        &&& pumped ==> a.backlog.items().len() > 0 && a.backlog.items()[0] == c as u32
        &&& kept ==> (self.backlog.items() == i1 || self.backlog.items() == i1.push(c as u32))
        &&& !kept ==> self.backlog.items() == i1
        &&& kept && work_due(qs.last()) ==> self.backlog.items().contains(c as u32)
        &&& self.free.wf() && self.free.cap() == MAX_CONNS
        &&& kept ==> self.free.items().len() + base0.slots.dom().len() == MAX_CONNS && forall|d: ConnId|
            d < MAX_CONNS ==> (#[trigger] self.free.items().contains(d as u32) <==> !base0.slots.contains_key(d))
        &&& !kept ==> self.free.items().len() + base0.slots.dom().len() == MAX_CONNS + 1 && forall|d: ConnId|
            d < MAX_CONNS ==> (#[trigger] self.free.items().contains(d as u32) <==> (!base0.slots.contains_key(d)
            || d == c as u64))
        &&& gh0 == handshakes(a.v@).contains(c as u64)
        &&& self.hs as int == a.hs as int - (if gh0 { 1int } else { 0int }) + (if kept && !qs.last().v_conn_spec().v_live(
            PacketKind::OneRtt,
        ) { 1int } else { 0int })
    }

    /// The end of `finish`: slot `c` back in the table (`x`, none once dropped) and the view moved to the tail's last.
    #[verifier::spinoff_prover]
    fn put_back(
        &mut self,
        c: usize,
        x: Option<SlotG<S>>,
        pumped: bool,
        kept: bool,
        Ghost(a): Ghost<Self>,
        Ghost(base0): Ghost<SpecServer>,
        Ghost(base): Ghost<SpecServer>,
        Ghost(qs): Ghost<Seq<SpecQuicServer>>,
        Ghost(ts): Ghost<Seq<SpecTable>>,
        Ghost(td): Ghost<SpecTable>,
        Ghost(i1): Ghost<Seq<u32>>,
        Ghost(gh0): Ghost<bool>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(b).n() >= set_cost(x),
            old(self).back_pre(a, c, x, pumped, kept, base0, base, qs, ts, td, i1, gh0),
        ensures
            final(self).inv(),
            unit_left(a.v@, r, final(self).view_spec()),
            r.1@ == c as u64,
            !pumped ==> r.0 == Some(c as u64),
            pumped ==> ring_popped(a.v@.backlog, final(self).v@.backlog, c as u64),
            !pumped ==> ring_grew(a.v@.backlog, final(self).v@.backlog),
            r.0 == (if kept { Some(c as u64) } else { None }),
            kept ==> final(self).v@.slots.contains_key(c as u64) && final(self).v@.slots[c as u64].q == qs.last(),
            kept ==> final(self).v@.slots[c as u64].addrs == base0.slots[c as u64].addrs && final(self).v@.slots[c as u64].started
                == base0.slots[c as u64].started,
            !kept ==> !final(self).v@.slots.contains_key(c as u64),
            final(self).v@.route == old(self).route.view(),
            final(self).v@.hist == base0.hist,
            first_view(a.v@, base0, r.2@[0], c as u64),
            tail_shows(c as u64, qs, r.2@),
            old(b).n() - final(b).n() <= set_cost(x),
            final(b).asked() <= old(b).asked(),
    {
        let ghost cc = c as u64;
        let ghost vs = tail_views(base, cc, qs, ts, !kept, td);
        let ghost xg = x;
        self.set_slot(c, x, Tracked(b));
        self.v = Ghost(vs.last());
        proof {
            assert(self.slots@ =~= a.slots@.update(c as int, xg));
            self.lemma_finish(a, c, xg, pumped, kept, base0, base, qs, ts, td, i1, gh0);
            assert(vs[0] == kept_view(base, cc, qs[0], ts[0]));
            lemma_tail_shows(base, cc, qs, ts, !kept, td);
            assert(vs[0].slots.dom() =~= base0.slots.dom());
            if kept {
                assert(vs.len() == qs.len() && qs.len() > 0);
                assert(vs.last() == kept_view(base, cc, qs.last(), ts.last()));
            }
        }
        (if kept { Some(c as u64) } else { None }, Ghost(cc), Ghost(vs))
    }

    /// The free ring holds the slots the view lacks: `base0`'s, and `c` too once it is dropped.
    proof fn lemma_free_after(&self, base0: SpecServer, c: ConnId, kept: bool)
        requires
            c < MAX_CONNS,
            base0.slots.contains_key(c),
            base0.slots.dom().finite(),
            self.v@.slots.dom() =~= if kept {
                base0.slots.dom()
            } else {
                base0.slots.dom().remove(c)
            },
            self.free.wf() && self.free.cap() == MAX_CONNS,
            self.free.items().len() + base0.slots.dom().len() == MAX_CONNS + (if kept { 0int } else { 1int }),
            forall|d: ConnId|
                d < MAX_CONNS ==> (#[trigger] self.free.items().contains(d as u32) <==> (!base0.slots.contains_key(d) || (!kept && d
                    == c))),
        ensures
            self.free_ok(),
    {
        assert forall|d: ConnId| d < MAX_CONNS implies (#[trigger] self.free.items().contains(d as u32) <==> !self.v@.slots.contains_key(d)) by {
            assert(self.v@.slots.contains_key(d) == self.v@.slots.dom().contains(d));
            assert(base0.slots.contains_key(d) == base0.slots.dom().contains(d));
        }
    }

    /// `lemma_finish`'s template: `base` is `a`'s view but for slot `c`, its timer and its place in the ring.
    #[verifier::spinoff_prover]
    proof fn lemma_finish_base(
        &self,
        a: Self,
        c: usize,
        pumped: bool,
        kept: bool,
        base0: SpecServer,
        base: SpecServer,
        qs: Seq<SpecQuicServer>,
        ts: Seq<SpecTable>,
        td: SpecTable,
        i1: Seq<u32>,
    )
        requires
            a.inv(),
            c < MAX_CONNS,
            base0.slots.contains_key(c as u64),
            base0.slots.dom() == a.v@.slots.dom().insert(c as u64),
            base0.cfg == a.v@.cfg && base0.stop == a.v@.stop && base0.last_now == a.v@.last_now,
            forall|d: ConnId| d != c as u64 && #[trigger] a.v@.slots.contains_key(d) ==> base0.slots[d] == a.v@.slots[d],
            base0.timers == a.v@.timers && base0.route == a.v@.route && base0.backlog == a.v@.backlog,
            base0.size == base0.slots.dom().len(),
            base0.slots.dom().len() <= MAX_CONNS,
            base == (SpecServer {
                slots: base0.slots.insert(c as u64, SpecSlot { q: qs.last(), mem: base.slots[c as u64].mem, ..base0.slots[c as u64] }),
                timers: timers_at(a.v@.timers, self.timers.view(), c as u64),
                backlog: ring_view(self.backlog.items()),
                ..base0
            }),
            base.slots[c as u64].mem <= mem_qs(),
            !pumped ==> kept,
            !kept ==> quic::api::route::route_step_remove_conn(ts.last(), td, c as u64) && slot_droppable(qs.last()),
            self.timers.wf() && self.timers.cap() == MAX_CONNS,
            forall|s: u32|
                s != c as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s)),
            forall|s: u32|
                s != c as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                    == a.timers.view()[s],
            !kept ==> !self.timers.view().contains_key(c as u32),
            self.backlog.wf() && self.backlog.cap() == MAX_CONNS,
            i1 == (if pumped { a.backlog.items().drop_first() } else { a.backlog.items() }),
            pumped ==> a.backlog.items().len() > 0 && a.backlog.items()[0] == c as u32,
            kept ==> (self.backlog.items() == i1 || self.backlog.items() == i1.push(c as u32)),
            !kept ==> self.backlog.items() == i1,
            kept && work_due(qs.last()) ==> self.backlog.items().contains(c as u32),
        ensures
            base_ok(a.v@, base, c as u64),
            base.slots[c as u64].mem <= mem_conn(),
            base.backlog.len() <= MAX_CONNS,
            forall|i: int| 0 <= i < base.backlog.len() ==> base.slots.contains_key(#[trigger] base.backlog[i]),
            forall|d: ConnId| #[trigger]
                a.v@.slots.contains_key(d) && d != c as u64 && work_due(a.v@.slots[d].q)
                    ==> base.backlog.contains(d),
            kept && work_due(qs.last()) ==> base.backlog.contains(c as u64),
            !kept ==> !base.timers.contains_key(c as u64) && !base.backlog.contains(c as u64) && drop_ok(
                base,
                c as u64,
                qs.last(),
                ts.last(),
                td,
            ),
    {
        let cc = c as u64;
        let v0 = a.v@;
        a.backlog.lemma_unique();
        self.backlog.lemma_unique();
        assert(v0.slots.dom().finite());
        assert(base.slots.dom() =~= base0.slots.dom());
        lemma_timers_at(a.timers.view(), v0.timers, self.timers.view(), cc);
        lemma_ring(v0.backlog, a.backlog.items(), self.backlog.items(), c as u32, pumped, base.slots);
        lemma_theorem_mem_values();
        assert(base_ok(v0, base, cc));
        if !kept {
            assert(!base.timers.contains_key(cc));
            assert(!base.backlog.contains(cc));
            assert(drop_ok(base, cc, qs.last(), ts.last(), td));
        }
    }

    pub(crate) proof fn lemma_finish(
        &self,
        a: Self,
        c: usize,
        x: Option<SlotG<S>>,
        pumped: bool,
        kept: bool,
        base0: SpecServer,
        base: SpecServer,
        qs: Seq<SpecQuicServer>,
        ts: Seq<SpecTable>,
        td: SpecTable,
        i1: Seq<u32>,
        gh0: bool,
    )
        requires
            a.inv(),
            c < MAX_CONNS,
            base0.slots.contains_key(c as u64),
            base0.slots.dom() == a.v@.slots.dom().insert(c as u64),
            base0.cfg == a.v@.cfg && base0.stop == a.v@.stop && base0.last_now == a.v@.last_now,
            forall|d: ConnId| d != c as u64 && #[trigger] a.v@.slots.contains_key(d) ==> base0.slots[d] == a.v@.slots[d],
            base0.timers == a.v@.timers && base0.route == a.v@.route && base0.backlog == a.v@.backlog,
            base0.size == base0.slots.dom().len(),
            base0.slots.dom().len() <= MAX_CONNS,
            self.slots@ == a.slots@.update(c as int, x),
            super::owners::held_ok(self.owners, self.slots@),
            self.cfg == a.cfg && self.names == a.names && self.stop == a.stop && self.rst == a.rst && self.tp == a.tp && self.adm == a.adm,
            // the tail
            tail_chain(a.names@, qs, ts, c as u64),
            ts[0] == a.v@.route,
            self.route.wf(),
            tail_post::<S>(a.v@.route, c as u64, qs.last(), ts.last()),
            // the slot, kept or dropped
            base == (SpecServer {
                slots: base0.slots.insert(c as u64, SpecSlot { q: qs.last(), mem: base.slots[c as u64].mem, ..base0.slots[c as u64] }),
                timers: timers_at(a.v@.timers, self.timers.view(), c as u64),
                backlog: ring_view(self.backlog.items()),
                ..base0
            }),
            base.slots[c as u64].mem <= mem_qs(),
            kept <==> x is Some,
            !pumped ==> kept,
            x matches Some(g) ==> {
                &&& slot_base(g, base.slots[c as u64])
                &&& g.hshake == !qs.last().v_conn_spec().v_live(PacketKind::OneRtt)
            },
            kept ==> slot_inv(a.v@.cfg.reset_key, base.slots[c as u64], c as u64, base.timers),
            kept ==> self.route.view() == ts.last(),
            !kept ==> td == self.route.view() && quic::api::route::route_step_remove_conn(ts.last(), td, c as u64)
                && slot_droppable(qs.last()),
            // the index, at `c` alone
            self.timers.wf() && self.timers.cap() == MAX_CONNS,
            forall|s: u32|
                s != c as u32 ==> (#[trigger] self.timers.view().contains_key(s) <==> a.timers.view().contains_key(s)),
            forall|s: u32|
                s != c as u32 && #[trigger] a.timers.view().contains_key(s) ==> self.timers.view()[s]
                    == a.timers.view()[s],
            !kept ==> !self.timers.view().contains_key(c as u32),
            kept ==> qs_next_timeout_kp(qs.last(), idx_of(self.timers.view(), c as u32)),
            // the ring
            self.backlog.wf() && self.backlog.cap() == MAX_CONNS,
            i1 == (if pumped { a.backlog.items().drop_first() } else { a.backlog.items() }),
            pumped ==> a.backlog.items().len() > 0 && a.backlog.items()[0] == c as u32,
            kept ==> (self.backlog.items() == i1 || self.backlog.items() == i1.push(c as u32)),
            !kept ==> self.backlog.items() == i1,
            kept && work_due(qs.last()) ==> self.backlog.items().contains(c as u32),
            // the free ring
            self.free.wf() && self.free.cap() == MAX_CONNS,
            kept ==> self.free.items().len() + base0.slots.dom().len() == MAX_CONNS && forall|d: ConnId|
                d < MAX_CONNS ==> (#[trigger] self.free.items().contains(d as u32) <==> !base0.slots.contains_key(d)),
            !kept ==> self.free.items().len() + base0.slots.dom().len() == MAX_CONNS + 1 && forall|d: ConnId|
                d < MAX_CONNS ==> (#[trigger] self.free.items().contains(d as u32) <==> (!base0.slots.contains_key(d)
                || d == c as u64)),
            // T6's count
            gh0 == handshakes(a.v@).contains(c as u64),
            self.hs as int == a.hs as int - (if gh0 { 1int } else { 0int }) + (if kept && !qs.last().v_conn_spec().v_live(
                PacketKind::OneRtt,
            ) { 1int } else { 0int }),
            self.v@ == tail_views(base, c as u64, qs, ts, !kept, td).last(),
        ensures
            self.inv(),
            slot_tail(c as u64, tail_views(base, c as u64, qs, ts, !kept, td)),
            units_frame(a.v@, self.v@, Some(c as u64)),
            units_frame(a.v@, tail_views(base, c as u64, qs, ts, !kept, td)[0], Some(c as u64)),
            self.v@.slots.contains_key(c as u64) == kept,
            self.v@.size <= a.v@.size + 1,
            pumped ==> ring_popped(a.v@.backlog, self.v@.backlog, c as u64),
            !pumped ==> ring_grew(a.v@.backlog, self.v@.backlog),
    {
        let cc = c as u64;
        let v0 = a.v@;
        let vs = tail_views(base, cc, qs, ts, !kept, td);
        let w = vs.last();
        assert(v0.slots.dom().finite());
        assert(base.slots.dom() =~= base0.slots.dom());
        self.lemma_finish_base(a, c, pumped, kept, base0, base, qs, ts, td, i1);
        lemma_timers_at(a.timers.view(), v0.timers, self.timers.view(), cc);
        lemma_ring_popped(a.backlog.items(), self.backlog.items(), c as u32, pumped);
        lemma_tail_slot(base, cc, qs, ts, !kept, td);
        lemma_tail_end(v0, base, cc, qs, ts, !kept, td);
        lemma_count(v0, w, cc);
        assert(kept ==> in_handshake(w.slots[cc].q) == !qs.last().v_conn_spec().v_live(PacketKind::OneRtt));
        assert(self.hs == handshakes(w).len());
        assert(w.cfg == v0.cfg);
        assert(kept ==> w.slots[cc] == base.slots[cc]);
        self.lemma_free_after(base0, cc, kept);
        assert(self.tables_ok());
        lemma_routes_after::<S>(v0, cc, qs.last(), ts.last(), kept, w);
        if kept {
            assert(w.timers == base.timers);
            assert(armed(w, cc));
        }
        Self::lemma_inv_after(a, *self, cc, x);
    }

    /// A unit that leaves every slot: only the history moves (a datagram dropped, refused, or answered with Version
    /// Negotiation or a Retry).
    pub(crate) fn no_slot(&mut self, Ghost(h): Ghost<Seq<Ev>>) -> (r: UnitOut)
        requires
            old(self).inv(),
            h.len() >= old(self).v@.hist.len(),
            h.take(old(self).v@.hist.len() as int) == old(self).v@.hist,
        ensures
            final(self).inv(),
            final(self).v@ == (SpecServer { hist: h, ..old(self).v@ }),
            r.2@ == seq![final(self).v@],
            unit_end(old(self).v@, r, final(self).v@),
            forall|t: u64, p: Seq<u8>| #[trigger] dgram_end(old(self).v@, t, r, final(self).v@, p),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            r.0 is None,
    {
        let ghost v0 = self.v@;
        self.v = Ghost(SpecServer { hist: h, ..v0 });
        proof {
            assert(self.slots_ok(None));
            lemma_grew_same(v0.backlog);
        }
        let ghost vs = seq![self.v@];
        let r = (None, Ghost(0), Ghost(vs));
        proof {
            lemma_left_same(v0, r, self.v@);
            lemma_served_none(v0, r.1@, self.v@);
        }
        r
    }

    /// A due timer's slot: the earliest (`timer_due`, the index's minimum).
    pub(crate) fn timer_slot(&self, now: u64) -> (r: usize)
        requires
            self.inv(),
            timer_due(self.v@, now),
        ensures
            r < MAX_CONNS,
            self.v@.timers.contains_key(r as u64),
            self.v@.timers[r as u64] <= now,
            self.v@.slots.contains_key(r as u64),
    {
        let e = self.timers.earliest();
        proof {
            let c = choose|c: ConnId| #[trigger] self.v@.timers.contains_key(c) && self.v@.timers[c] <= now;
            assert(self.timers.view().contains_key(c as u32));
        }
        match e {
            Some((d, s)) => {
                proof {
                    let c = choose|c: ConnId| #[trigger] self.v@.timers.contains_key(c) && self.v@.timers[c] <= now;
                    assert(self.timers.view().contains_key(c as u32));
                    assert(kle((d, s), (self.timers.view()[c as u32], c as u32)));
                    assert(self.v@.timers.contains_key(s as u64));
                }
                s as usize
            },
            None => {
                proof {
                    assert(false);
                }
                0
            },
        }
    }
}

/// `timer_unit`'s end: its unit (`s1`), the connection IDs it drew, and that the connection's timers are later than `now`.
#[verifier::spinoff_prover]
proof fn lemma_timer_done(v0: SpecServer, s1: SpecServer, v3: SpecServer, cc: ConnId, now: u64, rnd: Seq<u8>, ev: Seq<AppEvent>)
    requires
        v0.slots.dom().finite(),
        v0.slots.dom().len() <= MAX_CONNS,
        v0.timers.contains_key(cc) && v0.timers[cc] <= now,
        v0.slots.contains_key(cc),
        s1.slots.dom() == v0.slots.dom().insert(cc),
        rnd.len() == RAND_POOL,
        timeout_step(v0.slots[cc].q, now, rand_of(rnd).conn, s1.slots[cc].q, ev),
        units_frame(v0, s1, Some(cc)),
        s1.slots[cc].started == v0.slots[cc].started,
        s1.slots[cc].addrs == v0.slots[cc].addrs,
        s1.hist == v0.hist,
        s1.route == v0.route,
        cids_in(v0.route, v3.route, part_ranges(rand_of(rnd).conn)),
        conn_fresh(v0.route, rand_of(rnd).conn) && s1.slots[cc].q.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::conn_paths::v_short_refused(
            v0.slots[cc].q.h3s.conn, s1.slots[cc].q.h3s.conn, rand_of(rnd).conn),
        !conn_fresh(v0.route, rand_of(rnd).conn) ==> s1.slots[cc].q.h3s.conn.cids.issued_g == v0.slots[cc].q.h3s.conn.cids.issued_g,
    ensures
        unit_ok(v0, Unit::Timer { now, rnd: rand_of(rnd) }, s1),
        cids_drawn(v0.route, v3.route, rnd, 4),
        now < u64::MAX ==> woken(s1.slots[cc].q, now),
        served_calm(Some(cc), s1, now),
{
    lemma_timer_end(v0, s1, cc, now, rand_of(rnd), ev);
    lemma_cids_drawn(v0.route, v3.route, rnd, 4);
    lemma_timeout_calm(v0.slots[cc].q, now, rand_of(rnd).conn, s1.slots[cc].q, ev);
    reveal(served_calm);
    if now < u64::MAX {
        lemma_timeout_woken(v0.slots[cc].q, now, rand_of(rnd).conn, s1.slots[cc].q, ev);
    }
}

/// Slot `c`, `g`, has been taken out of `a`, leaving `z`.
#[verifier::opaque]
pub closed spec fn took<'a, S: QsNeeds<'a>, R: RouteApi>(a: UnitsG<'a, S, R>, z: UnitsG<'a, S, R>, c: ConnId, g: SlotG<S>) -> bool {
    &&& a.inv()
    &&& c < MAX_CONNS
    &&& a.slots@[c as int] == Some(g)
    &&& z.slots@ == a.slots@.update(c as int, None)
    &&& super::owners::held_ok(z.owners, z.slots@)
    &&& z.owners->0.mem_len() == a.owners->0.mem_len()
    &&& z.cfg == a.cfg && z.names == a.names && z.stop == a.stop && z.rst == a.rst && z.tp == a.tp && z.adm == a.adm && z.free == a.free
    &&& z.route == a.route && z.timers == a.timers && z.backlog == a.backlog && z.hs == a.hs && z.v == a.v && z.handler == a.handler
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// The timer unit's end: `finish` on the slot its `on_timeout` left, and what the unit ensures.
    #[verifier::spinoff_prover]
    fn timer_ended(
        &mut self,
        c: usize,
        now: u64,
        g: SlotG<S>,
        Ghost(g0): Ghost<SlotG<S>>,
        ev: CapVec<AppEvent>,
        Ghost(a): Ghost<Self>,
        Ghost(rnd): Ghost<Seq<u8>>,
        Ghost(ids): Ghost<bool>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            took(a, *old(self), c as u64, g0),
            g.q.wf(),
            g.addrs == g0.addrs && g.hshake == g0.hshake,
            !ids ==> g.q.view().h3s.conn.cids.issued_g == g0.q.view().h3s.conn.cids.issued_g,
            ids && g.q.view().h3s.conn.v_phase_spec() is Open
                ==> quic::api_spec::conn_paths::v_short_refused(g0.q.view().h3s.conn, g.q.view().h3s.conn, rand_of(rnd).conn),
            slot_due(a.v@, c as u64, now),
            rnd.len() == RAND_POOL,
            ids == part_fresh(rnd, a.v@.route),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            timeout_step(g0.q.view(), now, rand_of(rnd).conn, g.q.view(), ev@),
            old(b).n() >= x_back(),
        ensures
            final(self).inv(),
            r.0 == Some(c as u64) && r.1@ == c as u64,
            unit_ok(a.v@, Unit::Timer { now, rnd: rand_of(rnd) }, r.2@[0]),
            timer_ran(a.v@, now, r.0, final(self).v@),
            cids_drawn(a.v@.route, final(self).v@.route, rnd, 4),
            ring_grew(a.v@.backlog, final(self).v@.backlog),
            tail_ok(r, final(self).v@),
            unit_served(a.v@, r.1@, r.2@),
            units_frame(a.v@, final(self).v@, Some(r.1@)),
            unit_frame(a.v@, final(self).v@, r.0),
            a.v@.slots[c as u64].q.v_conn_spec().v_updates_spec().len() == 0 ==> forall|k: Seq<u8>| #[trigger]
                find_key(a.v@.route.cids, k) == Some(c as u64) ==> find_key(final(self).v@.route.cids, k) == Some(c as u64),
            quictls::api_spec::qs_ensures::qs_swept(final(self).v@.slots[c as u64].q),
            old(b).n() - final(b).n() <= x_back(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_tail(),
    {
        let ghost v0 = a.v@;
        let ghost cc = c as u64;
        let ghost ks = timer_ks(rnd, ids);
        let ghost rr = rand_of(rnd).conn;
        proof {
            reveal(took);
            super::tail_view::lemma_slots_at(v0);
            lemma_timer_pre::<S>(v0, cc, g.q.view(), now, rnd, ids, ev@);
            lemma_conn_fresh(rnd, v0.route);
        }
        let ghost base0 = SpecServer {
            slots: v0.slots.insert(cc, SpecSlot { q: g.q.view(), mem: g.q.mem_len(), ..v0.slots[cc] }),
            ..v0
        };
        proof {
            assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
            assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
        }
        let r = self.finish(c, g, false, ev, Ghost(a), Ghost(base0), Ghost(ks), Tracked(b));
        proof {
            lemma_conn_fresh(rnd, v0.route);
            lemma_timer_done(v0, r.2@[0], self.v@, cc, now, rnd, ev@);
            super::tail_view::lemma_slots_at(self.v@);
            super::routes::lemma_timer_route::<S>(v0, cc, now, rr, ev@, r.2@);
            reveal(served_calm);
        }
        r
    }

    /// The timer unit on slot `c`, due: its `on_timeout`, which issues IDs (`ids`) once the connection's part of its pool is fresh
    /// (`part_fresh`),
    /// then `finish`.
    #[verifier::spinoff_prover]
    fn timer_unit(&mut self, c: usize, now: u64, rnd: &Pool, ids: bool, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            slot_due(old(self).v@, c as u64, now),
            ids == part_fresh(rnd@, old(self).v@.route),
            old(b).n() >= x_q(QS_EVENTS_CAP as nat) + 2 * x_tm() + x_finish(),
        ensures
            final(self).inv(),
            r.0 == Some(c as u64) && r.1@ == c as u64,
            unit_ok(old(self).v@, Unit::Timer { now, rnd: rand_of(rnd@) }, r.2@[0]),
            timer_ran(old(self).v@, now, r.0, final(self).v@),
            cids_drawn(old(self).v@.route, final(self).v@.route, rnd@, 4),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            tail_ok(r, final(self).v@),
            unit_served(old(self).v@, r.1@, r.2@),
            units_frame(old(self).v@, final(self).v@, Some(r.1@)),
            unit_frame(old(self).v@, final(self).v@, r.0),
            old(self).v@.slots[c as u64].q.v_conn_spec().v_updates_spec().len() == 0 ==> forall|k: Seq<u8>| #[trigger]
                find_key(old(self).v@.route.cids, k) == Some(c as u64) ==> find_key(final(self).v@.route.cids, k) == Some(c as u64),
            quictls::api_spec::qs_ensures::qs_swept(final(self).v@.slots[c as u64].q),
            old(b).n() - final(b).n() <= x_q(QS_EVENTS_CAP as nat) + 2 * x_tm() + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_timer(),
    {
        let ghost v0 = self.v@;
        let ghost a = *self;
        let ghost cc = c as u64;
        proof {
            super::tail_view::lemma_slots_at(v0);
        }
        let tmp = self.take_slot(c, Tracked(b));
        let mut g = match tmp {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(v0.hist));
            },
        };
        let ghost g0 = g;
        proof {
            reveal(took);
        }
        assert(took(a, *self, cc, g0));
        let mut draw = pool_part(rnd, 0);
        let ghost rr = draw;
        let ghost q0 = g.q.view();
        proof {
            lemma_unit_covers(0, v0.size);
            g.q.lemma_wf();
            lemma_q_le(quictls::api::qs_events(q0), QS_EVENTS_CAP as nat, g.q.mem_len());
        }
        let ev = g.q.on_timeout(now, &draw, ids, Tracked(b));
        // the call's randomness is done with (tr-43)
        wipe129(&mut draw);
        assert(draw@ == zeroed(129));
        self.timer_ended(c, now, g, Ghost(g0), ev, Ghost(a), Ghost(rnd@), Ghost(ids), Tracked(b))
    }

    /// A stopping server's step on slot `c`: the client told (`goaway`) if its h3 has started and it is not to be ended,
    /// else the connection ended (`end`); then `finish`, which keeps the slot.
    #[verifier::spinoff_prover]
    fn part_unit(&mut self, c: usize, end: bool, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            old(self).v@.stop,
            old(self).v@.slots.contains_key(c as u64),
            end ==> qs_told(old(self).v@.slots[c as u64].q),
            old(b).n() >= x_q(QS_EVENTS_CAP as nat) + 2 * x_tm() + x_finish(),
        ensures
            final(self).inv(),
            unit_ok(old(self).v@, Unit::Part { c: c as u64, end, now }, r.2@[0]),
            qs_told(r.2@[0].slots[c as u64].q),
            end ==> !conn_open(r.2@[0].slots[c as u64].q),
            r.0 == Some(c as u64) && r.1@ == c as u64,
            tail_ok(r, final(self).v@),
            unit_served(old(self).v@, r.1@, r.2@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            units_frame(old(self).v@, final(self).v@, Some(r.1@)),
            unit_frame(old(self).v@, final(self).v@, r.0),
            old(b).n() - final(b).n() <= x_q(QS_EVENTS_CAP as nat) + 2 * x_tm() + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_unit_part(),
    {
        let ghost v0 = self.v@;
        let ghost a = *self;
        let ghost cc = c as u64;
        let tmp = self.take_slot(c, Tracked(b));
        let mut g = match tmp {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(v0.hist));
            },
        };
        let ghost g0 = g;
        proof {
            g.q.lemma_wf();
        }
        let ev = part_call(&mut g.q, end, now, Tracked(b));
        proof {
            lemma_part_pre::<S>(v0, cc, g.q.view(), end, now);
            g.q.lemma_wf();
        }
        let ghost base0 = slot_left(v0, cc, g.q.view(), g.q.mem_len());
        proof {
            lemma_taken_holed(a, *self, c, g0, g);
        }
        let ghost qe = g.q.view();
        let r = self.finish(c, g, false, ev, Ghost(a), Ghost(base0), Ghost(Seq::empty()), Tracked(b));
        proof {
            assert(r.2@[0].slots[cc].q == qe);
            lemma_part_end(v0, r.2@[0], cc, end, now);
        }
        r
    }

    /// The backlog unit once its pool is drawn fresh (`draw`): the ring's first slot's `pump_backlog`, then `finish`.
    #[verifier::spinoff_prover]
    fn pump_unit(&mut self, now: u64, rnd: &Pool, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            old(self).v@.backlog.len() > 0,
            fresh_pool(rnd@, old(self).v@.route, None),
            old(b).n() >= x_q(3 * quic::conn::B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat) + 2 * x_tm()
                + x_finish(),
        ensures
            final(self).inv(),
            unit_ok(old(self).v@, Unit::Pump { now, rnd: rand_of(rnd@) }, r.2@[0]),
            head_pumped(old(self).v@, now, rand_of(rnd@), r.1@, r.2@[0]),
            r.0 matches Some(c) ==> c == r.1@,
            tail_served(r.1@, r.2@),
            timer_left(old(self).v@, now, r, final(self).v@),
            cids_drawn(old(self).v@.route, final(self).v@.route, rnd@, N_RANGES as int),
            ring_popped(old(self).v@.backlog, final(self).v@.backlog, r.1@),
            pump_less(old(self).v@, final(self).v@, r.1@),
            r.0 is None ==> !final(self).v@.slots.contains_key(r.1@),
            tail_ok(r, final(self).v@),
            unit_served(old(self).v@, r.1@, r.2@),
            units_frame(old(self).v@, final(self).v@, Some(r.1@)),
            unit_frame(old(self).v@, final(self).v@, r.0),
            old(b).n() - final(b).n() <= x_q(3 * quic::conn::B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat)
                + 2 * x_tm() + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_unit_pump(),
    {
        hide(slot_on_paths);
        let ghost v0 = self.v@;
        let ghost a = *self;
        let s = match self.backlog.pop(Tracked(b)) {
            Some(s) => s,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(v0.hist));
            },
        };
        let c = s as usize;
        let ghost cc = c as u64;
        proof {
            assert(v0.backlog[0] == cc);
            assert(v0.slots.contains_key(cc));
        }
        let tmp = self.take_slot(c, Tracked(b));
        let mut g = match tmp {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(v0.hist));
            },
        };
        let ghost g0 = g;
        proof {
            lemma_unit_covers(0, v0.size);
        }
        let (ev, Ghost(prog)) = pump_call(&mut g.q, now, rnd, Tracked(b));
        let ghost q1 = g.q.view();
        proof { lemma_wf_fit::<S>(g.q); }
        proof {
            lemma_pump_pre::<S>(v0, cc, q1, g.q.mem_len(), now, rnd@, ev@, prog);
            lemma_popped_holed(a, *self, c, g0, g);
        }
        let ghost base0 = slot_left(v0, cc, q1, g.q.mem_len());
        let ghost ks = rand_ranges(rand_of(rnd@));
        let r = self.finish(c, g, true, ev, Ghost(a), Ghost(base0), Ghost(ks), Tracked(b));
        proof {
            lemma_pump_done(v0, r.2@[0], self.v@, cc, now, rnd@, ev@, prog);
        }
        r
    }
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> Units<'a> for UnitsG<'a, S, R> {
    open spec fn view(&self) -> SpecServer {
        self.v@
    }

    open spec fn wf(&self) -> bool {
        self.inv()
    }

    open spec fn mem_len(&self) -> nat {
        slots_mem(self.v@.slots) + self.tables_mem_spec()
    }

    open spec fn hist(&self) -> Seq<Ev> {
        self.v@.hist
    }

    open spec fn size(&self) -> nat {
        self.v@.size
    }

    open spec fn tables_mem(&self) -> nat {
        self.tables_mem_spec()
    }

    open spec fn capped() -> bool {
        calls_capped::<S, R>()
    }

    proof fn lemma_capped() {
        S::lemma_capped();
        R::lemma_capped();
        <RetryKey as quic::api::p10a::AdmissionApi>::lemma_capped();
    }

    proof fn lemma_wf(&self) {
        self.backlog.lemma_unique();
        self.route.lemma_wf();
        self.tp.lemma_mem();
        crate::cost::lemma_mem_sum(self.v@, 0);
        super::owners::lemma_held_mem(self.owners, self.slots@);
        assert(self.slots@.len() == MAX_CONNS);
        crate::cost::theorem_mem_shipped(self.v@, self.tables_mem_spec());
        reveal(own_tp_ok);
        self.backlog.lemma_unique();
        reveal(slots_sound);
        assert forall|c: ConnId| #[trigger] self.v@.slots.contains_key(c) implies slot_sound(self.v@.slots[c].q) by {
            assert(slot_ok(self.slots@[c as int]->Some_0, self.v@.slots[c]));
            self.slots@[c as int]->Some_0.q.lemma_wf();
            reveal(slot_sound);
        }
        self.lemma_slots_inv();
        super::tail_view::lemma_slots_at(self.v@);
        super::routes::lemma_ids_own::<S>(self.v@);
    }

    open spec fn laid() -> bool {
        vstd::layout::size_of::<Option<SlotG<S>>>() <= SLOT_BYTES && loader::load::boot_mem::sized()
    }

    fn lays() -> (r: bool) {
        core::mem::size_of::<Option<SlotG<S>>>() <= SLOT_BYTES && loader::load::boot_mem::sizes_ok()
    }

    fn boot(
        args: &[Vec<u8>],
        cert: &[u8],
        key: &[u8],
        sip: &[u8; 16],
        rkey: &[u8; 32],
        skey: &[u8; 16],
        cfg: &'a mut Option<ServerConfig>,
        Tracked(lv): Tracked<&mut Live>,
    ) -> (r: Result<Self, LoadErr>) {
        let Tracked(mut lb) = mint(Ghost(c_load(args@.map_values(|v: Vec<u8>| v@), files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@))));
        let (res, _) = load(args, cert, key, Tracked(&mut lb), Tracked(lv));
        let l = match res {
            Ok(l) => l,
            Err(e) => {
                return Err(e);
            },
        };
        let ghost chains = l.cfg@;
        *cfg = Some(l.cfg);
        let cr: &'a Option<ServerConfig> = cfg;
        let c: &'a ServerConfig = match cr {
            Some(c) => c,
            None => {
                proof {
                    assert(false);
                }
                return Err(LoadErr::Usage);
            },
        };
        let tp = local_tp();
        let Tracked(mut bb) = mint(Ghost(quic::api::cost::x_route_op(0) + MAX_CONNS as nat + quic::route::owners::c_new()));
        let route = R::new(sip, Tracked(&mut bb));
        // at its full length from the start: no push moves the table
        let mut slots: Vec<Option<SlotG<S>>> = room(MAX_CONNS, Ghost(SLOT_BYTES as nat), Tracked(lv));
        let mut free = IdRing::new(MAX_CONNS, Tracked(lv));
        let mut i: usize = 0;
        let ghost lv1 = *lv;
        while i < MAX_CONNS
            invariant
                *lv == lv1,
                i <= MAX_CONNS,
                slots@.len() == i,
                bb.n() >= MAX_CONNS - i + quic::route::owners::c_new(),
                forall|j: int| 0 <= j < i ==> (#[trigger] slots@[j]) is None,
                free.wf(),
                free.cap() == MAX_CONNS,
                free.items() == Seq::new(i as nat, |k: int| k as u32),
            decreases MAX_CONNS - i,
        {
            slots.push(None);
            proof {
                assert(!free.items().contains(i as u32));
            }
            free.push(i as u32, Tracked(&mut bb));
            proof {
                assert(free.items() =~= Seq::new((i + 1) as nat, |k: int| k as u32));
            }
            i += 1;
        }
        // the owners' set, all its room at once
        let owners = Some(quic::route::owners::new(Tracked(&mut bb)));
        let spec_cfg = Ghost(SpecConfig { chains, params: tp, tp: Seq::empty(), retry_key: rkey@, reset_key: skey@ });
        let ghost v = SpecServer {
            cfg: spec_cfg@,
            slots: Map::empty(),
            route: route.view(),
            timers: Map::empty(),
            backlog: Seq::empty(),
            last_now: 0,
            hist: seq![Ev::Start { cfg: spec_cfg@ }],
            size: 0,
            stop: false,
        };
        let u = UnitsG {
            cfg: c,
            tp,
            slots,
            free,
            route,
            timers: TimerIndex::new(MAX_CONNS, Tracked(lv)),
            backlog: IdRing::new(MAX_CONNS, Tracked(lv)),
            owners,
            hs: 0,
            handler: StaticHandler,
            adm: RetryKey::new(rkey),
            rst: ResetKey::new(skey),
            names: l.names,
            stop: false,
            v: Ghost(v),
        };
        proof {
            assert(v.slots.dom() =~= Set::<ConnId>::empty());
            assert(handshakes(v) =~= Set::<ConnId>::empty());
            assert(u.backlog.items() =~= Seq::<u32>::empty());
            assert(ring_view(u.backlog.items()) =~= Seq::<ConnId>::empty());
            assert forall|d: ConnId| d < MAX_CONNS implies (#[trigger] u.free.items().contains(d as u32)
                <==> !v.slots.contains_key(d)) by {
                assert(u.free.items()[d as int] == d as u32);
            }
            assert(u.slots_ok(None));
            assert(u.free_ok());
            assert(u.tables_ok());
            super::owners::lemma_owners_new::<S>(u.owners->0, u.slots@);
            reveal(super::owners::held_ok);
            reveal(slots_inv);
            assert(u.view_ok());
            lemma_routes_boot::<S>(v.route);
        }
        Ok(u)
    }

    fn record(&mut self, e: Ghost<Ev>) {
        proof {
            self.lemma_wf();
        }
        let ghost v0 = self.v@;
        let ghost now = match e@ {
            Ev::Clock { now, .. } => now,
            _ => v0.last_now,
        };
        self.v = Ghost(SpecServer { hist: v0.hist.push(e@), last_now: now, ..v0 });
        proof {
            assert(self.slots_ok(None));
        }
    }

    fn stop(&mut self) {
        let ghost v0 = self.v@;
        self.stop = true;
        self.v = Ghost(SpecServer { hist: v0.hist.push(Ev::Stop), stop: true, ..v0 });
        proof {
            assert(self.slots_ok(None));
        }
    }

    fn stopping(&self) -> (r: bool) {
        self.stop
    }

    fn holds(&self, c: ConnId) -> (r: bool) {
        (c as usize) < self.slots.len() && self.slots[c as usize].is_some()
    }

    fn is_empty(&self) -> (r: bool) {
        proof {
            let d = self.v@.slots.dom();
            if d.len() == 0 {
                assert(d =~= Set::<ConnId>::empty());
            }
        }
        self.free.count() == MAX_CONNS
    }

    fn part(&mut self, c: ConnId, end: bool, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut) {
        proof {
            lemma_unit_covers(0, self.v@.size);
        }
        self.part_unit(c as usize, end, now, Tracked(b))
    }

    fn on_datagram<I: Io>(
        &mut self,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (UnitOut, Option<(usize, usize)>)) {
        self.datagram(d, from, now, rnd, io, Tracked(b))
    }

    fn on_told(&mut self, c: usize, path: usize, d: &[u8], from: Addr, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut) {
        proof {
            lemma_unit_covers(d@.len() as nat, self.v@.size);
            self.route.lemma_wf();
        }
        let r = self.told(c, path, d, from, now, Tracked(b));
        proof {
            crate::told_token::lemma_tail_keeps_silent(c as u64, r.2@);
        }
        r
    }

    fn on_timer(&mut self, at: ConnId, now: u64, rnd: &mut Pool, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut) {
        let ghost v0 = self.v@;
        proof {
            lemma_unit_covers(0, v0.size);
            self.route.lemma_wf();
        }
        let none: Option<Vec<u8>> = None;
        // with no fresh IDs to give, the timer is served all the same and issues none
        draw(rnd, &self.route, &none, Tracked(b));
        // it takes the first part's four alone, which may be fresh though the draw ran out of spares (`on_timer_of`)
        let ids = part_new(rnd, &self.route, Tracked(b));
        let c = if self.due(at, now) {
            at as usize
        } else {
            self.timer_slot(now)
        };
        self.timer_unit(c, now, rnd, ids, Tracked(b))
    }

    fn on_timer_of(&mut self, c: ConnId, now: u64, rnd: &Pool, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut) {
        proof {
            lemma_unit_covers(0, self.v@.size);
            assert(self.v@.slots.contains_key(c));
            self.route.lemma_wf();
        }
        let ids = part_new(rnd, &self.route, Tracked(b));
        self.timer_unit(c as usize, now, rnd, ids, Tracked(b))
    }

    fn aim(&self, d: Option<&[u8]>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<ConnId>) {
        proof {
            self.route.lemma_wf();
            lemma_route_size(self.route.view());
            assert(x_rt() + 1 <= x_spare()) by {
                lemma_envelope_values();
            }
        }
        match d {
            Some(x) => match self.route.lookup(x, Tracked(b)) {
                quic::route::Route::Existing(c) => if c < MAX_CONNS as u64 && self.slots[c as usize].is_some() {
                    proof {
                        assert(self.slots@[c as int] is Some);
                        assert(self.v@.slots.contains_key(c));
                    }
                    Some(c)
                } else {
                    None
                },
                _ => None,
            },
            None => match self.backlog.front(Tracked(b)) {
                Some(s) => {
                    proof {
                        assert(self.v@.backlog[0] == s as u64);
                        assert(self.v@.slots.contains_key(s as u64));
                    }
                    Some(s as u64)
                },
                None => None,
            },
        }
    }

    fn due(&self, c: ConnId, now: u64) -> (r: bool) {
        c < MAX_CONNS as u64 && self.timers.due(c as u32, now)
    }

    fn pump(&mut self, now: u64, rnd: &mut Pool, Tracked(b): Tracked<&mut Budget>) -> (res: (UnitOut, bool)) {
        let ghost v0 = self.v@;
        let ghost p0 = rnd@;
        proof {
            lemma_unit_covers(0, v0.size);
            self.route.lemma_wf();
        }
        let none: Option<Vec<u8>> = None;
        if !draw(rnd, &self.route, &none, Tracked(b)) {
            proof {
                assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
            }
            let r = self.no_slot(Ghost(v0.hist));
            proof {
                assert(r.2@[0] == v0);
                assert(starved(p0, v0.route, None));
                assert(dgram_end(v0, now, r, self.v@, rnd@));
                assert(admitted_ok(v0, v0));
                assert(unit_ok(v0, Unit::Deferred { pool: p0 }, r.2@[0]));
            }
            return (r, false);
        }
        (self.pump_unit(now, rnd, Tracked(b)), true)
    }

    fn drain(&mut self, slot: ConnId, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<Seq<SpecServer>>) {
        self.drain_unit(slot, Tracked(b))
    }

    fn transmit<I: Io>(&mut self, slot: ConnId, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<SpecServer>) {
        self.transmit_unit(slot, now, io, Tracked(b))
    }

    fn deadline(&self) -> (r: Option<u64>) {
        match self.timers.earliest() {
            None => {
                proof {
                    assert forall|c: ConnId| !(#[trigger] self.v@.timers.contains_key(c)) by {
                        if self.v@.timers.contains_key(c) {
                            assert(self.timers.view().contains_key(c as u32));
                        }
                    }
                }
                None
            },
            Some((d, s)) => {
                proof {
                    assert(self.v@.timers.contains_key(s as u64));
                    assert(self.v@.timers[s as u64] == d);
                    assert forall|c: ConnId| #[trigger] self.v@.timers.contains_key(c) implies d <= self.v@.timers[c] by {
                        assert(self.timers.view().contains_key(c as u32));
                        assert(kle((d, s), (self.timers.view()[c as u32], c as u32)));
                    }
                }
                Some(d)
            },
        }
    }

    fn has_backlog(&self) -> (r: bool) {
        !self.backlog.is_empty()
    }
}

} // verus!
