//! The datagram unit (T1, T6; UNITS-2): the route over the table as it was decides the branch (`dispatch_ok`):
//! delivered to its connection on its path (a new one recorded, or dropped when every path holds another address,
//! aud-s6), a client Initial by its admission (`initial_ok`: a new connection, a Retry or a close sent, or nothing), a Version
//! Negotiation answer sent, a reset candidate handed to its connection, or a Stateless Reset sent
//! or nothing (`unmatched_ok`).
use vstd::array::array_as_slice;
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

use super::costs::*;
use super::owners::first_owner;
#[cfg(verus_keep_ghost)]
use super::owners::{key_words, lemma_key_inj, takes_key};
use super::events::*;
use super::impl_units::*;
#[cfg(verus_keep_ghost)]
use crate::fair::ring_grew;
use super::needs::*;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use super::qsg_needs::lemma_qsg_paths;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crate::slot_paths::*;
use super::state::*;
#[cfg(verus_keep_ghost)]
use crate::io::rand_of;
use crate::io::{Io, Pool, RAND_POOL};
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::wake::ready;
use crate::theorem::*;
use crate::refusal::refusal;
#[cfg(verus_keep_ghost)]
use crate::refusal::rfc_refusal;
#[cfg(verus_keep_ghost)]
use quic::refusal::refusal_code;
#[cfg(verus_keep_ghost)]
use crate::refusal::x_refusal;
use crate::units::*;
use super::draw::*;
#[allow(unused_imports)]
use super::routes::*;
#[cfg(verus_keep_ghost)]
use super::tail_view::{lemma_slot_at, lemma_slots_at};
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use quic::admission::{initial_parts, retry_params, InitialParts};
use quic::admission::RetryKey;
use quic::api::p10a::AdmissionApi;
use quic::api_spec::p10a::{Admission, Token};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, token_check, token_view, tp_for};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{retry_stamp, retry_token, retry_ttl_us, rfc_retry_packet};
use quic::h3s_event::AppEvent;
use quic::api::route::RouteApi;
use quic::route::table::past_token;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::conn::RAND_LEN;
use quic::path::MAX_PATHS;
#[cfg(verus_keep_ghost)]
use quic::route::SpecTable;
#[cfg(verus_keep_ghost)]
use quic::route::find_key;
#[cfg(verus_keep_ghost)]
use quic::route::rfc_past_token;
use quic::codes::MIN_SHORT_PACKET;
use quic::route::{ConnId, Route, MAX_CONNS};
use quic::tp::TransportParams;
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]
use quictls::api::qs_rand;

#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{accepted_ok, receive_step};
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

#[cfg(verus_keep_ghost)]
use crate::wire::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::io::kept;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::*;

verus! {

/// Step `i` of a loop of `n`, each of `k` ticks, stays within its total.
proof fn lemma_step_within(i: nat, n: nat, k: nat)
    requires
        i < n,
    ensures
        i * k + k == (i + 1) * k,
        (i + 1) * k <= n * k,
{
    assert(i * k + k == (i + 1) * k) by (nonlinear_arith);
    assert((i + 1) * k <= n * k) by (nonlinear_arith)
        requires
            i < n,
    ;
}

/// The table's `Reset` is for a datagram long enough to end in a token.
proof fn lemma_route_reset(t: SpecTable, d: Seq<u8>, c: ConnId)
    requires
        route_spec(t, d) == quic::route::SpecRoute::Reset(c),
    ensures
        d.len() >= 21,
{
    reveal_with_fuel(quic::route::rfc_route, 1);
}

/// A Version Negotiation's bytes and a reset fit in the datagram's share.
proof fn lemma_m_vn_room(d: nat)
    ensures
        quic::api_spec::mem_ask::m_vn() + m_receive(d) + m_tail() <= m_datagram(d),
{
    quictls::api_spec::mem_ask::lemma_m_values();
    crate::mem_ask::lemma_m_told_room(d);
    reveal(m_told_all);
    reveal(m_silent_sweep);
}

/// Where a datagram goes by its token: to the table's connection where that one takes it, else to the first that does, and with none past the token.
proof fn lemma_route_taken(v: SpecServer, d: Seq<u8>, from: Addr, c: ConnId)
    requires
        route_spec(v.route, d) == quic::route::SpecRoute::Reset(c),
        takes_token(v.slots[c], d, from),
    ensures
        shell_route(v, d, from) == quic::route::SpecRoute::Reset(c),
{
}

/// The datagram names no connection ID of ours, and the table's connection, if it has one for its end, does not take it.
pub open spec fn not_named(v: SpecServer, d: Seq<u8>, from: Addr) -> bool {
    match route_spec(v.route, d) {
        quic::route::SpecRoute::Existing(_) => false,
        quic::route::SpecRoute::Reset(c) => v.slots.contains_key(c) && !takes_token(v.slots[c], d, from),
        _ => true,
    }
}

proof fn lemma_route_owner(v: SpecServer, d: Seq<u8>, from: Addr, j: ConnId)
    requires
        not_named(v, d, from),
        d.len() >= MIN_SHORT_PACKET,
        first_taker(v, d, from, j),
    ensures
        shell_route(v, d, from) == quic::route::SpecRoute::Reset(j),
{
    lemma_first_taker(v, d, from, j);
    reveal(crate::theorem::token_owner);
}

proof fn lemma_owner_is(v: SpecServer, d: Seq<u8>, from: Addr, j: ConnId)
    requires
        first_taker(v, d, from, j),
    ensures
        token_owner(v, d, from) == Some(j),
{
    reveal(crate::theorem::token_owner);
    let t = choose|t: ConnId| first_taker(v, d, from, t);
    assert(!(j < t) && !(t < j));
}

proof fn lemma_route_past(v: SpecServer, d: Seq<u8>, from: Addr)
    requires
        not_named(v, d, from),
        d.len() >= MIN_SHORT_PACKET ==> forall|j: ConnId| !#[trigger] taker(v, d, from, j),
    ensures
        shell_route(v, d, from) == rfc_past_token(d),
{
    reveal(crate::theorem::token_owner);
}

/// The slot the lookup found is the one `shell_route` chooses.
proof fn lemma_first_taker(v: SpecServer, d: Seq<u8>, from: Addr, j: ConnId)
    requires
        first_taker(v, d, from, j),
    ensures
        (choose|i: ConnId| first_taker(v, d, from, i)) == j,
{
    let i = choose|i: ConnId| first_taker(v, d, from, i);
    if i < j {
        assert(taker(v, d, from, i));
    }
    if j < i {
        assert(taker(v, d, from, j));
    }
}

/// The owners' set holds the key of `d`'s token at `from` for slot `c` exactly where that slot takes it.
proof fn lemma_key_takes<'a, S: QsNeeds<'a>>(g: SlotG<S>, s: SpecSlot, c: u64, d: Seq<u8>, from: Addr)
    requires
        slot_ok(g, s),
        d.len() >= 16,
    ensures
        takes_key(g, c, key_words(from, d.subrange(d.len() - 16, d.len() as int), c)) == takes_token(s, d, from),
{
    reveal(takes_token);
    let tail = d.subrange(d.len() - 16, d.len() as int);
    let k = key_words(from, tail, c);
    assert(g.q.view() == s.q);
    if takes_key(g, c, k) {
        let (p, t) = choose|p: PathId, t: Seq<u8>|
            p < MAX_PATHS && g.addrs@[p as int] is Some && t.len() == 16 && #[trigger] g.q.view().h3s.conn.v_reset_matches_on(t, p)
                && k == #[trigger] key_words(g.addrs@[p as int]->0, t, c);
        lemma_key_inj(from, tail, c, g.addrs@[p as int]->0, t, c);
        assert(s.addrs.contains_key(p));
    }
    if takes_token(s, d, from) {
        let p = choose|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from && s.q.h3s.conn.v_reset_matches_on(tail, p);
        assert(g.addrs@[p as int] == Some(from));
        assert(g.q.view().h3s.conn.v_reset_matches_on(tail, p));
        assert(k == key_words(g.addrs@[p as int]->0, tail, c));
    }
}

/// No path for `from`: it is not at the connection's own address, or every path holds another address.
proof fn lemma_full(a: [Option<Addr>; MAX_PATHS], s: SpecSlot, from: Addr)
    requires
        addrs_ok(a, s.addrs),
        path_astray(a, from) || forall|p: int| 0 <= p < MAX_PATHS ==> #[trigger] a@[p] is Some && a@[p] != Some(from),
    ensures
        shut_out(s, from),
{
    if path_astray(a, from) {
        assert(s.addrs.contains_key(0) <==> a@[0] is Some);
        assert(a@[0] == Some(s.addrs[0]));
        return;
    }
    assert forall|p: PathId| p < MAX_PATHS implies #[trigger] s.addrs.contains_key(p) && s.addrs[p] != from by {
        assert(a@[p as int] is Some);
        assert(s.addrs.contains_key(p));
        assert(a@[p as int] == Some(s.addrs[p]));
    }
}

/// What `unmatched` ticks: `quic::stateless::ResetKey::answer`'s work, and its bytes sent.
pub const X_RESET: u64 = 0x800;

/// `past_token`'s work: the header's classification and the Version Negotiation answer's charge.
pub const PAST_TOKEN: u64 = 16 + 2048;

/// The reset key is in no CID range of the random input (N9).
proof fn lemma_keyed_ranges(r: SpecRand, key: Seq<u8>)
    requires
        r.conn.len() == RAND_LEN,
        key.len() == 16,
    ensures
        rand_ranges(rand_keyed(r, key)) == rand_ranges(r),
{
    let k = rand_keyed(r, key);
    assert forall|m: int| 0 <= m < 4 implies part_ranges(k.conn)[m] == part_ranges(r.conn)[m] by {
        assert(k.conn.subrange(24 * m, 24 * m + 8) =~= r.conn.subrange(24 * m, 24 * m + 8));
    }
    assert(part_ranges(k.conn) =~= part_ranges(r.conn));
}

/// `finish`'s premise on the keys a new connection may route by: the pool's ranges and the client's own DCID (N9, N11).
proof fn lemma_new_pre<'a, S: QsNeeds<'a>>(
    v0: SpecServer,
    c: ConnId,
    q: quictls::api_spec::qs_view::SpecQuicServer,
    d: Seq<u8>,
    now: u64,
    pool: Seq<u8>,
    tp: quic::tp::TransportParams,
    ev: Seq<AppEvent>,
)
    requires
        routes_ok::<S>(v0.slots, v0.route),
        !v0.slots.contains_key(c),
        v0.slots.dom().finite(),
        v0.slots.dom().len() < MAX_CONNS,
        fresh_initial(d, v0.route),
        accepted_ok(d, 0, now, rand_keyed(rand_of(pool), v0.cfg.reset_key), tp, Some(q), ev),
        v0.cfg.reset_key.len() == 16,
        pool.len() == RAND_POOL,
        fresh_pool(pool, v0.route, draw_od(v0.route, d)),
    ensures
        tail_pre::<S>(v0.route, c, q, rand_ranges(rand_of(pool)).push(initial_od(d)->Some_0)),
{
    let od0 = initial_od(d)->Some_0;
    let ks = rand_ranges(rand_of(pool)).push(od0);
    let rk = rand_keyed(rand_of(pool), v0.cfg.reset_key);
    lemma_keyed_ranges(rand_of(pool), v0.cfg.reset_key);
    lemma_room::<S>(v0, c);
    assert(!quic::route::member(v0.route.conns, c)) by {
        reveal(routes_ok);
    }
    S::lemma_issues(arbitrary(), q, d, 0, now, rk, arbitrary(), ev, arbitrary(), tp, arbitrary(), arbitrary());
    S::lemma_routed(arbitrary(), q, arbitrary(), d, 0, now, rk, arbitrary(), ev, arbitrary(), tp, arbitrary(),
        arbitrary());
    lemma_od_fresh(d, v0.route);
    lemma_ks_pool(pool, v0.route, initial_od(d), rand_ranges(rand_of(pool)));
    lemma_ks_push(v0.route, rand_ranges(rand_of(pool)), od0);
    lemma_pre_new::<S>(v0, c, q, ks);
}

/// The last 16 bytes of `d` (a reset candidate's token, RFC 9000 §10.3.1).
fn last16(d: &[u8]) -> (r: [u8; 16])
    requires
        d@.len() >= 16,
    ensures
        r@ == d@.subrange(d@.len() - 16, d@.len() as int),
{
    let n = d.len();
    let mut r = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            n == d@.len(),
            n >= 16,
            forall|j: int| 0 <= j < i ==> r@[j] == d@[n - 16 + j],
        decreases 16 - i,
    {
        r[i] = d[n - 16 + i];
        i += 1;
    }
    assert(r@ =~= d@.subrange(d@.len() - 16, d@.len() as int));
    r
}

/// The transport parameters `tp`, or `d` when there are none.
pub open spec fn tp_or(tp: Option<TransportParams>, d: TransportParams) -> TransportParams {
    match tp {
        Some(t) => t,
        None => d,
    }
}

/// `open`'s calls: the draw, `accept` on the datagram, and `finish`.
pub open spec fn x_open(d: nat) -> nat {
    x_q(d + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + quictls::api::mem_qs() + x_draw() + x_finish()
}

/// The token check and the admission for client Initial `d` (`initial_adm`, `token_of`).
fn gate<'a, S: QsNeeds<'a>, R: RouteApi>(
    u: &UnitsG<'a, S, R>,
    p: &InitialParts,
    Ghost(d): Ghost<Seq<u8>>,
    from: &Addr,
    now: u64,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Admission, Token<Vec<u8>>))
    requires
        u.inv(),
        d.len() <= MAX_RECV,
        p.token@.len() <= d.len(),
        initial_of(d) == Some((p.dcid@, p.scid@, p.token@)),
        old(b).n() >= x_adm(d.len()),
    ensures
        r.0 == initial_adm(u.v@, d, *from, now),
        token_view(r.1) == token_of(u.v@, d, *from, now),
        old(b).n() - final(b).n() <= quic::api::cost::x_conn(d.len() + 19),
        RetryKey::capped() ==> final(b).asked() <= old(b).asked() + m_decide(),
{
    hide(token_check);
    let ghost v0 = u.v@;
    proof {
        quic::api::cost::lemma_conn_cost_values();
    }
    let live = MAX_CONNS - u.free.count();
    let (tok, addr) = (p.token.as_slice(), from.b.as_slice());
    proof {
        assert(live == v0.slots.dom().len());
        assert(addr@ == from.b@);
        u.adm.lemma_wf();  // the key is its 32 bytes
    }
    u.adm.decide(u.hs as u64, live as u64, MAX_CONNS as u64, tok, addr, now, Tracked(b))
}

/// The free list `f0` less its head `c`: exactly the slots neither taken nor `c`.
proof fn lemma_free_pop(f0: Seq<u32>, taken: Set<ConnId>, c: ConnId)
    requires
        f0.len() > 0,
        c < MAX_CONNS,
        f0[0] == c as u32,
        forall|i: int, j: int| 0 <= i < j < f0.len() ==> f0[i] != f0[j],
        forall|d: ConnId| d < MAX_CONNS ==> (#[trigger] f0.contains(d as u32) <==> !taken.contains(d)),
    ensures
        forall|d: ConnId|
            d < MAX_CONNS ==> (#[trigger] f0.drop_first().contains(d as u32) <==> !(taken.contains(d) || d == c)),
{
    let f1 = f0.drop_first();
    assert forall|d: ConnId| d < MAX_CONNS implies (#[trigger] f1.contains(d as u32) <==> !(taken.contains(d) || d
        == c)) by {
        if f1.contains(d as u32) {
            let k = choose|k: int| 0 <= k < f1.len() && f1[k] == d as u32;
            assert(f0[k + 1] == d as u32);
            assert(f0.contains(d as u32));
            assert(f0[0] != f0[k + 1]);
        }
        if !(taken.contains(d) || d == c) {
            assert(f0.contains(d as u32));
            let k = choose|k: int| 0 <= k < f0.len() && f0[k] == d as u32;
            assert(k != 0);
            assert(f1[k - 1] == d as u32);
        }
    }
}

/// A client Initial's budget holds its header's parse (`c_header`) besides its `accept` and the shell's own
/// operations: the room for events and the pump.
proof fn lemma_dcid_room(d: nat)
    requires
        d <= MAX_RECV,
    ensures
        quictls::api::x_qs_bytes(d, 0) + SHELL_OPS + quic::header::c_header(d) <= x_q(d + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat),
{
    let a = quictls::api::c_qs_byte();
    let k = QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat;
    quictls::api::lemma_qs_cost_values();
    lemma_q_le(d, d + 1, 0);
    assert(a * (d + 2) + d + 24 <= a * (d + k + 1)) by (nonlinear_arith)
        requires
            a >= d + 24,
            k >= 2,
    ;
}

/// `UnitsG::deliver`'s record of the address: held iff the path is the connection's (`on`).
proof fn lemma_recorded(a0: [Option<Addr>; MAX_PATHS], a1: [Option<Addr>; MAX_PATHS], s0: SpecSlot, sl: SpecSlot, from: Addr, p: int, on: bool)
    requires
        addrs_ok(a0, s0.addrs),
        slot_on_paths(s0),
        0 <= p < MAX_PATHS,
        path_free(a0, from, p),
        on == quic::api_spec::conn_paths::conn_paths(sl.q.v_conn_spec()).contains(p as u64),
        a1@ == if on {
            a0@.update(p, Some(from))
        } else {
            a0@
        },
        sl.addrs == if on {
            s0.addrs.insert(p as u64, from)
        } else {
            s0.addrs
        },
        quic::api_spec::conn_paths::conn_paths_within(s0.q.v_conn_spec(), sl.q.v_conn_spec(), p as u64),
        quictls::api_spec::qs_view::stash_on_path(sl.q),
    ensures
        addrs_ok(a1, sl.addrs),
        path_of(s0, from, p as u64, sl),
        slot_on_paths(sl),
{
    let x = p as u64;
    assert(s0.addrs.contains_key(x) <==> a0@[p] is Some);
    assert(!elsewhere(s0, from)) by {
        assert(s0.addrs.contains_key(0) ==> a0@[0] == Some(s0.addrs[0]));
    }
    if !s0.addrs.contains_key(x) {
        assert forall|q: PathId| #[trigger] s0.addrs.contains_key(q) implies s0.addrs[q] != from by {
            assert(a0@[q as int] == Some(s0.addrs[q]));
        }
    }
    lemma_slot_taken(s0, from, x, sl);
}

/// `UnitsG::deliver`'s record of the address `from` after `receive` on path `p`: held once the path is the connection's, for a
/// packet that opened came on it (docs/rca/2026-12-24-slot-before-open.md). The slot's view as it is then.
fn record<'a, S: QsNeeds<'a>>(g: &mut SlotG<S>, p: usize, from: Addr, Ghost(s0): Ghost<SpecSlot>, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<SpecSlot>)
    requires
        old(g).q.wf(),
        addrs_ok(old(g).addrs, s0.addrs),
        slot_on_paths(s0),
        p < MAX_PATHS,
        path_free(old(g).addrs, from, p as int),
        quic::api_spec::conn_paths::conn_paths_within(s0.q.v_conn_spec(), old(g).q.view().v_conn_spec(), p as u64),
        quictls::api_spec::qs_view::stash_on_path(old(g).q.view()),
        old(b).n() >= x_q(0),
    ensures
        final(g).q == old(g).q,
        final(g).hshake == old(g).hshake,
        addrs_ok(final(g).addrs, r@.addrs),
        r@.q == old(g).q.view(),
        r@.mem == old(g).q.mem_len(),
        r@.started == s0.started,
        path_of(s0, from, p as u64, r@),
        slot_on_paths(r@),
        old(b).n() - final(b).n() <= x_q(0),
        final(b).asked() <= old(b).asked(),
{
    proof {
        g.q.lemma_wf();
        lemma_q_le(0, 0, g.q.mem_len());
    }
    let ghost a0 = g.addrs;
    let on = g.q.has_path(p as u64, Tracked(b));
    if on {
        g.addrs[p] = Some(from);
    }
    let ghost sl = SpecSlot {
        q: g.q.view(),
        mem: g.q.mem_len(),
        addrs: if on {
            s0.addrs.insert(p as u64, from)
        } else {
            s0.addrs
        },
        started: s0.started,
    };
    proof {
        lemma_recorded(a0, g.addrs, s0, sl, from, p as int, on);
    }
    Ghost(sl)
}

/// The connection IDs that a datagram received with pool `rnd` may add to the table `t`: `rnd`'s if they are fresh, else none.
pub open spec fn dgram_ids(rnd: Seq<u8>, t: SpecTable) -> Seq<Seq<u8>> {
    if fresh_pool(rnd, t, None) {
        rand_ranges(rand_of(rnd))
    } else {
        Seq::empty()
    }
}

/// `UnitsG::deliver` after `receive`: the slot's CIDs are the pool's, and its paths are as `record` takes them.
proof fn lemma_receive_pre<'a, S: QsNeeds<'a>>(v0: SpecServer, c: ConnId, q: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rnd: Seq<u8>, ev: Seq<AppEvent>,
    from: Addr, spare: bool)
    requires
        spared(v0, d, from, spare),
        !spare ==> quictls::api_spec::qs_step::stash_kept(v0.slots[c].q, d, path, now, rand_of(rnd), q, ev),
        spare ==> q.stash is None,
        units_inv(v0),
        routes_ok::<S>(v0.slots, v0.route),
        v0.slots.contains_key(c),
        rnd.len() == RAND_POOL,
        fresh_pool(rnd, v0.route, None) || own_ranges(rnd, quictls::drawn::draws_of(v0.slots[c].q)),
        // what was kept for its keys may still be kept
        quictls::api_spec::qs_view::stash_on_path(v0.slots[c].q),
        receive_step(v0.slots[c].q, d, path, now, rand_of(rnd), q, ev),
    ensures
        slot_from(v0.cfg.reset_key, SpecSlot { q, ..v0.slots[c] }),
        quic::api_spec::conn_paths::conn_paths_within(v0.slots[c].q.v_conn_spec(), q.v_conn_spec(), path),
        quictls::api_spec::qs_view::stash_on_path(q),
        tail_pre::<S>(v0.route, c, q, dgram_ids(rnd, v0.route)),
        crate::theorem::kept_unless_told(v0, c, d, from, path, now, rand_of(rnd), q, ev),
{
    lemma_kept_as_told(v0, c, d, from, path, now, rand_of(rnd), q, ev, spare);
    let q0 = v0.slots[c].q;
    let ks = dgram_ids(rnd, v0.route);
    quictls::api::lemma_accept_kept(q0, q);
    lemma_slot_at(v0, c, q);
    lemma_qsg_paths(q0, q, path);
    S::lemma_routed(q0, q, arbitrary(), d, path, now, rand_of(rnd), arbitrary(), ev, arbitrary(), arbitrary(), arbitrary(),
        arbitrary());
    S::lemma_issues(q0, q, d, path, now, rand_of(rnd), arbitrary(), ev, arbitrary(), arbitrary(), arbitrary(), arbitrary());
    if fresh_pool(rnd, v0.route, None) {
        lemma_ks_pool(rnd, v0.route, None, ks);
    } else {
        crate::drawn::lemma_own_rand(rnd, q0);
    }
    lemma_pre_slot::<S>(v0, c, q, ks);
}

/// `holed`, for slot `c` taken out of `a`, its connection and addresses moved to `sl`, and the datagram's receipt recorded.
#[verifier::spinoff_prover]
proof fn lemma_dgram_holed<'a, S: QsNeeds<'a>, R: RouteApi>(
    a: UnitsG<'a, S, R>, z: UnitsG<'a, S, R>, c: usize, g: SlotG<S>, sl: SpecSlot, base0: SpecServer, recv: Seq<Ev>,
)
    requires
        a.inv(),
        c < MAX_CONNS,
        a.v@.slots.contains_key(c as u64),
        a.slots@[c as int] matches Some(g0) && g.hshake == g0.hshake,
        z.slots@ == a.slots@.update(c as int, None),
        z == (UnitsG { slots: z.slots, owners: z.owners, ..a }),
        super::owners::held_ok(z.owners, z.slots@),
        g.q.wf(),
        sl.q == g.q.view(),
        addrs_ok(g.addrs, sl.addrs),
        slot_on_paths(sl),
        slot_from(a.v@.cfg.reset_key, sl),
        recv.len() >= a.v@.hist.len(),
        recv.take(a.v@.hist.len() as int) == a.v@.hist,
        base0 == (SpecServer { slots: a.v@.slots.insert(c as u64, sl), hist: recv, ..a.v@ }),
    ensures
        holed(a, z, c as u64, g, false, base0),
{
    let v0 = a.v@;
    let cc = c as u64;
    assert(slot_ok(a.slots@[c as int]->Some_0, v0.slots[cc]));
    assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
    assert(v0.slots.dom().insert(cc) =~= v0.slots.dom());
    assert(handshakes(v0).contains(cc) == g.hshake);
}

/// The end of `UnitsG::deliver`: `m`, the step's state before its tail, is the server that the datagram's delivery left.
proof fn lemma_delivered(
    v: SpecServer, m: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, path: PathId, now: u64, rnd: SpecRand, sl: SpecSlot, ev: Seq<AppEvent>,
    passed: bool,
)
    requires
        v.slots.contains_key(c),
        route_spec(v.route, d) == quic::route::SpecRoute::Existing(c),
        sl.started == v.slots[c].started,
        path_of(v.slots[c], from, path, sl),
        names_own(v.slots[c].q, d),
        receive_step(v.slots[c].q, d, path, now, rnd, sl.q, ev),
        crate::theorem::kept_unless_told(v, c, d, from, path, now, rnd, sl.q, ev),
        m.slots.dom() == v.slots.dom().insert(c),
        m.slots[c].q == sl.q,
        m.slots[c].addrs == sl.addrs,
        m.slots[c].started == sl.started,
        m.route == v.route,
        m.hist == v.hist.push(Ev::Recv { now, from, bytes: d }),
        units_frame(v, m, Some(c)),
        v.slots.dom().len() <= MAX_CONNS,
        passed == (crate::told_token::took_none(v.slots[c].q, sl.q) && sl.q.stash is None),
    ensures
        dispatch_ok(v, d, from, now, rnd, m),
        admitted_ok(v, m),
        // a connection with a path for `from` is not shut to it
        passed == passed_by(v, c, from, m),
{
    assert(!shut_out(v.slots[c], from)) by {
        assert(!(v.slots[c].addrs.contains_key(path) && v.slots[c].addrs[path] != from));
    }
    reveal(passed_by);
    assert(path_of(v.slots[c], from, path, m.slots[c]));
    assert(receive_step(v.slots[c].q, d, path, now, rnd, m.slots[c].q, ev));
    assert(crate::theorem::kept_unless_told(v, c, d, from, path, now, rnd, m.slots[c].q, ev));
    assert(delivered(v, c, d, from, now, rnd, m));
    assert(m.slots.dom() =~= v.slots.dom());
}

/// What a unit that drew `p2` from `p` says of its pool.
proof fn lemma_dgram_left(v: SpecServer, d: Seq<u8>, now: u64, p: Seq<u8>, p2: Seq<u8>, r: UnitOut, new: SpecServer)
    requires
        drawn_pool(p2, p),
        dgram_end(v, now, r, new, p2),
    ensures
        dgram_pool(v, d, p, p2, r.1@, new),
        timer_left(v, now, r, new),
{
}

/// The connection's first connection ID into every range of the pool `p` was drawn from (`draw` found no four fresh ones):
/// every range is one of its own, so it issues none.
#[verifier::spinoff_prover]
fn lend_own<'a, S: QsNeeds<'a>>(q: &S, rnd: &mut Pool, Ghost(t): Ghost<quic::route::SpecTable>, Ghost(p): Ghost<Seq<u8>>, Tracked(b): Tracked<&mut Budget>)
    requires
        q.wf(),
        drawn_pool(old(rnd)@, p),
        old(b).n() >= x_q(0),
    ensures
        own_ranges(final(rnd)@, quictls::drawn::draws_of(q.view())),
        rest_kept(final(rnd)@, p),
        !fresh_pool(final(rnd)@, t, None),
        old(b).n() - final(b).n() <= x_q(0),
        final(b).asked() <= old(b).asked(),
{
    let ghost own = quictls::drawn::draws_of(q.view());
    proof {
        q.lemma_wf();
        lemma_q_le(0, 0, q.mem_len());
    }
    let x = q.first_cid(Tracked(b));
    lend(rnd, &x);
    proof {
        assert(own[0] == x@);
        assert(rest_kept(rnd@, p));
        assert(own_ranges(rnd@, own));
        lemma_own_stale(rnd@, x@, t);
    }
}

/// Ranges that all hold one ID are not fresh.
proof fn lemma_own_stale(p: Seq<u8>, x: Seq<u8>, t: SpecTable)
    requires
        forall|j: int| 0 <= j < N_RANGES ==> #[trigger] cand(p, j) == x,
    ensures
        !fresh_pool(p, t, None),
{
    assert(cand(p, 0) == cand(p, 1));
}

/// `tail_pre` for a slot whose connection was handed a reset candidate: it issues no ID and keeps the ones it routes.
proof fn lemma_reset_pre<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId, q: SpecQuicServer, tail: Seq<u8>, now: u64, ev: Seq<AppEvent>)
    requires
        routes_ok::<S>(v.slots, v.route),
        v.slots.dom().finite(),
        v.slots.dom().len() <= MAX_CONNS,
        v.slots.contains_key(c),
        quictls::api::qs_reset_step(v.slots[c].q, tail, now, q, ev),
    ensures
        tail_pre::<S>(v.route, c, q, Seq::empty()),
{
    let q0 = v.slots[c].q;
    let ks = Seq::<Seq<u8>>::empty();
    S::lemma_routed(q0, q, arbitrary(), tail, arbitrary(), now, arbitrary(), arbitrary(), ev, arbitrary(), arbitrary(), arbitrary(), arbitrary());
    S::lemma_issues(q0, q, tail, arbitrary(), now, arbitrary(), arbitrary(), ev, arbitrary(), arbitrary(), arbitrary(), arbitrary());
    assert(ks_fresh(v.route, ks));
    lemma_pre_slot::<S>(v, c, q, ks);
}

/// What `UnitsG::reset` tells `finish` of its slot, out of the tables `z` and stepped to `g`.
proof fn lemma_reset_holed<'a, S: QsNeeds<'a>, R: RouteApi>(
    a: UnitsG<'a, S, R>, z: UnitsG<'a, S, R>, c: usize, g0: SlotG<S>, g: SlotG<S>, base0: SpecServer, recv: Seq<Ev>, tail: Seq<u8>, now: u64,
    ev: Seq<AppEvent>,
)
    requires
        a.inv(),
        c < MAX_CONNS,
        a.v@.slots.contains_key(c as u64),
        a.slots@[c as int] == Some(g0),
        z.slots@ == a.slots@.update(c as int, None),
        z == (UnitsG { slots: z.slots, owners: z.owners, ..a }),
        super::owners::held_ok(z.owners, z.slots@),
        g.hshake == g0.hshake && g.addrs == g0.addrs,
        g.q.wf(),
        quictls::api::qs_reset_step(g0.q.view(), tail, now, g.q.view(), ev),
        recv.len() >= a.v@.hist.len(),
        recv.take(a.v@.hist.len() as int) == a.v@.hist,
        base0 == (SpecServer { hist: recv, ..slot_left(a.v@, c as u64, g.q.view(), g.q.mem_len()) }),
    ensures
        holed(a, z, c as u64, g, false, base0),
        tail_pre::<S>(a.v@.route, c as u64, g.q.view(), Seq::empty()),
{
    let v0 = a.v@;
    let cc = c as u64;
    let q1 = g.q.view();
    let sl = SpecSlot { q: q1, mem: g.q.mem_len(), ..v0.slots[cc] };
    assert(slot_ok(a.slots@[c as int]->Some_0, v0.slots[cc]));
    lemma_qsg_paths(v0.slots[cc].q, q1, 0);
    lemma_slot_kept(v0.slots[cc], sl);
    quictls::api::lemma_accept_kept(v0.slots[cc].q, q1);
    lemma_slot_at(v0, cc, q1);
    lemma_dgram_holed(a, z, c, g, sl, base0, recv);
    lemma_reset_pre::<S>(v0, cc, q1, tail, now, ev);
}

/// The units with slot `c` out of the table, its connection told to drain: what `finish_kept` asks of them.
proof fn lemma_told_mid<'a, S: QsNeeds<'a>, R: RouteApi>(
    a: UnitsG<'a, S, R>, z: UnitsG<'a, S, R>, c: usize, g0: SlotG<S>, g: SlotG<S>, base0: SpecServer, tail: Seq<u8>, now: u64,
    ev: Seq<AppEvent>,
)
    requires
        a.inv(),
        c < MAX_CONNS,
        a.v@.slots.contains_key(c as u64),
        a.slots@[c as int] == Some(g0),
        z.slots@ == a.slots@.update(c as int, None),
        z == (UnitsG { slots: z.slots, owners: z.owners, ..a }),
        super::owners::held_ok(z.owners, z.slots@),
        g.hshake == g0.hshake && g.addrs == g0.addrs,
        g.q.wf(),
        quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(g0.q.view(), g.q.view(), tail, now, Seq::empty(), ev),
        quictls::api::qs_reset_step(g0.q.view(), tail, now, g.q.view(), ev),
        g.q.view().h3s.conn.v_phase_spec() is Draining,
        g.q.view().v_conn_spec() == g.q.view().h3s.conn,
        base0 == (SpecServer { hist: a.v@.hist, ..slot_left(a.v@, c as u64, g.q.view(), g.q.mem_len()) }),
    ensures
        z.mid(a, c, g, false, base0, seq![g.q.view()], seq![a.v@.route]),
{
    let v0 = a.v@;
    let cc = c as u64;
    let qs = seq![g.q.view()];
    let ts = seq![v0.route];
    assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
    lemma_reset_holed(a, z, c, g0, g, base0, v0.hist, tail, now, ev);
    a.route.lemma_wf();
    assert(a.v@.slots.contains_key(cc));
    lemma_quiet_post::<S>(v0, cc, g.q.view(), tail, now, ev);
    quictls::api::lemma_accept_kept(g.q.view(), g.q.view());
    assert(crate::units_g::tail_view::tail_chain(a.names@, qs, ts, cc));
    assert(crate::units_g::impl_units::holed(a, z, cc, g, false, base0));
    assert(tail_post::<S>(a.v@.route, cc, qs.last(), ts.last()));
    assert(quictls::api::accept_kept(qs[0], qs.last()));
    assert(quic::rfc_resets::tokens_held(qs.last().v_conn_spec())) by {
        reveal(quic::rfc_resets::tokens_held);
    }
    assert(qs[0] == base0.slots[cc].q);
    assert(slot_on_paths(SpecSlot { q: qs.last(), ..base0.slots[cc] })) by {
        assert(SpecSlot { q: qs.last(), ..base0.slots[cc] } == base0.slots[cc]);
    }
}

/// A connection told to drain leaves the tables as they were: it issued no ID and retired none, so `tail` has nothing to do.
proof fn lemma_quiet_post<'a, S: QsNeeds<'a>>(v: SpecServer, c: ConnId, q: SpecQuicServer, tail: Seq<u8>, now: u64, ev: Seq<AppEvent>)
    requires
        routes_ok::<S>(v.slots, v.route),
        quic::route::table_wf(v.route),
        v.slots.dom().finite(),
        v.slots.dom().len() <= MAX_CONNS,
        v.slots.contains_key(c),
        quictls::api::qs_reset_step(v.slots[c].q, tail, now, q, ev),
    ensures
        tail_post::<S>(v.route, c, q, v.route),
{
    lemma_reset_pre::<S>(v, c, q, tail, now, ev);
    reveal(tail_pre);
    reveal(tail_post);
    reveal(routes_ok);
    let q0 = v.slots[c].q;
    S::lemma_routed(q0, q, arbitrary(), tail, arbitrary(), now, arbitrary(), arbitrary(), ev, arbitrary(), arbitrary(), arbitrary(), arbitrary());
    lemma_slot_no_adds::<S>(v, c);
    assert(S::cid_routed(q) == S::cid_routed(q0));
    assert(no_adds(qlog(q)));
    assert(rested::<S>(q0));
    assert(rested::<S>(q)) by {
            reveal(named);
        assert forall|x: Seq<u8>| #[trigger] S::cid_routed(q).contains(x) implies quictls::drawn::own_id(q, x) by {
            assert(S::cid_routed(q0).contains(x));
            quictls::drawn::lemma_own_reset(q0, tail, now, q, ev, x);
        }
    }
    assert forall|k: Seq<u8>| #![trigger find_key(v.route.cids, k)] moved_by(v.route, v.route, c, k) by {}
}

/// The end of `UnitsG::reset`, as `lemma_delivered` is `deliver`'s.
proof fn lemma_reset_end(v: SpecServer, m: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, path: PathId, now: u64, ev: Seq<AppEvent>)
    requires
        v.slots.contains_key(c),
        shell_route(v, d, from) == quic::route::SpecRoute::Reset(c),
        d.len() >= 21,
        quictls::api::qs_reset_step(v.slots[c].q, d.subrange(d.len() - 16, d.len() as int), now, m.slots[c].q, ev),
        v.slots[c].addrs.contains_key(path) && v.slots[c].addrs[path] == from,
        quictls::api::qs_reset_at(v.slots[c].q, d.subrange(d.len() - 16, d.len() as int), path, now, m.slots[c].q, ev),
        quic::h3_server_api::h3s_held_ok(m.slots[c].q.h3s),
        m.slots.dom() == v.slots.dom().insert(c),
        m.slots[c].addrs == v.slots[c].addrs,
        m.slots[c].started == v.slots[c].started,
        m.route == v.route,
        m.hist == v.hist.push(Ev::Recv { now, from, bytes: d }),
        units_frame(v, m, Some(c)),
        v.slots.dom().len() <= MAX_CONNS,
    ensures
        forall|rnd: SpecRand| dispatch_ok(v, d, from, now, rnd, m),
        admitted_ok(v, m),
{
    quictls::api::lemma_accept_kept(v.slots[c].q, m.slots[c].q);
    quictls::api::lemma_key_step(v.slots[c].q, m.slots[c].q);
    assert(m.slots.dom() =~= v.slots.dom());
    assert(reset_on_path(v.slots[c], from, d.subrange(d.len() - 16, d.len() as int), now, m.slots[c].q, ev));
}

/// The end of `UnitsG::told`, as `lemma_reset_end` is `reset`'s.
proof fn lemma_told_end(v: SpecServer, m: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, path: PathId, now: u64, ev: Seq<AppEvent>)
    requires
        v.slots.contains_key(c),
        d.len() >= 21,
        quictls::api::qs_reset_step(v.slots[c].q, d.subrange(d.len() - 16, d.len() as int), now, m.slots[c].q, ev),
        v.slots[c].addrs.contains_key(path) && v.slots[c].addrs[path] == from,
        quictls::api::qs_reset_at(v.slots[c].q, d.subrange(d.len() - 16, d.len() as int), path, now, m.slots[c].q, ev),
        quic::h3_server_api::h3s_held_ok(m.slots[c].q.h3s),
        m.slots.dom() == v.slots.dom().insert(c),
        m.slots[c].addrs == v.slots[c].addrs,
        m.slots[c].started == v.slots[c].started,
        m.route == v.route,
        m.hist == v.hist,
        units_frame(v, m, Some(c)),
        v.slots.dom().len() <= MAX_CONNS,
        v.slots[c].q.v_conn_spec().v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), path),
        quic::api::conn::conn_inv(v.slots[c].q.h3s.conn),
    ensures
        crate::told_token::told_step(v, c, d, from, now, m),
        admitted_ok(v, m),
{
    quictls::api::lemma_accept_kept(v.slots[c].q, m.slots[c].q);
    quictls::api::lemma_key_step(v.slots[c].q, m.slots[c].q);
    assert(m.slots.dom() =~= v.slots.dom());
    if v.slots[c].q.v_conn_spec().v_phase_spec() is Open {
        quictls::resets::lemma_reset_quiet(v.slots[c].q, d.subrange(d.len() - 16, d.len() as int), path, now, m.slots[c].q, ev);
    }
    assert(reset_on_path(v.slots[c], from, d.subrange(d.len() - 16, d.len() as int), now, m.slots[c].q, ev));
}

/// What `j`'s step needs of the datagram's connection `c`, at the view `m` its delivery left.
pub open spec fn settled(m: SpecServer, c: ConnId) -> bool {
    m.slots.contains_key(c) && quictls::api::qs_inv(m.slots[c].q) && quic::api::conn::conn_inv(m.slots[c].q.v_conn_spec())
}

/// Connection `c` took nothing of the datagram from `from` and holds none of it for later (`told_token::tell_due`).
#[verifier::opaque]
pub open spec fn passed_by(v: SpecServer, c: ConnId, from: Addr, m: SpecServer) -> bool {
    crate::told_token::took_none(v.slots[c].q, m.slots[c].q) && (m.slots[c].q.stash is None || shut_out(v.slots[c], from))
}

/// The flag the datagram's unit is given: keep nothing for later, for another connection is to be told of it.
#[verifier::opaque]
pub open spec fn spared(v: SpecServer, d: Seq<u8>, from: Addr, spare: bool) -> bool {
    spare == (crate::told_token::told_pair(v, d, from) is Some)
}

/// What `receive` under that flag says of the datagram it keeps is the statement's clause of it.
proof fn lemma_kept_as_told(v: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, path: PathId, now: u64, rnd: SpecRand, q: SpecQuicServer, ev: Seq<AppEvent>,
    spare: bool)
    requires
        spared(v, d, from, spare),
        !spare ==> quictls::api_spec::qs_step::stash_kept(v.slots[c].q, d, path, now, rnd, q, ev),
        spare ==> q.stash is None,
    ensures
        crate::theorem::kept_unless_told(v, c, d, from, path, now, rnd, q, ev),
{
    reveal(crate::theorem::kept_unless_told);
    reveal(spared);
}

/// What `on_datagram` says of who is to be told (`Unit::Told`): `note` is `(j, path)` with `j` due by `tell_due` of the view before and
/// the view `m` the delivery left, or nothing when none is due; `j` is as it was at the unit's end `end`.
pub open spec fn told_note(v: SpecServer, d: Seq<u8>, from: Addr, m: SpecServer, note: Option<(usize, usize)>, end: SpecServer, c: Option<ConnId>) -> bool {
    match note {
        // `j` is not the connection `c` that the datagram's own unit leaves
        Some((j, path)) => crate::told_token::tell_due(v, d, from, m) == Some(j as u64) && c != Some(j as u64) && j < MAX_CONNS && d.len() >= 21
            && end.slots.contains_key(j as u64) && end.slots[j as u64].addrs.contains_key(path as u64) && end.slots[j as u64].addrs[path as u64] == from
            // `j` will drain: it is open and takes the token on that path (what `on_told` asks)
            && crate::theorem::conn_open(end.slots[j as u64].q)
            && end.slots[j as u64].q.v_conn_spec().v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), path as u64)
            && end.slots[j as u64].q.h3s.conn.v_events_spec().len() == 0 && crate::theorem::none_waiting(end.slots[j as u64].q),
        // ... or the one due holds a record of loss recovery, which no slot does between a turn's units (`settled`)
        None => crate::told_token::left_due(v, d, from, m) matches Some(j) ==> !crate::theorem::none_waiting(v.slots[j].q),
    }
}

/// `told_note` after connection `c`'s unit, from what `owner_to_tell` found before it.
#[verifier::spinoff_prover]
proof fn lemma_told_note(v: SpecServer, d: Seq<u8>, from: Addr, m: SpecServer, end: SpecServer, c: usize, x: Option<ConnId>, tell: Option<(usize, usize)>, passed: bool)
    requires
        c < MAX_CONNS,
        v.slots.contains_key(c as u64),
        route_spec(v.route, d) == quic::route::SpecRoute::Existing(c as u64),
        match tell {
            Some((j, path)) => crate::told_token::told_pair(v, d, from) == Some((c as u64, j as u64)) && j < MAX_CONNS && d.len() >= 21
                && v.slots[j as u64].addrs.contains_key(path as u64) && v.slots[j as u64].addrs[path as u64] == from
                && crate::theorem::conn_open(v.slots[j as u64].q)
                && v.slots[j as u64].q.v_conn_spec().v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), path as u64)
                && v.slots[j as u64].q.h3s.conn.v_events_spec().len() == 0 && crate::theorem::none_waiting(v.slots[j as u64].q),
            None => crate::told_token::told_pair(v, d, from) matches Some((x, y)) ==> v.slots.contains_key(y)
                && (v.slots[y].q.h3s.conn.v_events_spec().len() > 0 || !crate::theorem::none_waiting(v.slots[y].q)),
        },
        settled(m, c as u64),
        passed == passed_by(v, c as u64, from, m),
        x matches Some(y) ==> y == c,
        units_frame(v, end, Some(c as u64)),
    ensures
        told_note(v, d, from, m, if passed { tell } else { None }, end, x),
{
    reveal(passed_by);
    if let Some((j, path)) = tell {
        assert(v.slots.contains_key(j as u64) && j != c);
        assert(end.slots.contains_key(j as u64) && end.slots[j as u64] == v.slots[j as u64]);
    }
}

/// Whether the datagram left `b`'s marks as they tell it took none of it: the same packets counted, no draining begun, and
/// no connection ended by the datagram itself (`shut`, `QuicServerG::receive`), a key update that came too early aside.
fn stood(a: quic::taken_mark::TakenMark, b: quic::taken_mark::TakenMark, shut: bool) -> (r: bool)
    ensures
        r == took_gate(a, b, shut),
{
    a.initial == b.initial && a.handshake == b.handshake && a.one_rtt == b.one_rtt && (!b.draining || a.draining) && (!shut || b.update)
}

/// `stood`.
pub open spec fn took_gate(a: quic::taken_mark::TakenMark, b: quic::taken_mark::TakenMark, shut: bool) -> bool {
    quictls::told_marks::counts_same(a, b) && (b.draining ==> a.draining) && (!shut || b.update)
}

/// `passed_by` of the connection `q` that a datagram `x` left, from its mark before (`m0`) and what `receive` returned.
fn passes<'a, S: QsNeeds<'a>>(q: &S, m0: quic::taken_mark::TakenMark, shut: bool, Ghost(q0): Ghost<quictls::api_spec::qs_view::SpecQuicServer>,
    Ghost(x): Ghost<Seq<u8>>, Ghost(path): Ghost<quic::datagram::PathId>, Ghost(now): Ghost<u64>,
    Ghost(rnd): Ghost<quictls::api_spec::qs_view::SpecRand>, Ghost(ev): Ghost<Seq<AppEvent>>, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        q.wf(),
        quictls::api_spec::qs_step::receive_step(q0, x, path, now, rnd, q.view(), ev),
        quictls::api::qs_inv(q0),
        quic::api::conn::conn_inv(q0.v_conn_spec()),
        quictls::told_marks::shut_said(q0.log, q.view().log, q0.h3s.conn, q.view().h3s.conn, shut),
        m0 == quic::taken_mark::taken_mark_of(q0.v_conn_spec()),
        old(b).n() >= 2 * quictls::api::x_qs_call(q.mem_len()),
    ensures
        r == (crate::told_token::took_none(q0, q.view()) && q.view().stash is None),
        old(b).n() - final(b).n() <= 2 * quictls::api::x_qs_call(q.mem_len()),
        S::capped() ==> final(b).asked() <= old(b).asked(),
{
    let m1 = q.taken_mark(Tracked(b));
    let kept = q.keeps_datagram(Tracked(b));
    let r = stood(m0, m1, shut) && !kept;
    proof {
        q.lemma_wf();
        lemma_gate(q0, x, path, now, rnd, q.view(), ev, shut);
    }
    r
}


/// The gate passes where, and only where, `b` took no packet (`told_token::took_none`).
#[verifier::spinoff_prover]
proof fn lemma_gate(p: quictls::api_spec::qs_view::SpecQuicServer, x: Seq<u8>, path: quic::datagram::PathId, now: u64, rnd: quictls::api_spec::qs_view::SpecRand,
    q: quictls::api_spec::qs_view::SpecQuicServer, ev: Seq<AppEvent>, shut: bool)
    requires
        quictls::api_spec::qs_step::receive_step(p, x, path, now, rnd, q, ev),
        quictls::api::qs_inv(p),
        quic::api::conn::conn_inv(p.v_conn_spec()),
        quictls::api::qs_inv(q),
        quic::api::conn::conn_inv(q.v_conn_spec()),
        quictls::told_marks::shut_said(p.log, q.log, p.h3s.conn, q.h3s.conn, shut),
    ensures
        took_gate(quic::taken_mark::taken_mark_of(p.v_conn_spec()), quic::taken_mark::taken_mark_of(q.v_conn_spec()), shut)
            == crate::told_token::took_none(p, q),
{
    quictls::told_marks::lemma_receive_marks(p, x, path, now, rnd, q, ev);
    reveal(quictls::told_marks::shut_said);
    assert(p.v_conn_spec() == p.h3s.conn && q.v_conn_spec() == q.h3s.conn);
    let (a, b) = (quic::taken_mark::taken_mark_of(p.v_conn_spec()), quic::taken_mark::taken_mark_of(q.v_conn_spec()));
    let none = forall|i: int| p.log.len() <= i < q.log.len() ==> !(#[trigger] q.log[i] is Got) && (q.log[i] matches quictls::glue::TlsCall::Bad {
        code, .. } ==> code == quic::codes::KEY_UPDATE_ERROR);
    assert(none == !crate::told_token::entry_new(p.log, q.log));
    if none {
        quictls::told_marks::lemma_receive_no_entry(p, x, path, now, rnd, q, ev);
    }
}

/// What the scan for a path that takes the token costs at most (`taking_path`).
pub open spec fn x_take_scan() -> nat {
    (MAX_PATHS as nat) * (ADDR_CMP as nat + x_q(0))
}

/// The owners' lookup, its path scan included, is within the router's share and a scan's.
proof fn lemma_owner_room()
    ensures
        OWNER_LOOKUP as nat <= x_rt() + x_take_scan(),
{
    lemma_envelope_values();
    assert(OWNER_LOOKUP == 11739 + TAKE_SCAN) by (compute);
    assert(TAKE_SCAN == MAX_PATHS * (ADDR_CMP + quic::api::conn::X_TAKES)) by (compute);
    vstd::arithmetic::mul::lemma_mul_inequality((ADDR_CMP + quic::api::conn::X_TAKES) as int, ADDR_CMP + x_q(0), MAX_PATHS as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative((ADDR_CMP + quic::api::conn::X_TAKES) as int, MAX_PATHS as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(ADDR_CMP + x_q(0), MAX_PATHS as int);
}

/// The first path of slot `g` that has the address `from` and on which `tail` is a token it takes (RFC 9000 §10.3.1): `counts_token` in exec.
#[verifier::spinoff_prover]
fn taking_path<'a, S: QsNeeds<'a>>(g: &SlotG<S>, from: &Addr, tail: &[u8; 16], Ghost(sl): Ghost<SpecSlot>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<usize>)
    requires
        slot_base(*g, sl),
        old(b).n() >= x_take_scan(),
    ensures
        old(b).n() - final(b).n() <= x_take_scan(),
        S::capped() ==> final(b).asked() <= old(b).asked(),
        match r {
            Some(p) => p < MAX_PATHS && sl.addrs.contains_key(p as u64) && sl.addrs[p as u64] == *from && sl.q.v_conn_spec().v_reset_matches_on(tail@, p as u64),
            None => forall|p: PathId| #[trigger] sl.addrs.contains_key(p) && sl.addrs[p] == *from ==> !sl.q.v_conn_spec().v_reset_matches_on(tail@, p),
        },
{
    proof {
        g.q.lemma_wf();
        assert(addrs_ok(g.addrs, sl.addrs));
        lemma_q_le(0, 0, g.q.mem_len());
    }
    let ghost each = ADDR_CMP as nat + x_q(0);
    let mut i: usize = 0;
    while i < MAX_PATHS
        invariant
            slot_base(*g, sl),
            addrs_ok(g.addrs, sl.addrs),
            g.q.wf(),
            quictls::api::x_qs_call(g.q.mem_len()) <= x_q(0),
            each == ADDR_CMP as nat + x_q(0),
            S::capped() ==> b.asked() <= old(b).asked(),
            i <= MAX_PATHS,
            old(b).n() >= x_take_scan(),
            old(b).n() - b.n() <= i * each,
            forall|p: PathId| p < i && #[trigger] sl.addrs.contains_key(p) && sl.addrs[p] == *from ==> !sl.q.v_conn_spec().v_reset_matches_on(tail@, p),
        decreases MAX_PATHS - i,
    {
        proof {
            assert(i * each + each <= (MAX_PATHS as nat) * each) by (nonlinear_arith)
                requires
                    i < MAX_PATHS,
                    each >= 0,
            ;
            assert((i + 1) * each == i * each + each) by (nonlinear_arith);
        }
        tick(Tracked(b), ADDR_CMP);
        let here = match &g.addrs[i] {
            Some(x) => addr_eq(x, from),
            None => false,
        };
        if here && g.q.reset_matches_on(tail, i as PathId, Tracked(b)) {
            proof {
                assert(sl.addrs.contains_key(i as u64));
            }
            return Some(i);
        }
        proof {
            assert forall|p: PathId| p < i + 1 && #[trigger] sl.addrs.contains_key(p) && sl.addrs[p] == *from implies !sl.q.v_conn_spec().v_reset_matches_on(tail@, p) by {
                if p == i as u64 {
                    assert(g.addrs@[i as int] == Some(*from));
                }
            }
        }
        i += 1;
    }
    None
}

/// The close sent: its history is `refused_sent`, so the step is `dispatch_ok` and `admitted_ok`. Apart from
/// `refuse_initial`, whose body these facts do not fit beside.
#[verifier::spinoff_prover]
proof fn lemma_refuse_done(
    v0: SpecServer,
    s1: SpecServer,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    rnd: SpecRand,
    stale: bool,
    ids: (Seq<u8>, Seq<u8>, Seq<u8>),
    pkt: Seq<u8>,
    ok: bool,
)
    requires
        shell_route(v0, d, from) == quic::route::SpecRoute::NewInitial,
        initial_of(d) == Some(ids),
        ids.0.len() <= 20 && ids.1.len() <= 20,
        stale == token_of(v0, d, from, now) is Stale,
        v0.stop || initial_adm(v0, d, from, now) is Refuse || initial_adm(v0, d, from, now) is New
            && handshakes(v0).len() >= RETRY_THRESHOLD,
        v0.slots.dom().len() <= MAX_CONNS,
        unissued(v0, ids.0),
        pkt == rfc_refusal(ids.0, ids.1, refusal_code(stale)),
        pkt.len() == 30 + ids.0.len() + ids.1.len(),
        s1 == (SpecServer {
            hist: v0.hist.push(Ev::Recv { now, from, bytes: d }).push(Ev::Sent { now, to: from, bytes: pkt, ok }),
            ..v0
        }),
    ensures
        dispatch_ok(v0, d, from, now, rnd, s1),
        admitted_ok(v0, s1),
{
    hide(token_check);
    reveal(refused_close);
    lemma_refuse_pre(v0, d, from, now);
    let recv = v0.hist.push(Ev::Recv { now, from, bytes: d });
    assert(s1.hist.take(recv.len() as int) =~= recv);
    assert(refused_sent(v0, d, from, now, s1));
    lemma_refused_dispatch(v0, s1, d, from, now, rnd);
}

/// What `refuse_initial`'s callers know, as `lemma_refused_dispatch` takes it: the datagram holds 1200 bytes, and the
/// refusal is the admission's, or the shell's to give (`initial_ok`).
#[verifier::spinoff_prover]
proof fn lemma_refuse_pre(v0: SpecServer, d: Seq<u8>, from: Addr, now: u64)
    requires
        shell_route(v0, d, from) == quic::route::SpecRoute::NewInitial,
        v0.stop || initial_adm(v0, d, from, now) is Refuse || initial_adm(v0, d, from, now) is New
            && handshakes(v0).len() >= RETRY_THRESHOLD,
    ensures
        d.len() >= quic::codes::MIN_INITIAL_DATAGRAM,
        v0.stop || initial_adm(v0, d, from, now) is Refuse && (allowed_refuse_err(v0) || token_of(v0, d, from, now) is Stale)
            || initial_adm(v0, d, from, now) is New && allowed_refuse_err(v0),
{
    hide(token_check);
    crate::theorem::lemma_new_initial(v0, d, from);
    lemma_od_fresh(d, v0.route);
    reveal(initial_adm);
    reveal(allowed_refuse_err);
}

/// A receive and a send added to `h` keep it as their start, and `wire::sent_of` gains that datagram.
proof fn lemma_refused_hist(h: Seq<Ev>, recv: Ev, now: u64, to: Addr, bytes: Seq<u8>, ok: bool) -> (r: Seq<Ev>)
    requires
        recv is Recv,
    ensures
        r == h.push(recv).push(Ev::Sent { now, to, bytes, ok }),
        r.len() >= h.len(),
        r.take(h.len() as int) == h,
        sent_of(r) == sent_of(h).push(went(to, bytes, ok)),
{
    let r = h.push(recv).push(Ev::Sent { now, to, bytes, ok });
    assert(r.take(h.len() as int) =~= h);
    lemma_sent_push(h, recv);
    lemma_sent_push(h.push(recv), Ev::Sent { now, to, bytes, ok });
    r
}

/// The Retry key's cap, out of the calls'.
proof fn lemma_retry_capped<'a, S: QsNeeds<'a>, R: RouteApi>()
    ensures
        calls_capped::<S, R>() ==> RetryKey::capped(),
{
}

/// What the draw in `pool` gives the Retry for `d`: the DCID and the drawn SCID are no connection's. Opaque: beside
/// `retry_go`'s `requires`, its parts run the solver out.
#[verifier::opaque]
pub open spec fn retry_drawn(v: SpecServer, d: Seq<u8>, pool: Seq<u8>) -> bool {
    &&& d.len() >= quic::codes::MIN_INITIAL_DATAGRAM
    &&& v.slots.dom().len() <= MAX_CONNS
    &&& unissued(v, initial_of(d)->Some_0.0)
    &&& retry_scid(rand_of(pool)) != initial_of(d)->Some_0.0
    &&& find_key(v.route.cids, retry_scid(rand_of(pool))) is None
    &&& unissued(v, retry_scid(rand_of(pool)))
}

/// A pool's length and the Retry's SCID in it, apart from the body that asks them: proved beside `retry_go`'s
/// `requires`, they run the solver out.
proof fn lemma_pool_len(p: Pool)
    ensures
        p@.len() == RAND_POOL,
        p.open@.len() >= 8,
        p.open@.subrange(0, 8) == retry_scid(rand_of(p@)),
{
    assert(p.open@.subrange(0, 8) =~= retry_scid(rand_of(p@)));
}

/// The Retry sent: its history is `retry_sent`, so the step is `dispatch_ok` and `admitted_ok`. Apart from `retry_go`, whose
/// body these facts do not fit beside.
#[verifier::spinoff_prover]
proof fn lemma_retry_done(v0: SpecServer, s1: SpecServer, d: Seq<u8>, from: Addr, now: u64, pool: Seq<u8>, pkt: Seq<u8>, ok: bool)
    requires
        shell_route(v0, d, from) == quic::route::SpecRoute::NewInitial,
        initial_of(d) matches Some(ids) && ids.0.len() <= 20 && ids.1.len() <= 20,
        !v0.stop,
        initial_adm(v0, d, from, now) is Retry,
        retry_drawn(v0, d, pool),
        pkt.len() <= 132,
        pkt == rfc_retry_packet(
            initial_of(d)->Some_0.1,
            retry_scid(rand_of(pool)),
            retry_token(v0.cfg.retry_key, (retry_stamp(now) + retry_ttl_us()) as u64, from.b@, initial_of(d)->Some_0.0),
            initial_of(d)->Some_0.0,
        ),
        s1 == (SpecServer {
            hist: v0.hist.push(Ev::Recv { now, from, bytes: d }).push(Ev::Sent { now, to: from, bytes: pkt, ok }),
            ..v0
        }),
    ensures
        dispatch_ok(v0, d, from, now, rand_of(pool), s1),
        admitted_ok(v0, s1),
{
    hide(token_check);
    hide(initial_adm);
    hide(shell_route);
    hide(accepted);
    hide(refused_sent);
    hide(accept_refused);
    hide(holds_id);
    hide(rfc_retry_packet);
    hide(retry_token);
    reveal(retry_drawn);
    let recv = v0.hist.push(Ev::Recv { now, from, bytes: d });
    assert(s1.hist.take(recv.len() as int) =~= recv);
    assert(s1.hist.len() == recv.len() + 1);
    assert(units_frame(v0, s1, None) && s1.slots == v0.slots);
    assert(retry_sent(v0, d, from, now, rand_of(pool), s1));
    reveal(shell_route);
}

/// The close built and sent: what `refuse_initial` sends, apart from the table's state.
fn send_refusal<I: Io>(
    dcid: Vec<u8>,
    scid: Vec<u8>,
    stale: bool,
    from: Addr,
    io: &mut I,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<u8>>, bool))
    requires
        dcid@.len() <= 20 && scid@.len() <= 20,
        old(b).n() >= x_refusal(),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().only_sent(old(io).seen()),
        final(io).seen().sent == old(io).seen().sent.push(went(from, r.0@, r.1)),
        r.0@ == rfc_refusal(dcid@, scid@, refusal_code(stale)),
        r.0@.len() == 30 + dcid@.len() + scid@.len(),
        old(b).n() - final(b).n() <= x_refusal(),
        final(b).asked() <= old(b).asked() + 0x8000,
{
    let out = refusal(dcid, scid, stale, Tracked(b));
    let pkt = out.as_slice();
    let ok = io.send(pkt, from);
    (Ghost(pkt@), ok)
}

/// The Retry built and sent: what `retry_go` sends, apart from the table's state (RFC 9000 §17.2.5).
fn send_retry<I: Io>(
    adm: &RetryKey,
    p: &InitialParts,
    rnd: &Pool,
    from: Addr,
    now: u64,
    io: &mut I,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<u8>>, bool))
    requires
        adm.wf(),
        p.dcid@.len() <= 20 && p.scid@.len() <= 20,
        old(b).n() >= quic::api::cost::x_conn(256) + 0x100,
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().only_sent(old(io).seen()),
        final(io).seen().sent == old(io).seen().sent.push(went(from, r.0@, r.1)),
        r.0@ == rfc_retry_packet(
            p.scid@,
            retry_scid(rand_of(rnd@)),
            retry_token(adm.key(), (retry_stamp(now) + retry_ttl_us()) as u64, from.b@, p.dcid@),
            p.dcid@,
        ),
        r.0@.len() <= 132,
        old(b).n() - final(b).n() <= quic::api::cost::x_conn(256) + 0x100,
        RetryKey::capped() ==> final(b).asked() <= old(b).asked() + m_retry() + 0x84,
{
    proof {
        lemma_pool_len(*rnd);
    }
    let scid = slice_subrange(array_as_slice(&rnd.open), 0, 8);
    let n = 65 + p.scid.len() + 8 + p.dcid.len() + 19;
    tick(Tracked(b), (n + 1) as u64);
    proof {
        b.ask(n as nat);
    }
    let mut out: CapVec<u8> = CapVec::new(n);
    // the last time whose expiry a u64 holds (`retry_stamp`)
    let at = if now <= u64::MAX - 10_000_000 {
        now
    } else {
        u64::MAX - 10_000_000
    };
    adm.retry(p.scid.as_slice(), scid, p.dcid.as_slice(), from.b.as_slice(), at, &mut out, Tracked(b));
    proof {
        out.lemma_wf();
        assert(Seq::<u8>::empty() + out@ =~= out@);
    }
    let pkt = out.as_slice();
    let ok = io.send(pkt, from);
    (Ghost(pkt@), ok)
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// `Units::on_datagram`.
    #[verifier::spinoff_prover]
    pub fn datagram<I: Io>(
        &mut self,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (UnitOut, Option<(usize, usize)>))
        requires
            old(self).inv(),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_datagram(d@.len() as nat, old(self).v@.size),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            dgram_pool(old(self).v@, d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).v@),
            // RFC 9000 §10.3.1: who is to be told of a token behind another connection's ID (`Unit::Told`)
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) ==> told_note(old(self).v@, d@, from, r.0.2@[0], r.1, final(self).v@, r.0.0),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.0.2@[0],
            ),
            admitted_ok(old(self).v@, r.0.2@[0]),
            unit_end(old(self).v@, r.0, final(self).v@),
            timer_left(old(self).v@, now, r.0, final(self).v@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            forall|c: ConnId| #[trigger] old(self).v@.slots.contains_key(c) && route_spec(old(self).v@.route, d@)
                == quic::route::SpecRoute::Existing(c) ==> (r.0.0 matches Some(x) ==> x == c),
            route_spec(old(self).v@.route, d@) is VersionNegotiation && crate::units::answers_only(old(self).v@, d@, from) ==> r.0.0 is None,
            calls_capped::<S, R>() && route_spec(old(self).v@.route, d@) is VersionNegotiation ==> final(b).asked() <= old(b).asked()
                + crate::units::m_answered(old(self).v@, d@, from),
            old(b).n() - final(b).n() + crate::units_g::costs::x_told_all() <= x_datagram(d@.len() as nat, old(self).v@.size),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_datagram(d@.len()),
            r.1 is Some ==> dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            r.1 is Some && calls_capped::<S, R>() ==> final(b).asked() + crate::mem_ask::m_told_all() <= old(b).asked() + m_datagram(d@.len()),
    {
        self.routed(d, from, now, rnd, io, Tracked(b))
    }

    /// The datagram given to what the table says of it.
    #[verifier::spinoff_prover]
    fn routed<I: Io>(
        &mut self,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (UnitOut, Option<(usize, usize)>))
        requires
            old(self).inv(),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_datagram(d@.len() as nat, old(self).v@.size),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            dgram_pool(old(self).v@, d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).v@),
            // RFC 9000 §10.3.1: who is to be told of a token behind another connection's ID (`Unit::Told`)
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) ==> told_note(old(self).v@, d@, from, r.0.2@[0], r.1, final(self).v@, r.0.0),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.0.2@[0],
            ),
            admitted_ok(old(self).v@, r.0.2@[0]),
            unit_end(old(self).v@, r.0, final(self).v@),
            timer_left(old(self).v@, now, r.0, final(self).v@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            forall|c: ConnId| #[trigger] old(self).v@.slots.contains_key(c) && route_spec(old(self).v@.route, d@)
                == quic::route::SpecRoute::Existing(c) ==> (r.0.0 matches Some(x) ==> x == c),
            route_spec(old(self).v@.route, d@) is VersionNegotiation && crate::units::answers_only(old(self).v@, d@, from) ==> r.0.0 is None,
            calls_capped::<S, R>() && route_spec(old(self).v@.route, d@) is VersionNegotiation ==> final(b).asked() <= old(b).asked()
                + crate::units::m_answered(old(self).v@, d@, from),
            old(b).n() - final(b).n() + crate::units_g::costs::x_told_all() <= x_datagram(d@.len() as nat, old(self).v@.size),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_datagram(d@.len()),
            r.1 is Some ==> dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            r.1 is Some && calls_capped::<S, R>() ==> final(b).asked() + crate::mem_ask::m_told_all() <= old(b).asked() + m_datagram(d@.len()),
    {
        let ghost v0 = self.v@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        let ghost b0 = b.n();
        let ghost n0 = b.n();
        let ghost asked0 = b.asked();
        proof {
            lemma_drawn_refl(rnd@);
            lemma_unit_covers(d@.len() as nat, v0.size);
            assert(x_rt() >= PATH_SCAN + PAST_TOKEN + X_RESET && x_rt() >= PAST_TOKEN + X_RESET) by {
                quic::api::cost::lemma_conn_cost_values();
            }
            self.route.lemma_wf();
            lemma_route_size(self.route.view());
            lemma_sent_push(v0.hist, Ev::Recv { now, from, bytes: d@ });
        }
        let ghost p0 = rnd@;
        proof {
            crate::units::lemma_m_answered(v0, d@, from);
            lemma_m_vn_room(d@.len());
        }
        let rt = self.route.lookup(d, Tracked(b));
        match rt {
            Route::Existing(c) if c < MAX_CONNS as u64 && self.slots[c as usize].is_some() => {
                self.existing_routed(c as usize, d, from, now, rnd, Tracked(b))
            },
            _ => {
                self.unnamed_routed(rt, d, from, now, rnd, io, Ghost(n0), Ghost(asked0), Tracked(b))
            },
        }
    }

    /// `routed`, where the table names no connection that stands: what `other_route` says, of the budget before the lookup.
    #[verifier::spinoff_prover]
    fn unnamed_routed<I: Io>(&mut self, rt: Route, d: &[u8], from: Addr, now: u64, rnd: &mut Pool, io: &mut I, Ghost(n0): Ghost<nat>, Ghost(asked0): Ghost<nat>, Tracked(b): Tracked<&mut Budget>) -> (r: (
        UnitOut,
        Option<(usize, usize)>,
    ))
        requires
            old(self).inv(),
            rt matches Route::Existing(c) ==> c >= MAX_CONNS || old(self).slots@[c as int] is None,
            route_spec(old(self).v@.route, d@) == rt@,
            d@.len() <= MAX_RECV,
            old(b).n() + x_rt() >= x_datagram(d@.len() as nat, old(self).v@.size),
            n0 - old(b).n() <= x_rt(),
            calls_capped::<S, R>() ==> old(b).asked() <= asked0 + (if rt is VersionNegotiation { quic::api_spec::mem_ask::m_vn() } else { 0 }),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            dgram_pool(old(self).v@, d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).v@),
            // RFC 9000 §10.3.1: who is to be told of a token behind another connection's ID (`Unit::Told`)
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) ==> told_note(old(self).v@, d@, from, r.0.2@[0], r.1, final(self).v@, r.0.0),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.0.2@[0],
            ),
            admitted_ok(old(self).v@, r.0.2@[0]),
            unit_end(old(self).v@, r.0, final(self).v@),
            timer_left(old(self).v@, now, r.0, final(self).v@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            forall|c: ConnId| #[trigger] old(self).v@.slots.contains_key(c) && route_spec(old(self).v@.route, d@)
                == quic::route::SpecRoute::Existing(c) ==> (r.0.0 matches Some(x) ==> x == c),
            route_spec(old(self).v@.route, d@) is VersionNegotiation && crate::units::answers_only(old(self).v@, d@, from) ==> r.0.0 is None,
            calls_capped::<S, R>() && route_spec(old(self).v@.route, d@) is VersionNegotiation ==> final(b).asked() <= asked0
                + crate::units::m_answered(old(self).v@, d@, from),
            n0 - final(b).n() + crate::units_g::costs::x_told_all() <= x_datagram(d@.len() as nat, old(self).v@.size),
            calls_capped::<S, R>() ==> final(b).asked() <= asked0 + m_datagram(d@.len()),
            r.1 is Some ==> dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            r.1 is Some && calls_capped::<S, R>() ==> final(b).asked() + crate::mem_ask::m_told_all() <= asked0 + m_datagram(d@.len()),
    {
        proof {
            crate::units::lemma_m_answered(old(self).v@, d@, from);
            lemma_m_vn_room(d@.len());
        }
        let r = self.other_route(rt, d, from, now, rnd, io, Tracked(b));
        (r, None)
    }

    /// `routed`, where the table names slot `c`, which holds a connection.
    #[verifier::spinoff_prover]
    fn existing_routed(&mut self, c: usize, d: &[u8], from: Addr, now: u64, rnd: &mut Pool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        UnitOut,
        Option<(usize, usize)>,
    ))
        requires
            old(self).inv(),
            c < MAX_CONNS,
            old(self).slots@[c as int] is Some,
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            d@.len() <= MAX_RECV,
            old(b).n() + x_rt() >= x_datagram(d@.len() as nat, old(self).v@.size),
        ensures
            final(self).v@.hist == old(self).v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            dgram_pool(old(self).v@, d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).v@),
            r.0.0 matches Some(x) ==> x == c as u64,
            // RFC 9000 §10.3.1: who is to be told of a token behind another connection's ID (`Unit::Told`)
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) ==> told_note(old(self).v@, d@, from, r.0.2@[0], r.1, final(self).v@, r.0.0),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.0.2@[0],
            ),
            admitted_ok(old(self).v@, r.0.2@[0]),
            unit_end(old(self).v@, r.0, final(self).v@),
            timer_left(old(self).v@, now, r.0, final(self).v@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() + crate::units_g::costs::x_told_all() + x_rt() <= x_datagram(d@.len() as nat, old(self).v@.size),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_datagram(d@.len()),
            r.1 is Some ==> dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            r.1 is Some && calls_capped::<S, R>() ==> final(b).asked() + crate::mem_ask::m_told_all() <= old(b).asked() + m_datagram(d@.len()),
    {
        proof {
            lemma_unit_covers(d@.len() as nat, old(self).v@.size);
        }
        self.existing_told(c, d, from, now, rnd, Tracked(b))
    }

    /// `datagram`, where the table names no existing connection for `d`.
    #[verifier::spinoff_prover]
    fn other_route<I: Io>(&mut self, rt: Route, d: &[u8], from: Addr, now: u64, rnd: &mut Pool, io: &mut I, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            rt matches Route::Existing(c) ==> c >= MAX_CONNS || old(self).slots@[c as int] is None,
            route_spec(old(self).v@.route, d@) == rt@,
            d@.len() <= MAX_RECV,
            old(b).n() + x_rt() >= x_datagram(d@.len() as nat, old(self).v@.size),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(final(self).v@.hist),
            final(self).inv(),
            dgram_pool(old(self).v@, d@, old(rnd)@, final(rnd)@, r.1@, final(self).v@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) ==> told_note(old(self).v@, d@, from, r.2@[0], None, final(self).v@, r.0),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            timer_left(old(self).v@, now, r, final(self).v@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() + crate::units_g::costs::x_told_all() + x_rt() <= x_datagram(d@.len() as nat, old(self).v@.size),
            rt is VersionNegotiation && crate::units::answers_only(old(self).v@, d@, from) ==> r.0 is None,
            // a Version Negotiation's bytes are the lookup's: only a reset that an owner of the token takes asks then
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + (if rt is VersionNegotiation {
                if crate::units::answers_only(old(self).v@, d@, from) { 0nat } else { m_receive(d@.len()) + m_tail() } } else {
                m_datagram(d@.len()) }),
    {
        let ghost v0 = self.v@;
        let ghost p0 = rnd@;
        proof {
            lemma_drawn_refl(rnd@);
            lemma_unit_covers(d@.len() as nat, v0.size);
            assert(x_rt() >= PATH_SCAN + PAST_TOKEN + X_RESET && x_rt() >= PAST_TOKEN + X_RESET) by {
                quic::api::cost::lemma_conn_cost_values();
            }
            lemma_sent_push(v0.hist, Ev::Recv { now, from, bytes: d@ });
        }
        match rt {
            Route::Existing(_) => {
                let r = self.unrouted(Ghost(d@), from, now, Ghost(rand_of(rnd@)));
                proof {
                    lemma_dgram_left(v0, d@, now, p0, rnd@, r, self.v@);
                }
                r
            },
            Route::Reset(c) => self.reset_route(c, d, from, now, rnd, io, Tracked(b)),
            past => {
                proof {
                    assert(past@ == rfc_past_token(d@));
                }
                let r = self.by_owner(past, d, from, now, rnd, io, Tracked(b));
                proof {
                    lemma_dgram_left(v0, d@, now, p0, rnd@, r, self.v@);
                }
                r
            },
        }
    }

    /// `other_route`, for a datagram that the table gives to slot `c` by its token.
    #[verifier::spinoff_prover]
    fn reset_route<I: Io>(&mut self, c: u64, d: &[u8], from: Addr, now: u64, rnd: &mut Pool, io: &mut I, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::Reset(c),
            d@.len() <= MAX_RECV,
            old(b).n() + x_rt() >= x_datagram(d@.len() as nat, old(self).v@.size),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(final(self).v@.hist),
            final(self).inv(),
            dgram_pool(old(self).v@, d@, old(rnd)@, final(rnd)@, r.1@, final(self).v@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) ==> told_note(old(self).v@, d@, from, r.2@[0], None, final(self).v@, r.0),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            timer_left(old(self).v@, now, r, final(self).v@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() + crate::units_g::costs::x_told_all() + x_rt() <= x_datagram(d@.len() as nat, old(self).v@.size),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_datagram(d@.len()),
    {
        let ghost v0 = self.v@;
        let ghost p0 = rnd@;
        proof {
            lemma_drawn_refl(rnd@);
            lemma_unit_covers(d@.len() as nat, v0.size);
            assert(x_rt() >= PATH_SCAN + PAST_TOKEN + X_RESET && x_rt() >= PAST_TOKEN + X_RESET) by {
                quic::api::cost::lemma_conn_cost_values();
            }
            lemma_sent_push(v0.hist, Ev::Recv { now, from, bytes: d@ });
        }
        let r = if c < MAX_CONNS as u64 && self.slots[c as usize].is_some() {
            self.by_token(c as usize, d, from, now, rnd, io, Tracked(b))
        } else {
            self.unrouted(Ghost(d@), from, now, Ghost(rand_of(rnd@)))
        };
        proof {
            lemma_dgram_left(v0, d@, now, p0, rnd@, r, self.v@);
        }
        r
    }

    /// A datagram that the table gives to slot `c` by its token: a reset candidate for it where its connection takes the token from
    /// that address, else for the first that does, and with none the token counts for nothing: a new connection, Version
    /// Negotiation or nobody's, as without it (`shell_route`, RFC 9000 §10.3.1).
    #[verifier::spinoff_prover]
    fn by_token<I: Io>(&mut self, c: usize, d: &[u8], from: Addr, now: u64, rnd: &mut Pool, io: &mut I, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            c < MAX_CONNS,
            old(self).slots@[c as int] is Some,
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::Reset(c as u64),
            d@.len() <= MAX_RECV,
            old(b).n() >= TAKE_SCAN + OWNER_LOOKUP + PAST_TOKEN + x_adm(d@.len() as nat) + x_open(d@.len() as nat),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(final(self).v@.hist),
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            dgram_end(old(self).v@, now, r, final(self).v@, final(rnd)@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= TAKE_SCAN + OWNER_LOOKUP + PAST_TOKEN + x_adm(d@.len() as nat) + x_open(d@.len() as nat),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_datagram(d@.len()),
    {
        hide(route_spec);
        let ghost v0 = self.v@;
        proof {
            lemma_drawn_refl(rnd@);
            lemma_sent_push(self.v@.hist, Ev::Recv { now, from, bytes: d@ });
            lemma_envelope_values();
            lemma_rt_mono(0);
            lemma_m_vn_room(d@.len());
            lemma_route_reset(self.v@.route, d@, c as u64);
        }
        let tail = last16(d);
        match self.taking_path(c, &tail, &from, Ghost(d@), Tracked(b)) {
            Some(path) => {
                proof {
                    lemma_route_taken(v0, d@, from, c as u64);
                }
                self.reset(c, path, d, from, now, Tracked(b))
            },
            None => {
                let past = past_token(d, Tracked(b));
                self.by_owner(past, d, from, now, rnd, io, Tracked(b))
            },
        }
    }

    /// A datagram that names no connection ID of ours and that no connection of the table's takes by its token: a reset candidate for the first
    /// connection that takes it (two clients may give one token, and the table keeps one of them, and only until that one retires it or ends);
    /// with none, `past`, where it goes without the token (RFC 9000 §10.3.1: "tokens associated with the remote address").
    #[verifier::spinoff_prover]
    fn by_owner<I: Io>(&mut self, past: Route, d: &[u8], from: Addr, now: u64, rnd: &mut Pool, io: &mut I, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            past@ == rfc_past_token(d@),
            past is NewInitial || past is VersionNegotiation || past is Drop,
            not_named(old(self).v@, d@, from),
            d@.len() <= MAX_RECV,
            old(b).n() >= OWNER_LOOKUP + x_adm(d@.len() as nat) + x_open(d@.len() as nat),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(final(self).v@.hist),
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            dgram_end(old(self).v@, now, r, final(self).v@, final(rnd)@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= OWNER_LOOKUP + x_adm(d@.len() as nat) + x_open(d@.len() as nat),
            past is VersionNegotiation && crate::units::answers_only(old(self).v@, d@, from) ==> r.0 is None,
            // a Version Negotiation's bytes are the lookup's: only a reset that an owner of the token takes asks then
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + (if past is VersionNegotiation {
                if crate::units::answers_only(old(self).v@, d@, from) { 0nat } else { m_receive(d@.len()) + m_tail() } } else {
                m_datagram(d@.len()) }),
    {
        hide(route_spec);
        proof {
            reveal(crate::units::answers_only);
        }
        let ghost v0 = self.v@;
        proof {
            lemma_drawn_refl(rnd@);
            lemma_sent_push(self.v@.hist, Ev::Recv { now, from, bytes: d@ });
            lemma_envelope_values();
            lemma_rt_mono(0);
        }
        if d.len() >= MIN_SHORT_PACKET {
            let tail = last16(d);
            if let Some((j, path)) = self.token_owner(&tail, &from, Ghost(d@), Tracked(b)) {
                proof {
                    lemma_route_owner(v0, d@, from, j as u64);
                }
                return self.reset(j, path, d, from, now, Tracked(b));
            }
        }
        proof {
            lemma_route_past(v0, d@, from);
        }
        match past {
            Route::NewInitial => self.initial(d, from, now, rnd, io, Tracked(b)),
            Route::VersionNegotiation(v) => self.versions(v.as_slice(), Ghost(d@), from, now, Ghost(rand_of(rnd@)), io),
            _ => self.unmatched(d, from, now, rnd, io, Tracked(b)),
        }
    }

    /// The path of slot `c` on which its connection takes `tail` from `from`, if one does.
    #[verifier::spinoff_prover]
    fn taking_path(&self, c: usize, tail: &[u8; 16], from: &Addr, Ghost(d): Ghost<Seq<u8>>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<usize>)
        requires
            self.inv(),
            c < MAX_CONNS,
            self.slots@[c as int] is Some,
            d.len() >= 16,
            tail@ == d.subrange(d.len() - 16, d.len() as int),
            old(b).n() >= TAKE_SCAN,
        ensures
            old(b).n() - final(b).n() <= TAKE_SCAN,
            final(b).asked() <= old(b).asked(),
            self.v@.slots.contains_key(c as u64),
            r is Some == takes_token(self.v@.slots[c as u64], d, *from),
            r matches Some(p) ==> self.v@.slots[c as u64].addrs.contains_key(p as u64) && self.v@.slots[c as u64].addrs[p as u64] == *from
                && self.v@.slots[c as u64].q.v_conn_spec().v_reset_matches_on(tail@, p as u64),
    {
        proof {
            reveal(takes_token);
            assert(slot_ok(self.slots@[c as int]->Some_0, self.v@.slots[c as u64]));
        }
        let ghost s = self.v@.slots[c as u64];
        match &self.slots[c] {
            Some(g) => {
                proof {
                    g.q.lemma_wf();
                }
                let mut p: usize = 0;
                while p < MAX_PATHS
                    invariant
                        g.q.wf(),
                        g.q.view() == s.q,
                        self.v@.slots.contains_key(c as u64),
                        s == self.v@.slots[c as u64],
                        addrs_ok(g.addrs, s.addrs),
                        tail@ == d.subrange(d.len() - 16, d.len() as int),
                        p <= MAX_PATHS,
                        b.asked() <= old(b).asked(),
                        old(b).n() >= TAKE_SCAN,
                        TAKE_SCAN == MAX_PATHS * (ADDR_CMP + quic::api::conn::X_TAKES),
                        old(b).n() - b.n() <= p * (ADDR_CMP + quic::api::conn::X_TAKES),
                        forall|q: PathId| q < p && #[trigger] s.addrs.contains_key(q) && s.addrs[q] == *from ==> !s.q.h3s.conn.v_reset_matches_on(tail@, q),
                    decreases MAX_PATHS - p,
                {
                    proof {
                        lemma_step_within(p as nat, MAX_PATHS as nat, (ADDR_CMP + quic::api::conn::X_TAKES) as nat);
                    }
                    tick(Tracked(b), ADDR_CMP);
                    let here = match &g.addrs[p] {
                        Some(x) => addr_eq(x, from),
                        None => false,
                    };
                    proof {
                        assert(s.addrs.contains_key(p as u64) <==> g.addrs@[p as int] is Some);
                    }
                    if here && g.q.takes_reset(tail, p as PathId, Tracked(b)) {
                        proof {
                            reveal(takes_token);
                            assert(s.addrs.contains_key(p as u64) && s.addrs[p as u64] == *from);
                        }
                        return Some(p);
                    }
                    p += 1;
                }
                None
            },
            None => None,
        }
    }

    /// The first slot whose connection takes `tail` from `from`, and the path it does on: one lookup in the owners' set.
    #[verifier::spinoff_prover]
    fn token_owner(&self, tail: &[u8; 16], from: &Addr, Ghost(d): Ghost<Seq<u8>>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(usize, usize)>)
        requires
            self.inv(),
            d.len() >= 16,
            tail@ == d.subrange(d.len() - 16, d.len() as int),
            old(b).n() >= OWNER_LOOKUP,
        ensures
            old(b).n() - final(b).n() <= OWNER_LOOKUP,
            final(b).asked() <= old(b).asked(),
            r is None ==> forall|j: ConnId| !#[trigger] taker(self.v@, d, *from, j),
            r matches Some((j, p)) ==> j < MAX_CONNS && self.slots@[j as int] is Some && first_taker(self.v@, d, *from, j as u64)
                && self.v@.slots[j as u64].addrs.contains_key(p as u64) && self.v@.slots[j as u64].addrs[p as u64] == *from
                && self.v@.slots[j as u64].q.v_conn_spec().v_reset_matches_on(tail@, p as u64),
    {
        proof {
            reveal(super::owners::held_ok);
            assert(OWNER_LOOKUP == 11739 + TAKE_SCAN) by (compute);
            assert forall|j: ConnId| j < MAX_CONNS implies #[trigger] taker(self.v@, d, *from, j) == (self.slots@[j as int] matches Some(g)
                && takes_key(g, j, key_words(*from, tail@, j))) by {
                assert(self.v@.slots.contains_key(j) <==> self.slots@[j as int] is Some);
                if self.slots@[j as int] is Some {
                    assert(slot_ok(self.slots@[j as int]->Some_0, self.v@.slots[j]));
                    lemma_key_takes(self.slots@[j as int]->Some_0, self.v@.slots[j], j, d, *from);
                }
            }
        }
        let t = match &self.owners {
            Some(t) => t,
            None => {
                proof {
                    assert(false);
                }
                return None;
            },
        };
        match first_owner::<S>(t, from, tail, Ghost(self.slots@), Tracked(b)) {
            Some(j) => {
                let c = j as usize;
                proof {
                    assert(taker(self.v@, d, *from, j));
                    assert forall|i: ConnId| i < j implies !#[trigger] taker(self.v@, d, *from, i) by {
                        assert(taker(self.v@, d, *from, i) == (self.slots@[i as int] matches Some(g) && takes_key(g, i, key_words(*from, tail@, i))));
                    }
                }
                match self.taking_path(c, tail, from, Ghost(d), Tracked(b)) {
                    Some(p) => Some((c, p)),
                    None => {
                        proof {
                            assert(false);
                        }
                        None
                    },
                }
            },
            None => {
                proof {
                    assert forall|j: ConnId| !#[trigger] taker(self.v@, d, *from, j) by {
                        if j < MAX_CONNS {
                            assert(taker(self.v@, d, *from, j) == (self.slots@[j as int] matches Some(g) && takes_key(g, j, key_words(*from, tail@, j))));
                        }
                    }
                }
                None
            },
        }
    }

    /// A datagram that names no connection and opens none: the Stateless Reset for its connection ID, or nothing
    /// (`unmatched_ok`, RFC 9000 §10.3). The reset's unpredictable bits are the pool's ServerHello random, which this unit
    /// sends in no other place: none of the pool's secrets.
    #[verifier::spinoff_prover]
    fn unmatched<I: Io>(
        &mut self,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &Pool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            shell_route(old(self).v@, d@, from) == quic::route::SpecRoute::Drop,
            d@.len() <= MAX_RECV,
            old(b).n() >= X_RESET,
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(rnd@), r.2@[0]),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            dgram_end(old(self).v@, now, r, final(self).v@, rnd@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= X_RESET,
            final(b).asked() <= old(b).asked() + 0x100,
    {
        let ghost v0 = self.v@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        let bits = slice_subrange(array_as_slice(&rnd.open), 3 * RAND_LEN, SPARE_OFF);
        proof {
            // the reset, at most `RESET_MAX` bytes
            b.ask(0x100);
        }
        let (a, Ghost(w)) = self.rst.answer(d, bits);
        tick(Tracked(b), X_RESET);
        assert(w <= X_RESET);
        proof {
            lemma_sent_push(v0.hist, Ev::Recv { now, from, bytes: d@ });
            let rest = rnd@.subrange(crate::io::OPEN_LEN as int, RAND_POOL as int);
            assert(bits@ =~= rnd@.subrange(3 * RAND_LEN as int, SPARE_OFF as int));
            lemma_reset_open(self.rst.key(), d@, bits@, rest);
            assert(rand_of(rnd@).tls == bits@ + rest);
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            lemma_slots_at(v0);
            self.lemma_slots_inv();
            lemma_unissued::<S>(v0, d@);
        }
        match a {
            None => self.no_slot(Ghost(recv)),
            Some(p) => {
                let ok = io.send(p.as_slice(), from);
                let ghost h = recv.push(Ev::Sent { now, to: from, bytes: p@, ok });
                proof {
                    lemma_sent_push(recv, Ev::Sent { now, to: from, bytes: p@, ok });
                    assert(h.take(v0.hist.len() as int) =~= v0.hist);
                    assert(h.take(recv.len() as int) =~= recv);
                }
                self.no_slot(Ghost(h))
            },
        }
    }

    /// Datagram `d` routed to a slot that holds no connection, dropped (RFC 9000 §5.2: it matches none).
    #[verifier::spinoff_prover]
    fn unrouted(&mut self, Ghost(d): Ghost<Seq<u8>>, from: Addr, now: u64, Ghost(rnd): Ghost<SpecRand>) -> (r: UnitOut)
        requires
            old(self).inv(),
            match route_spec(old(self).v@.route, d) {
                quic::route::SpecRoute::Existing(c) | quic::route::SpecRoute::Reset(c) => c >= MAX_CONNS
                    || old(self).slots@[c as int] is None,
                _ => false,
            },
        ensures
            final(self).v@.hist == old(self).v@.hist.push(Ev::Recv { now, from, bytes: d }),
            final(self).inv(),
            dispatch_ok(old(self).v@, d, from, now, rnd, r.2@[0]),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            forall|p: Seq<u8>| #[trigger] dgram_end(old(self).v@, now, r, final(self).v@, p),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
    {
        let ghost v0 = self.v@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d });
        proof {
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            match route_spec(v0.route, d) {
                quic::route::SpecRoute::Existing(c) | quic::route::SpecRoute::Reset(c) => {
                    if v0.slots.contains_key(c) {
                        assert(self.slots@[c as int] is Some);
                    }
                },
                _ => {},
            }
            // the table's IDs name slots there are (`routes_ok`), so no ID sends a datagram here
            if let quic::route::SpecRoute::Existing(c) = route_spec(v0.route, d) {
                let h = quic::header::rfc_header(d, quic::cid::LOCAL_CID_LEN as nat);
                assert(quic::route::header_owner(h, v0.route) == Some(c));
                let k = match h {
                    Some(quic::header::SpecHeader::Long { dcid, .. }) => dcid,
                    Some(quic::header::SpecHeader::Short { dcid, .. }) => dcid,
                    _ => arbitrary(),
                };
                assert(find_key(v0.route.cids, k) == Some(c));
                assert(v0.slots.contains_key(c)) by {
                    assert(super::routes::routes_ok::<S>(v0.slots, v0.route));
                    reveal(super::routes::routes_ok);
                    let v = SpecServer { slots: v0.slots, route: v0.route, ..arbitrary() };
                    assert(find_key(v.route.cids, k) == Some(c));
                }
                assert(false);
            }
        }
        self.no_slot(Ghost(recv))
    }

    /// Datagram `d` of a version we do not speak, answered with the Version Negotiation packet `v`.
    #[verifier::spinoff_prover]
    fn versions<I: Io>(&mut self, v: &[u8], Ghost(d): Ghost<Seq<u8>>, from: Addr, now: u64, Ghost(rnd): Ghost<SpecRand>, io: &mut I)
        -> (r: UnitOut)
        requires
            old(self).inv(),
            shell_route(old(self).v@, d, from) == quic::route::SpecRoute::VersionNegotiation(v@),
        ensures
            r.0 is None,
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            dispatch_ok(old(self).v@, d, from, now, rnd, r.2@[0]),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            forall|p: Seq<u8>| #[trigger] dgram_end(old(self).v@, now, r, final(self).v@, p),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
    {
        let ghost v0 = self.v@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d });
        let ok = io.send(v, from);
        let ghost h = recv.push(Ev::Sent { now, to: from, bytes: v@, ok });
        proof {
            lemma_sent_push(v0.hist, Ev::Recv { now, from, bytes: d });
            lemma_sent_push(recv, Ev::Sent { now, to: from, bytes: v@, ok });
            assert(h.take(v0.hist.len() as int) =~= v0.hist);
            assert(h.take(recv.len() as int) =~= recv);
        }
        self.no_slot(Ghost(h))
    }

    /// `receive`, and `passes` of what it left: a fn of its own, for what `receive` ensures is much for its caller to carry along.
    #[verifier::spinoff_prover]
    fn receive_judged(g: &mut SlotG<S>, d: &[u8], p: usize, now: u64, rr: &quictls::glue::Rand, spare: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        CapVec<AppEvent>, bool))
        requires
            old(g).q.wf(),
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + 3 * x_q(0),
        ensures
            final(g).q.wf(),
            final(g).addrs == old(g).addrs,
            final(g).hshake == old(g).hshake,
            r.0.wf(),
            r.0.cap() <= quictls::api_spec::qs_step::qs_ev_cap(),
            quictls::api_spec::qs_step::receive_step(old(g).q.view(), d@, p as u64, now, qs_rand(*rr), final(g).q.view(), r.0@),
            !spare ==> quictls::api_spec::qs_step::stash_kept(old(g).q.view(), d@, p as u64, now, qs_rand(*rr), final(g).q.view(), r.0@),
            spare ==> final(g).q.view().stash is None,
            r.1 == (crate::told_token::took_none(old(g).q.view(), final(g).q.view()) && final(g).q.view().stash is None),
            old(b).n() - final(b).n() + SHELL_OPS <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + 3 * x_q(0),
            S::capped() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len()),
    {
        let g = g;
        let ghost q0 = g.q.view();
        proof {
            g.q.lemma_wf();
            lemma_q_le(
                d@.len() + quictls::api::qs_events(q0),
                d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat,
                g.q.mem_len(),
            );
            lemma_q_le(0, 0, g.q.mem_len());
        }
        let m0 = g.q.taken_mark(Tracked(b));
        let (ev, shut) = g.q.receive(d, p as u64, now, rr, spare, Tracked(b));
        proof {
            g.q.lemma_wf();
            lemma_q_le(0, 0, g.q.mem_len());
        }
        let passed = passes(&g.q, m0, shut, Ghost(q0), Ghost(d@), Ghost(p as u64), Ghost(now), Ghost(qs_rand(*rr)), Ghost(ev@), Tracked(b));
        (ev, passed)
    }

    /// `existing`'s delivery once path `p` is chosen and the pool drawn fresh: `receive` on slot `c` (`g`, out of the
    /// table), the path recorded, then `finish`.
    #[verifier::spinoff_prover]
    fn deliver(
        &mut self,
        c: usize,
        g: SlotG<S>,
        p: usize,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &Pool,
        Ghost(a): Ghost<Self>,
        spare: bool,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (UnitOut, bool))
        requires
            spared(a.v@, d@, from, spare),
            a.inv(),
            c < MAX_CONNS,
            a.slots@[c as int] == Some(g),
            old(self).slots@ == a.slots@.update(c as int, None),
            super::owners::held_ok(old(self).owners, old(self).slots@),
            old(self).cfg == a.cfg && old(self).tp == a.tp && old(self).names == a.names && old(self).adm == a.adm && old(self).stop == a.stop && old(self).rst == a.rst && old(self).route == a.route && old(self).timers == a.timers,
            old(self).v == a.v && old(self).backlog == a.backlog && old(self).free == a.free && old(self).hs == a.hs,
            route_spec(a.v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            d@.len() <= MAX_RECV,
            p < MAX_PATHS && path_free(g.addrs, from, p as int),
            fresh_pool(rnd@, a.v@.route, None) || own_ranges(rnd@, quictls::drawn::draws_of(a.v@.slots[c as u64].q)),
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + 4 * x_q(0) + x_back(),
        ensures
            final(self).v@.hist == a.v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            settled(r.0.2@[0], c as u64),
            r.1 == passed_by(a.v@, c as u64, from, r.0.2@[0]),
            dispatch_ok(a.v@, d@, from, now, rand_of(rnd@), r.0.2@[0]),
            admitted_ok(a.v@, r.0.2@[0]),
            unit_end(a.v@, r.0, final(self).v@),
            timer_left(a.v@, now, r.0, final(self).v@),
            r.0.1@ == c as u64,
            cids_in(a.v@.route, final(self).v@.route, dgram_ids(rnd@, a.v@.route)),
            ring_grew(a.v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() + SHELL_OPS <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + 4 * x_q(0) + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len()) + m_tail(),
    {
        hide(m_receive);
        let ghost v0 = a.v@;
        let ghost cc = c as u64;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        let ghost s0 = v0.slots[cc];
        let mut g = g;
        proof {
            assert(v0.slots.contains_key(cc));
            assert(slot_ok(a.slots@[c as int]->Some_0, s0));
        }
        let rr = pool_rand(rnd);
        let ghost q0 = g.q.view();
        let (ev, passed) = Self::receive_judged(&mut g, d, p, now, &rr, spare, Tracked(b));
        let ghost qr = g.q.view();
        let ghost ks = dgram_ids(rnd@, v0.route);
        proof {
            assert(qs_rand(rr) == rand_of(rnd@));
            lemma_receive_pre::<S>(v0, cc, g.q.view(), d@, p as u64, now, rnd@, ev@, from, spare);
        }
        let Ghost(sl) = record(&mut g, p, from, Ghost(s0), Tracked(b));
        let ghost base0 = SpecServer { slots: v0.slots.insert(cc, sl), hist: recv, ..v0 };
        proof {
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            lemma_dgram_holed(a, *self, c, g, sl, base0, recv);
        }
        proof {
            g.q.lemma_wf();
            lemma_q_le(0, 0, g.q.mem_len());
        }
        let ghost ev0 = ev@;
        let r = self.finish(c, g, false, ev, Ghost(a), Ghost(base0), Ghost(ks), Tracked(b));
        proof {
            assert(timer_left(v0, now, r, self.v@));
            assert(q0 == s0.q);
            lemma_routes_own::<S>(v0, d@, cc);
            lemma_delivered(v0, r.2@[0], cc, d@, from, p as u64, now, rand_of(rnd@), sl, ev0, passed);
        }
        (r, passed)
    }

    /// Who is to be told of datagram `d` from `from`, whose first bytes name `c`, and on which path: `told_pair` in exec (the first connection
    /// that takes its last 16 bytes, RFC 9000 §10.3.1).
    #[verifier::spinoff_prover]
    fn owner_to_tell(&self, c: usize, d: &[u8], from: &Addr, Tracked(b): Tracked<&mut Budget>) -> (r: (Option<(usize, usize)>, bool))
        requires
            self.inv(),
            c < MAX_CONNS,
            self.slots@[c as int] is Some,
            route_spec(self.v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            old(b).n() >= x_rt() + x_take_scan() + 2 * x_q(0) + quic::api::cost::x_conn(0),
        ensures
            old(b).n() - final(b).n() <= x_rt() + x_take_scan() + 2 * x_q(0) + quic::api::cost::x_conn(0),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked(),
            r.1 == (crate::told_token::told_pair(self.v@, d@, *from) is Some),
            match r.0 {
                Some((j, path)) => crate::told_token::told_pair(self.v@, d@, *from) == Some((c as u64, j as u64)) && j < MAX_CONNS && d@.len() >= 21
                    && self.v@.slots[j as u64].addrs.contains_key(path as u64) && self.v@.slots[j as u64].addrs[path as u64] == *from
                    && crate::theorem::conn_open(self.v@.slots[j as u64].q)
                    && self.v@.slots[j as u64].q.v_conn_spec().v_reset_matches_on(d@.subrange(d@.len() - 16, d@.len() as int), path as u64)
                    && self.v@.slots[j as u64].q.h3s.conn.v_events_spec().len() == 0 && crate::theorem::none_waiting(self.v@.slots[j as u64].q),
                None => crate::told_token::told_pair(self.v@, d@, *from) matches Some((x, y)) ==> self.v@.slots.contains_key(y)
                    && (self.v@.slots[y].q.h3s.conn.v_events_spec().len() > 0 || !crate::theorem::none_waiting(self.v@.slots[y].q)),
            },
    {
        let ghost v0 = self.v@;
        proof {
            self.route.lemma_wf();
            lemma_route_size(self.route.view());
            assert(self.route.view() == v0.route);
        }
        if d.len() < 21 {
            return (None, false);
        }
        proof {
            lemma_owner_room();
        }
        let tail = last16(d);
        let (j, path) = match self.token_owner(&tail, from, Ghost(d@), Tracked(b)) {
            Some(o) => o,
            None => {
                proof {
                    assert(token_owner(v0, d@, *from) is None) by {
                        reveal(token_owner);
                    }
                }
                return (None, false);
            },
        };
        proof {
            assert(token_owner(v0, d@, *from) == Some(j as u64)) by {
                lemma_owner_is(v0, d@, *from, j as u64);
            }
        }
        if j == c {
            return (None, false);
        }
        let g = match &self.slots[j] {
            None => {
                proof {
                    assert(false);
                }
                return (None, false);
            },
            Some(g) => g,
        };
        let ghost sl = v0.slots[j as u64];
        proof {
            g.q.lemma_wf();
            assert(slot_ok(self.slots@[j as int]->Some_0, sl));
            lemma_q_le(0, 0, g.q.mem_len());
        }
        if !g.q.is_open(Tracked(b)) {
            return (None, false);
        }
        proof {
            reveal(holds_addr);
            assert(sl.addrs.contains_key(path as u64) && sl.addrs[path as u64] == *from);
            assert(crate::told_token::told_pair(v0, d@, *from) == Some((c as u64, j as u64)));
        }
        if g.q.events_waiting(Tracked(b)) {
            return (None, true);
        }
        if g.q.has_records(Tracked(b)) {
            return (None, true);
        }
        proof {
            let t = d@.subrange(d@.len() - 16, d@.len() as int);
            assert(tail@ == t);
            reveal(holds_addr);
            assert(sl.addrs.contains_key(path as u64) && sl.addrs[path as u64] == *from);
        }
        (Some((j, path)), true)
    }

    /// `existing`, and who is to be told of the datagram afterwards (`told_note`).
    #[verifier::spinoff_prover]
    fn existing_told(&mut self, c: usize, d: &[u8], from: Addr, now: u64, rnd: &mut Pool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        UnitOut,
        Option<(usize, usize)>,
    ))
        requires
            old(self).inv(),
            c < MAX_CONNS,
            old(self).slots@[c as int] is Some,
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + quictls::api::mem_qs() + x_rt() + x_take_scan() + 7 * x_q(0) + quic::api::cost::x_conn(0)
                + x_draw() + x_finish(),
        ensures
            final(self).v@.hist == old(self).v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            r.0.0 matches Some(x) ==> x == c,
            dgram_pool(old(self).v@, d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).v@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            told_note(old(self).v@, d@, from, r.0.2@[0], r.1, final(self).v@, r.0.0),
            admitted_ok(old(self).v@, r.0.2@[0]),
            unit_end(old(self).v@, r.0, final(self).v@),
            timer_left(old(self).v@, now, r.0, final(self).v@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + x_rt() + x_take_scan() + 7 * x_q(0) + quic::api::cost::x_conn(0)
                + x_draw() + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len()) + m_tail(),
            calls_capped::<S, R>() ==> final(b).asked() + crate::mem_ask::m_told_all() <= old(b).asked() + m_datagram(d@.len()),
    {
        hide(told_note);
        proof {
            crate::mem_ask::lemma_m_told_room(d@.len() as nat);
        }
        let ghost v0 = self.v@;
        let (tell, spare) = self.owner_to_tell(c, d, &from, Tracked(b));
        assert(spared(v0, d@, from, spare)) by {
            reveal(spared);
        }
        let (r, passed) = self.existing(c, d, from, now, rnd, spare, Tracked(b));
        assert(calls_capped::<S, R>() ==> b.asked() <= old(b).asked() + m_receive(d@.len()) + m_tail());
        assert(self.inv() && self.v@.hist == v0.hist.push(Ev::Recv { now, from, bytes: d@ }));
        proof {
            reveal(passed_by);
        }
        let note = if passed {
            tell
        } else {
            None
        };
        proof {
            lemma_told_note(v0, d@, from, r.2@[0], self.v@, c, r.0, tell, passed);
        }
        (r, note)
    }

    /// The route names existing slot `c`: `receive` on the path `from` takes, or nothing when every path holds
    /// another address.
    #[verifier::spinoff_prover]
    fn existing(
        &mut self,
        c: usize,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        spare: bool,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (UnitOut, bool))
        requires
            spared(old(self).v@, d@, from, spare),
            old(self).inv(),
            c < MAX_CONNS,
            old(self).slots@[c as int] is Some,
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + 5 * x_q(0) + quictls::api::mem_qs() + x_draw() + x_finish(),
        ensures
            final(self).v@.hist == old(self).v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            r.0.0 matches Some(x) ==> x == c,
            settled(r.0.2@[0], c as u64),
            r.1 == passed_by(old(self).v@, c as u64, from, r.0.2@[0]),
            units_frame(old(self).v@, final(self).v@, Some(c as u64)),
            dgram_pool(old(self).v@, d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).v@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            admitted_ok(old(self).v@, r.0.2@[0]),
            unit_end(old(self).v@, r.0, final(self).v@),
            timer_left(old(self).v@, now, r.0, final(self).v@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat)
                + 5 * x_q(0) + x_draw() + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len()) + m_tail(),
    {
        hide(m_receive);
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost cc = c as u64;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        proof {
            assert(v0.slots.contains_key(cc));
            quictls::api::lemma_qs_cost_values();
        }
        let tmp = self.take_slot(c, Tracked(b));
        let mut g = match tmp {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                return (self.no_slot(Ghost(recv)), false);
            },
        };
        let ghost s0 = v0.slots[cc];
        match path_for(&g.addrs, &from, Tracked(b)) {
            None => self.existing_full(c, g, d, from, now, rnd, Ghost(a), Tracked(b)),
            Some(p) => self.existing_on(c, g, p, d, from, now, rnd, Ghost(a), spare, Tracked(b)),
        }
    }

    /// `existing`, where every path of slot `c` holds another address.
    #[verifier::spinoff_prover]
    fn existing_full(
        &mut self,
        c: usize,
        g: SlotG<S>,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        Ghost(a): Ghost<Self>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (UnitOut, bool))
        requires
            a.inv(),
            c < MAX_CONNS,
            a.slots@[c as int] == Some(g),
            old(self).slots@ == a.slots@.update(c as int, None),
            super::owners::held_ok(old(self).owners, old(self).slots@),
            old(self).cfg == a.cfg && old(self).tp == a.tp && old(self).names == a.names && old(self).adm == a.adm && old(self).stop == a.stop && old(self).rst == a.rst && old(self).route == a.route && old(self).timers == a.timers,
            old(self).v == a.v && old(self).backlog == a.backlog && old(self).free == a.free && old(self).hs == a.hs,
            route_spec(a.v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            d@.len() <= MAX_RECV,
            path_astray(g.addrs, from) || forall|q: int| 0 <= q < MAX_PATHS ==> #[trigger] g.addrs@[q] is Some && g.addrs@[q] != Some(from),
            old(b).n() >= x_q(0) + X_OWN + 1,
        ensures
            final(self).v@.hist == a.v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            r.0.0 matches Some(x) ==> x == c,
            settled(r.0.2@[0], c as u64),
            r.1 == passed_by(a.v@, c as u64, from, r.0.2@[0]),
            units_frame(a.v@, final(self).v@, Some(c as u64)),
            dgram_pool(a.v@, d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).v@),
            dispatch_ok(a.v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            admitted_ok(a.v@, r.0.2@[0]),
            unit_end(a.v@, r.0, final(self).v@),
            timer_left(a.v@, now, r.0, final(self).v@),
            ring_grew(a.v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat)
                + 4 * x_q(0) + x_draw() + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len()) + m_tail(),
    {
        hide(m_receive);
        proof {
            reveal(passed_by);
        }
        let ghost v0 = a.v@;
        let ghost cc = c as u64;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        let ghost s0 = v0.slots[cc];
        proof {
            assert(v0.slots.contains_key(cc));
            quictls::api::lemma_qs_cost_values();
        }
                proof {
                    assert(slot_ok(a.slots@[c as int]->Some_0, s0));
                    assert(addrs_ok(g.addrs, s0.addrs));
                    lemma_full(g.addrs, s0, from);
                }
                proof {
                    assert(slot_ok(a.slots@[c as int]->Some_0, s0));
                    g.q.lemma_wf();
                    lemma_q_le(0, 0, g.q.mem_len());
                }
                let ghost q1 = g.q.view();
                let r = self.unserved(c, g, Ghost(a), Ghost(recv), Tracked(b));
                proof {
                    assert(dgram_end(v0, now, r, self.v@, rnd@));
                    assert(r.2@[0].slots[cc] == s0 && q1 == s0.q);
                    assert(r.0 is None);
                }
                proof {
                    assert(passed_by(v0, cc, from, r.2@[0])) by {
                        reveal(passed_by);
                        assert(quictls::told_marks::none_taken(s0.q.log, s0.q.log));
                    }
                }
                (r, true)
    }

    /// `existing`, on the path `p` that `from` takes.
    #[verifier::spinoff_prover]
    fn existing_on(
        &mut self,
        c: usize,
        g: SlotG<S>,
        p: usize,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        Ghost(a): Ghost<Self>,
        spare: bool,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (UnitOut, bool))
        requires
            spared(a.v@, d@, from, spare),
            a.inv(),
            c < MAX_CONNS,
            a.slots@[c as int] == Some(g),
            old(self).slots@ == a.slots@.update(c as int, None),
            super::owners::held_ok(old(self).owners, old(self).slots@),
            old(self).cfg == a.cfg && old(self).tp == a.tp && old(self).names == a.names && old(self).adm == a.adm && old(self).stop == a.stop && old(self).rst == a.rst && old(self).route == a.route && old(self).timers == a.timers,
            old(self).v == a.v && old(self).backlog == a.backlog && old(self).free == a.free && old(self).hs == a.hs,
            route_spec(a.v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            d@.len() <= MAX_RECV,
            p < MAX_PATHS && path_free(g.addrs, from, p as int),
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + 5 * x_q(0) + x_draw() + x_finish(),
        ensures
            final(self).v@.hist == a.v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            r.0.0 matches Some(x) ==> x == c,
            settled(r.0.2@[0], c as u64),
            r.1 == passed_by(a.v@, c as u64, from, r.0.2@[0]),
            units_frame(a.v@, final(self).v@, Some(c as u64)),
            dgram_pool(a.v@, d@, old(rnd)@, final(rnd)@, r.0.1@, final(self).v@),
            dispatch_ok(a.v@, d@, from, now, rand_of(final(rnd)@), r.0.2@[0]),
            admitted_ok(a.v@, r.0.2@[0]),
            unit_end(a.v@, r.0, final(self).v@),
            timer_left(a.v@, now, r.0, final(self).v@),
            ring_grew(a.v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() + SHELL_OPS <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat)
                + 5 * x_q(0) + x_draw() + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len()) + m_tail(),
    {
        hide(m_receive);
        proof {
            reveal(passed_by);
        }
        let ghost v0 = a.v@;
        let ghost cc = c as u64;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        let ghost s0 = v0.slots[cc];
        proof {
            assert(v0.slots.contains_key(cc));
            quictls::api::lemma_qs_cost_values();
        }
                let ghost p0 = rnd@;
                let ghost own = quictls::drawn::draws_of(s0.q);
                let none: Option<Vec<u8>> = None;
                let fresh = draw(rnd, &self.route, &none, Tracked(b));
                if !fresh {
                    // no fresh IDs to give: the datagram is received all the same, and its connection issues none
                    let ghost p1 = rnd@;
                    proof {
                        assert(slot_ok(a.slots@[c as int]->Some_0, s0));
                    }
                    lend_own(&g.q, rnd, Ghost(v0.route), Ghost(p0), Tracked(b));
                    proof {
                        assert(lent_to(v0, d@, p0, rnd@));
                    }
                }
                let r = self.deliver(c, g, p, d, from, now, rnd, Ghost(a), spare, Tracked(b));
                proof {
                    if fresh {
                        lemma_cids_drawn(v0.route, self.v@.route, rnd@, N_RANGES as int);
                    } else {
                        assert(cids_drawn(v0.route, self.v@.route, p0, N_RANGES as int));
                    }
                    assert(r.0.0 matches Some(x) ==> x == c);
                }
                r
    }

    /// Slot `c` back as `take_slot` found it, the datagram dropped: only the history moves (`no_slot`).
    #[verifier::spinoff_prover]
    fn unserved(&mut self, c: usize, g: SlotG<S>, Ghost(a): Ghost<Self>, Ghost(h): Ghost<Seq<Ev>>, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            a.inv(),
            c < MAX_CONNS,
            a.slots@[c as int] == Some(g),
            old(self).slots@ == a.slots@.update(c as int, None),
            super::owners::held_ok(old(self).owners, old(self).slots@),
            old(self).cfg == a.cfg && old(self).tp == a.tp && old(self).names == a.names && old(self).adm == a.adm && old(self).stop == a.stop && old(self).rst == a.rst && old(self).route == a.route && old(self).timers == a.timers,
            old(self).v == a.v && old(self).backlog == a.backlog && old(self).free == a.free && old(self).hs == a.hs,
            a.v@.hist.is_prefix_of(h),
            old(b).n() >= X_OWN + 1,
        ensures
            r.0 is None,
            final(self).inv(),
            final(self).v@ == (SpecServer { hist: h, ..a.v@ }),
            r.2@ == seq![final(self).v@],
            r.0 is None,
            unit_end(a.v@, r, final(self).v@),
            forall|t: u64, p: Seq<u8>| #[trigger] dgram_end(a.v@, t, r, final(self).v@, p),
            ring_grew(a.v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= X_OWN + 1,
            final(b).asked() <= old(b).asked(),
    {
        proof {
            assert(slot_ok(a.slots@[c as int]->Some_0, a.v@.slots[c as u64])) by {
                assert(a.v@.slots.contains_key(c as u64));
            }
        }
        self.set_slot(c, Some(g), Tracked(b));
        proof {
            assert(self.slots@ =~= a.slots@);
            assert(h.take(a.v@.hist.len() as int) =~= a.v@.hist);
        }
        self.no_slot(Ghost(h))
    }

    /// A client Initial that matches no connection: its token checked and the admission decided (`initial_adm`,
    /// `AdmissionApi::decide`) before any connection is made; then a close, a Retry, or `open`.
    #[verifier::spinoff_prover]
    fn initial<I: Io>(
        &mut self,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            shell_route(old(self).v@, d@, from) == quic::route::SpecRoute::NewInitial,
            d@.len() <= MAX_RECV,
            old(b).n() >= x_adm(d@.len() as nat) + x_open(d@.len() as nat),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            dgram_end(old(self).v@, now, r, final(self).v@, final(rnd)@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_adm(d@.len() as nat) + x_open(d@.len() as nat),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_datagram(d@.len()),
    {
        hide(m_accept);
        proof {
            lemma_drawn_refl(rnd@);
            crate::theorem::lemma_new_initial(self.v@, d@, from);
            lemma_od_fresh(d@, self.v@.route);
            lemma_sent_push(self.v@.hist, Ev::Recv { now, from, bytes: d@ });
            quic::api::cost::lemma_conn_cost_values();
            lemma_envelope_values();
        }
        proof {
            lemma_dcid_room(d@.len());
        }
        let (p, Ghost(w)) = initial_parts(d);
        proof {
            b.ask(d@.len());
        }
        // The header's parse, `c_header(d)`: out of the Retry's share of `x_adm`, or on a Retry out of `open_conn`'s `x_q`.
        tick(Tracked(b), d.len() as u64 + 24);
        assert(w <= d.len() + 24);
        let p = match p {
            Some(p) => p,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(self.v@.hist));
            },
        };
        let (a, t) = gate(self, &p, Ghost(d@), &from, now, Tracked(b));
        let stale = match &t {
            Token::Stale => true,
            _ => false,
        };
        if self.stop {
            return self.refuse_initial(p, Ghost(d@), from, now, Ghost(rand_of(rnd@)), stale, io, Tracked(b));
        }
        match a {
            Admission::Refuse => self.refuse_initial(p, Ghost(d@), from, now, Ghost(rand_of(rnd@)), stale, io, Tracked(b)),
            Admission::Retry => self.retry(&p, Ghost(d@), from, now, rnd, io, Tracked(b)),
            Admission::New => {
                if self.hs >= RETRY_THRESHOLD {
                    return self.refuse_initial(p, Ghost(d@), from, now, Ghost(rand_of(rnd@)), stale, io, Tracked(b));
                }
                match t {
                    Token::Valid(o) => {
                        proof {
                            // the copies of the parameters' connection IDs
                            b.ask(0x100);
                        }
                        let tp = retry_params(&self.tp, o);
                        self.open_conn(d, p.dcid, from, now, rnd, Some(tp), Tracked(b))
                    },
                    _ => self.open_conn(d, p.dcid, from, now, rnd, None, Tracked(b)),
                }
            },
        }
    }

    /// Client Initial `d` refused with a close (`refused_sent`): it stops, its admission refuses, or there are
    /// `RETRY_THRESHOLD` handshakes.
    #[verifier::spinoff_prover]
    fn refuse_initial<I: Io>(
        &mut self,
        p: InitialParts,
        Ghost(d): Ghost<Seq<u8>>,
        from: Addr,
        now: u64,
        Ghost(rnd): Ghost<SpecRand>,
        stale: bool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            shell_route(old(self).v@, d, from) == quic::route::SpecRoute::NewInitial,
            initial_of(d) == Some((p.dcid@, p.scid@, p.token@)),
            p.dcid@.len() <= 20 && p.scid@.len() <= 20,
            stale == token_of(old(self).v@, d, from, now) is Stale,
            ({
                let a = initial_adm(old(self).v@, d, from, now);
                old(self).v@.stop || a is Refuse || a is New && handshakes(old(self).v@).len() >= RETRY_THRESHOLD
            }),
            old(self).v@.slots.dom().len() <= MAX_CONNS,
            old(b).n() >= x_refusal(),
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            dispatch_ok(old(self).v@, d, from, now, rnd, r.2@[0]),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            forall|q: Seq<u8>| #[trigger] dgram_end(old(self).v@, now, r, final(self).v@, q),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_refusal(),
            final(b).asked() <= old(b).asked() + 0x8000,
    {
        hide(token_check);
        hide(allowed_refuse_err);
        hide(route_spec);
        hide(dispatch_ok);
        hide(admitted_ok);
        hide(initial_adm);
        let ghost v0 = self.v@;
        let ghost ids = (p.dcid@, p.scid@, p.token@);
        let InitialParts { dcid, scid, .. } = p;
        let (Ghost(pkt), ok) = send_refusal(dcid, scid, stale, from, io, Tracked(b));
        let r = self.record_refusal(Ghost(d), from, now, Ghost(pkt), ok);
        proof {
            assert(shell_route(v0, d, from) == quic::route::SpecRoute::NewInitial);
            assert(initial_of(d) == Some(ids));
            assert(ids.0.len() <= 20 && ids.1.len() <= 20);
            assert(stale == token_of(v0, d, from, now) is Stale);
            assert(v0.stop || initial_adm(v0, d, from, now) is Refuse || initial_adm(v0, d, from, now) is New && handshakes(v0).len() >= RETRY_THRESHOLD);
            assert(v0.slots.dom().len() <= MAX_CONNS);
            assert(pkt == rfc_refusal(ids.0, ids.1, refusal_code(stale)));
            assert(unissued(v0, ids.0));
            assert(pkt.len() == 30 + ids.0.len() + ids.1.len());
            assert(r.2@[0] == (SpecServer { hist: v0.hist.push(Ev::Recv { now, from, bytes: d }).push(Ev::Sent { now, to: from, bytes: pkt, ok }), ..v0 }));
            lemma_refuse_done(v0, r.2@[0], d, from, now, rnd, stale, ids, pkt, ok);
        }
        r
    }

    /// The receive and the send of an answer to an Initial (a close or a Retry) in the history, the table as it was.
    #[verifier::spinoff_prover]
    fn record_refusal(&mut self, Ghost(d): Ghost<Seq<u8>>, from: Addr, now: u64, Ghost(pkt): Ghost<Seq<u8>>, ok: bool)
        -> (r: UnitOut)
        requires
            old(self).inv(),
            shell_route(old(self).v@, d, from) == quic::route::SpecRoute::NewInitial,
        ensures
            unissued(old(self).v@, initial_of(d)->Some_0.0),
            final(self).inv(),
            final(self).v@ == (SpecServer {
                hist: old(self).v@.hist.push(Ev::Recv { now, from, bytes: d }).push(
                    Ev::Sent { now, to: from, bytes: pkt, ok },
                ),
                ..old(self).v@
            }),
            sent_of(final(self).v@.hist) == sent_of(old(self).v@.hist).push(went(from, pkt, ok)),
            r.2@[0] == (SpecServer {
                hist: old(self).v@.hist.push(Ev::Recv { now, from, bytes: d }).push(
                    Ev::Sent { now, to: from, bytes: pkt, ok },
                ),
                ..old(self).v@
            }),
            unit_end(old(self).v@, r, final(self).v@),
            forall|q: Seq<u8>| #[trigger] dgram_end(old(self).v@, now, r, final(self).v@, q),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
    {
        let ghost v0 = self.v@;
        let ghost h;
        proof {
            self.route.lemma_wf();
            lemma_slots_at(v0);
            self.lemma_slots_inv();
            crate::theorem::lemma_new_initial(v0, d, from);
            lemma_unissued::<S>(v0, d);
            h = lemma_refused_hist(v0.hist, Ev::Recv { now, from, bytes: d }, now, from, pkt, ok);
        }
        self.no_slot(Ghost(h))
    }

    /// The Retry for client Initial `d` (RFC 9000 §8.1.2, §17.2.5): a fresh CID drawn as its Source Connection ID, the
    /// packet built and sent (`retry_sent`), no state kept.
    #[verifier::spinoff_prover]
    fn retry<I: Io>(
        &mut self,
        p: &InitialParts,
        Ghost(d): Ghost<Seq<u8>>,
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            shell_route(old(self).v@, d, from) == quic::route::SpecRoute::NewInitial,
            d.len() <= MAX_RECV,
            initial_of(d) == Some((p.dcid@, p.scid@, p.token@)),
            p.dcid@.len() <= 20 && p.scid@.len() <= 20,
            !old(self).stop,
            initial_adm(old(self).v@, d, from, now) is Retry,
            old(b).n() >= x_draw() + quic::api::cost::x_conn(256) + 0x100,
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            dgram_end(old(self).v@, now, r, final(self).v@, final(rnd)@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_draw() + quic::api::cost::x_conn(256) + 0x100,
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_retry() + 0x100,
    {
        let ghost v0 = self.v@;
        let ghost p0 = rnd@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d });
        proof {
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            lemma_sent_push(v0.hist, Ev::Recv { now, from, bytes: d });
            self.route.lemma_wf();
            crate::theorem::lemma_new_initial(v0, d, from);
            lemma_od_fresh(d, v0.route);
        }
        let od = Some(byteq::room::copy_in(p.dcid.as_slice(), Tracked(Budget::room(b, p.dcid@.len()))));
        if !draw(rnd, &self.route, &od, Tracked(b)) {
            let r = self.no_slot(Ghost(recv));
            proof {
                assert(draw_od(v0.route, d) == od_view(od));
                assert(starved(p0, v0.route, draw_od(v0.route, d)));
                assert(unit_step(v0, Unit::Dropped { d, from, now, pool: p0 }, r.2@[0]));
            }
            return r;
        }
        proof {
            lemma_pool_len(*rnd);
            self.lemma_retry_pre(d, from, rnd@);
        }
        self.retry_go(p, Ghost(d), from, now, rnd, io, Tracked(b))
    }

    /// `retry_drawn`, from a good draw.
    proof fn lemma_retry_pre(&self, d: Seq<u8>, from: Addr, pool: Seq<u8>)
        requires
            self.inv(),
            shell_route(self.v@, d, from) == quic::route::SpecRoute::NewInitial,
            initial_of(d) is Some,
            pool.len() == RAND_POOL,
            fresh_pool(pool, self.v@.route, draw_od(self.v@.route, d)),
        ensures
            retry_drawn(self.v@, d, pool),
            self.adm.wf(),
            self.adm.key() == self.v@.cfg.retry_key,
            !self.v@.stop == !self.stop,
    {
        reveal(retry_drawn);
        let v0 = self.v@;
        self.adm.lemma_wf();
        self.route.lemma_wf();
        lemma_slots_at(v0);
        self.lemma_slots_inv();
        crate::theorem::lemma_new_initial(v0, d, from);
        lemma_unissued::<S>(v0, d);
        lemma_od_fresh(d, v0.route);
        let rs = rand_of(pool);
        assert(retry_scid(rs) =~= cand(pool, 0));
        lemma_unrouted::<S>(v0, retry_scid(rs));
    }

    /// `retry` once the draw is good: the Retry built and sent.
    #[verifier::spinoff_prover]
    fn retry_go<I: Io>(
        &mut self,
        p: &InitialParts,
        Ghost(d): Ghost<Seq<u8>>,
        from: Addr,
        now: u64,
        rnd: &Pool,
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            shell_route(old(self).v@, d, from) == quic::route::SpecRoute::NewInitial,
            d.len() <= MAX_RECV,
            initial_of(d) == Some((p.dcid@, p.scid@, p.token@)),
            p.dcid@.len() <= 20 && p.scid@.len() <= 20,
            !old(self).stop,
            initial_adm(old(self).v@, d, from, now) is Retry,
            retry_drawn(old(self).v@, d, rnd@),
            !old(self).v@.stop,
            old(self).adm.wf(),
            old(self).adm.key() == old(self).v@.cfg.retry_key,
            old(b).n() >= quic::api::cost::x_conn(256) + 0x100,
        ensures
            kept(*old(io), *final(io)),
            final(io).seen().only_sent(old(io).seen()),
            old(io).seen().sent == sent_of(old(self).v@.hist) ==> final(io).seen().sent == sent_of(
                final(self).v@.hist,
            ),
            final(self).inv(),
            dispatch_ok(old(self).v@, d, from, now, rand_of(rnd@), r.2@[0]),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            dgram_end(old(self).v@, now, r, final(self).v@, rnd@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= quic::api::cost::x_conn(256) + 0x100,
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_retry() + 0x84,
    {
        hide(calls_capped);
        hide(token_check);
        hide(initial_adm);
        hide(shell_route);
        hide(dispatch_ok);
        hide(admitted_ok);
        proof {
            lemma_retry_capped::<S, R>();
        }
        let ghost v0 = self.v@;
        let (Ghost(pkt), ok) = send_retry(&self.adm, p, rnd, from, now, io, Tracked(b));
        let r = self.record_refusal(Ghost(d), from, now, Ghost(pkt), ok);
        proof {
            assert(shell_route(v0, d, from) == quic::route::SpecRoute::NewInitial);
            assert(initial_of(d) matches Some(ids) && ids.0.len() <= 20 && ids.1.len() <= 20);
            assert(!v0.stop);
            assert(initial_adm(v0, d, from, now) is Retry);
            assert(retry_drawn(v0, d, rnd@));
            assert(pkt.len() <= 132);
            assert(pkt == rfc_retry_packet(initial_of(d)->Some_0.1, retry_scid(rand_of(rnd@)), retry_token(v0.cfg.retry_key, (retry_stamp(now) + retry_ttl_us()) as u64, from.b@, initial_of(d)->Some_0.0), initial_of(d)->Some_0.0));
            assert(r.2@[0] == (SpecServer { hist: v0.hist.push(Ev::Recv { now, from, bytes: d }).push(Ev::Sent { now, to: from, bytes: pkt, ok }), ..v0 }));
            lemma_retry_done(v0, r.2@[0], d, from, now, rnd@, pkt, ok);
        }
        r
    }

    /// A new connection for client Initial `d` (`dcid` its DCID) on path 0 in a free slot, with parameters `tp` (after a
    /// Retry; `None`: the server's own), or nothing when the connection refuses it.
    #[verifier::spinoff_prover]
    fn open_conn(
        &mut self,
        d: &[u8],
        dcid: Vec<u8>,
        from: Addr,
        now: u64,
        rnd: &mut Pool,
        tp: Option<TransportParams>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            shell_route(old(self).v@, d@, from) == quic::route::SpecRoute::NewInitial,
            initial_od(d@) == Some(dcid@),
            !old(self).stop,
            initial_adm(old(self).v@, d@, from, now) is New,
            old(self).hs < RETRY_THRESHOLD,
            tp_for(
                tp_or(tp, old(self).tp),
                old(self).tp,
                token_od(old(self).v@, d@, from, now),
            ),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_open(d@.len() as nat),
        ensures
            final(self).v@.hist == old(self).v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            dgram_end(old(self).v@, now, r, final(self).v@, final(rnd)@),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_open(d@.len() as nat),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_accept(d@.len()) + m_tail(),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost tpg = tp_or(tp, self.tp);
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        proof {
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
        }
        let od = Some(dcid);
        let ghost p0 = rnd@;
        proof {
            a.route.lemma_wf();
            assert(draw_od(v0.route, d@) == od_view(od));
        }
        if !draw(rnd, &self.route, &od, Tracked(b)) {
            let r = self.no_slot(Ghost(recv));
            proof {
                assert(starved(p0, v0.route, draw_od(v0.route, d@)));
                assert(unit_step(v0, Unit::Dropped { d: d@, from, now, pool: p0 }, r.2@[0]));
                assert(admitted_ok(v0, r.2@[0]));
            }
            return r;
        }
        let c = self.free_slot(Tracked(b));
        let rr = pool_rand_keyed(rnd, self.rst.bytes());
        proof {
            lemma_q_le(d@.len() as nat, d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat, 0);
        }
        let tpr = match &tp {
            Some(t) => t,
            None => &self.tp,
        };
        let (qo, ev) = S::accept(self.cfg, d, 0, now, &rr, tpr, Tracked(b));
        match qo {
            None => {
                proof {
                    lemma_envelope_values();
                    lemma_ev_drop_values();
                }
                self.refuse(c, ev, d, from, now, Ghost(rnd@), Ghost(tpg), Ghost(a), Tracked(b))
            },
            Some(q) => self.seat(c, q, ev, d, from, now, Ghost(rnd@), Ghost(tpg), Ghost(a), Tracked(b)),
        }
    }

    /// The connection refused its first datagram: its events dropped, slot `c` given back.
    #[verifier::spinoff_prover]
    fn refuse(
        &mut self,
        c: usize,
        ev: CapVec<AppEvent>,
        d: &[u8],
        from: Addr,
        now: u64,
        Ghost(pool): Ghost<Seq<u8>>,
        Ghost(tpg): Ghost<TransportParams>,
        Ghost(a): Ghost<Self>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).reserved(a, c as u64),
            !a.stop,
            shell_route(a.v@, d@, from) == quic::route::SpecRoute::NewInitial,
            initial_adm(a.v@, d@, from, now) is New,
            tp_for(tpg, a.tp, token_od(a.v@, d@, from, now)),
            ev.wf(),
            ev.cap() <= QS_EV_CAP,
            accepted_ok(d@, 0, now, rand_keyed(rand_of(pool), a.v@.cfg.reset_key), tpg, None, ev@),
            old(b).n() >= x_ev_drop(QS_EV_CAP as nat) + 1,
        ensures
            final(self).v@.hist == a.v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            dispatch_ok(a.v@, d@, from, now, rand_of(pool), r.2@[0]),
            admitted_ok(a.v@, r.2@[0]),
            unit_end(a.v@, r, final(self).v@),
            forall|p: Seq<u8>| #[trigger] dgram_end(a.v@, now, r, final(self).v@, p),
            ring_grew(a.v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_ev_drop(QS_EV_CAP as nat) + 1,
            final(b).asked() <= old(b).asked(),
    {
        let ghost recv = a.v@.hist.push(Ev::Recv { now, from, bytes: d@ });
        proof {
            assert(recv.take(a.v@.hist.len() as int) =~= a.v@.hist);
        }
        drop_events(ev, QS_EV_CAP, Tracked(b));
        self.give_back(c, Ghost(a), Tracked(b));
        proof {
            assert(quic::handshake::local_tp_ok(tpg@)) by {
                reveal(own_tp_ok);
            }
        }
        self.no_slot(Ghost(recv))
    }

    /// `a` with free slot `c` taken off its ring, not yet in the table.
    pub open spec fn reserved(&self, a: Self, c: ConnId) -> bool {
        &&& a.inv()
        &&& c < MAX_CONNS
        &&& !a.v@.slots.contains_key(c)
        &&& self.slots@ == a.slots@
        &&& super::owners::held_ok(self.owners, self.slots@)
        &&& self.cfg == a.cfg && self.tp == a.tp && self.names == a.names && self.adm == a.adm && self.stop == a.stop && self.rst == a.rst
        &&& self.route == a.route && self.timers == a.timers && self.backlog == a.backlog
        &&& self.hs == a.hs && self.v == a.v
        &&& self.free.wf() && self.free.cap() == MAX_CONNS
        &&& a.free.items().len() > 0 && a.free.items()[0] == c as u32
        &&& self.free.items() == a.free.items().drop_first()
        &&& self.free.items().len() + a.v@.slots.dom().len() + 1 == MAX_CONNS
        &&& forall|d: ConnId|
            d < MAX_CONNS ==> (#[trigger] self.free.items().contains(d as u32) <==> !(a.v@.slots.contains_key(d) || d == c))
    }

    /// The next free slot, off its ring.
    fn free_slot(&mut self, Tracked(b): Tracked<&mut Budget>) -> (c: usize)
        requires
            old(self).inv(),
            old(self).free.items().len() > 0,
            old(b).n() >= 1,
        ensures
            final(self).reserved(*old(self), c as u64),
            old(b).n() - final(b).n() == 1,
            final(b).asked() <= old(b).asked(),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let s = match self.free.pop(Tracked(b)) {
            Some(s) => s,
            None => {
                proof {
                    assert(false);
                }
                0
            },
        };
        let c = s as usize;
        let ghost cc = c as u64;
        proof {
            a.free.lemma_unique();
            assert(a.free.items().contains(s));
            assert((cc as u32) == s);
            assert(a.free.items().contains(cc as u32));
            assert(!v0.slots.contains_key(cc));
            assert(!self.free.items().contains(s));
            assert(self.free.items() == a.free.items().drop_first());
            lemma_free_pop(a.free.items(), v0.slots.dom(), cc);
        }
        c
    }

    /// A slot taken and not used (the connection refused its first datagram), at the end of the free ring.
    fn give_back(&mut self, c: usize, Ghost(a): Ghost<Self>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).reserved(a, c as u64),
            old(b).n() >= 1,
        ensures
            final(self).inv(),
            final(self).v == a.v,
            old(b).n() - final(b).n() <= 1,
            final(b).asked() <= old(b).asked(),
    {
        self.free.push(c as u32, Tracked(b));
        proof {
            lemma_rotate_contains(a.free.items());
            assert(self.free.items() == a.free.items().drop_first().push(a.free.items()[0]));
            assert forall|x: ConnId| x < MAX_CONNS implies (#[trigger] self.free.items().contains(x as u32)
                <==> !a.v@.slots.contains_key(x)) by {
                assert(self.free.items().contains(x as u32) == a.free.items().contains(x as u32));
            }
        }
    }

    /// A new connection into its slot `c` (T6): the accepted one's first events and output through `finish`.
    #[verifier::spinoff_prover]
    fn seat(
        &mut self,
        c: usize,
        q: S,
        ev: CapVec<AppEvent>,
        d: &[u8],
        from: Addr,
        now: u64,
        Ghost(pool): Ghost<Seq<u8>>,
        Ghost(tpg): Ghost<TransportParams>,
        Ghost(a): Ghost<Self>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).reserved(a, c as u64),
            !a.stop,
            a.hs < RETRY_THRESHOLD,
            shell_route(a.v@, d@, from) == quic::route::SpecRoute::NewInitial,
            initial_adm(a.v@, d@, from, now) is New,
            tp_for(tpg, a.tp, token_od(a.v@, d@, from, now)),
            q.wf(),
            q.view().tls.cfg == a.v@.cfg.chains,
            ev.wf(),
            ev.cap() <= quictls::api_spec::qs_step::qs_ev_cap(),
            accepted_ok(d@, 0, now, rand_keyed(rand_of(pool), a.v@.cfg.reset_key), tpg, Some(q.view()), ev@),
            a.v@.cfg.reset_key.len() == 16,
            pool.len() == RAND_POOL,
            fresh_pool(pool, a.v@.route, draw_od(a.v@.route, d@)),
            old(b).n() >= x_finish(),
        ensures
            final(self).v@.hist == a.v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            dispatch_ok(a.v@, d@, from, now, rand_of(pool), r.2@[0]),
            admitted_ok(a.v@, r.2@[0]),
            unit_end(a.v@, r, final(self).v@),
            forall|p: Seq<u8>| #[trigger] dgram_end(a.v@, now, r, final(self).v@, p),
            ring_grew(a.v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_tail(),
    {
        let ghost cc = c as u64;
        let ghost v0 = a.v@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        let mut addrs: [Option<Addr>; MAX_PATHS] = [None; MAX_PATHS];
        addrs[0] = Some(from);
        let g = SlotG { q, addrs, hshake: false };
        let ghost sl = SpecSlot { q: g.q.view(), mem: g.q.mem_len(), addrs: Map::empty().insert(0, from), started: now };
        let ghost base0 = SpecServer { slots: v0.slots.insert(cc, sl), hist: recv, size: v0.size + 1, ..v0 };
        let ghost ks = rand_ranges(rand_of(pool)).push(initial_od(d@)->Some_0);
        proof {
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            lemma_qsg_paths(g.q.view(), g.q.view(), 0);
            quictls::api::lemma_accept_kept(g.q.view(), g.q.view());
            lemma_rand_keyed(rand_of(pool), v0.cfg.reset_key);
            assert(slot_from(v0.cfg.reset_key, sl));
            assert(addrs_ok(g.addrs, sl.addrs));
            assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
            assert(!handshakes(v0).contains(cc));
            crate::theorem::lemma_new_initial(v0, d@, from);
            lemma_new_pre::<S>(v0, cc, g.q.view(), d@, now, pool, tpg, ev@);
            assert(self.slots@ =~= a.slots@.update(c as int, None));
        }
        let r = self.finish(c, g, false, ev, Ghost(a), Ghost(base0), Ghost(ks), Tracked(b));
        proof {
            let s1 = r.2@[0];
            assert(timer_left(v0, now, r, self.v@));
            assert(accepted_ok(d@, 0, now, rand_keyed(rand_of(pool), v0.cfg.reset_key), tpg, Some(s1.slots[cc].q), ev@));
            assert(accepted(v0, d@, from, now, rand_of(pool), s1));
            assert(admitted_ok(v0, s1));
        }
        r
    }

    /// A reset candidate for existing slot `c` (RFC 9000 §10.3.1): its last 16 bytes to the connection.
    #[verifier::spinoff_prover]
    fn reset(&mut self, c: usize, path: usize, d: &[u8], from: Addr, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            c < MAX_CONNS,
            old(self).slots@[c as int] is Some,
            shell_route(old(self).v@, d@, from) == quic::route::SpecRoute::Reset(c as u64),
            d@.len() >= 21,
            old(self).v@.slots[c as u64].addrs.contains_key(path as u64) && old(self).v@.slots[c as u64].addrs[path as u64] == from,
            d@.len() <= MAX_RECV,
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + quictls::api::mem_qs() + x_finish(),
        ensures
            final(self).v@.hist == old(self).v@.hist.push(Ev::Recv { now, from, bytes: d@ }),
            final(self).inv(),
            forall|rnd: SpecRand| dispatch_ok(old(self).v@, d@, from, now, rnd, r.2@[0]),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            forall|p: Seq<u8>| #[trigger] dgram_end(old(self).v@, now, r, final(self).v@, p),
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat)
                + x_finish(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + m_receive(d@.len()) + m_tail(),
    {
        hide(slot_on_paths);
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost cc = c as u64;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        proof {
            assert(v0.slots.contains_key(cc));
        }
        let tmp = self.take_slot(c, Tracked(b));
        let mut g = match tmp {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(recv));
            },
        };
        let tail = last16(d);
        let ghost g0 = g;
        let ghost q0 = g.q.view();
        proof {
            g.q.lemma_wf();
            lemma_q_le(
                quictls::api::qs_events(q0) + quic::conn::B_PUMP as nat,
                d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat,
                g.q.mem_len(),
            );
            lemma_m_accept_most(d@.len());
        }
        let ev = QuicServerApi::on_reset_candidate(&mut g.q, &tail, path as PathId, now, Tracked(b));
        let ghost base0 = SpecServer { hist: recv, ..slot_left(v0, cc, g.q.view(), g.q.mem_len()) };
        let ghost ks = Seq::<Seq<u8>>::empty();
        proof {
            assert(quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(q0, g.q.view(), tail@, now, Seq::empty(), ev@));
            assert(quictls::api::qs_reset_step(q0, tail@, now, g.q.view(), ev@));
            assert(quictls::api::qs_reset_at(q0, tail@, path as PathId, now, g.q.view(), ev@));
            g.q.lemma_wf();
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            lemma_reset_holed(a, *self, c, g0, g, base0, recv, tail@, now, ev@);
        }
        let r = self.finish(c, g, false, ev, Ghost(a), Ghost(base0), Ghost(ks), Tracked(b));
        proof {
            assert(timer_left(v0, now, r, self.v@));
            assert forall|p: Seq<u8>| #[trigger] dgram_end(v0, now, r, self.v@, p) by {
                assert(cids_in(v0.route, self.v@.route, ks));
            }
            lemma_reset_end(v0, r.2@[0], cc, d@, from, path as PathId, now, ev@);
        }
        r
    }

    /// Connection `c` is told of a datagram that named another and ends in its token (RFC 9000 §10.3.1, `Unit::Told`): the reset candidate's
    /// step, with no receipt of its own.
    #[verifier::spinoff_prover]
    pub(crate) fn told(&mut self, c: usize, path: usize, d: &[u8], from: Addr, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            c < MAX_CONNS,
            old(self).slots@[c as int] is Some,
            old(self).v@.slots[c as u64].addrs.contains_key(path as u64) && old(self).v@.slots[c as u64].addrs[path as u64] == from,
            21 <= d@.len() <= MAX_RECV,
            crate::theorem::conn_open(old(self).v@.slots[c as u64].q),
            old(self).v@.slots[c as u64].q.v_conn_spec().v_reset_matches_on(d@.subrange(d@.len() - 16, d@.len() as int), path as u64),
            old(self).v@.slots[c as u64].q.h3s.conn.v_events_spec().len() == 0,
            crate::theorem::none_waiting(old(self).v@.slots[c as u64].q),
            old(b).n() >= crate::units_g::costs::x_told(),
        ensures
            final(self).v@.hist == old(self).v@.hist,
            final(self).inv(),
            crate::told_token::told_step(old(self).v@, c as u64, d@, from, now, r.2@[0]),
            crate::told_token::silent(r.2@[0].slots[c as u64].q),
            final(self).v@.slots.contains_key(c as u64),
            crate::theorem::none_waiting(final(self).v@.slots[c as u64].q),
            r.0 == Some(c as u64) && final(self).v@.size == old(self).v@.size,
            // it issued no ID and retired none
            cids_fewer(old(self).v@.route, final(self).v@.route),
            now < u64::MAX && ready(old(self).v@.slots[c as u64].q, now) ==> ready(final(self).v@.slots[c as u64].q, now),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            r.1@ == c as u64,
            ring_grew(old(self).v@.backlog, final(self).v@.backlog),
            old(b).n() - final(b).n() <= crate::units_g::costs::x_told(),
            calls_capped::<S, R>() ==> final(b).asked() <= old(b).asked() + quictls::api_spec::mem_ask::m_reset_quiet(),
    {
        hide(slot_on_paths);
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost cc = c as u64;
        proof {
            assert(v0.slots.contains_key(cc));
            assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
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
        let tail = last16(d);
        let ghost g0 = g;
        let ghost q0 = g.q.view();
        proof {
            g.q.lemma_wf();
            assert(quic::recv_stream::event_views(q0.h3s.conn.v_events_spec()) =~= Seq::empty());
            assert(quictls::api::qs_events(q0) == 0);
            lemma_q_le(quic::conn::B_PUMP as nat, quic::conn::B_PUMP as nat, g.q.mem_len());
        }
        QuicServerApi::on_reset_quiet(&mut g.q, &tail, path as PathId, now, Tracked(b));
        let ghost ev = Seq::<AppEvent>::empty();
        proof {
            if now < u64::MAX && crate::wake::ready(q0, now) {
                assert(q0.v_conn_spec().v_timers_later(now));
                assert(g.q.view().kp is None || quictls::api_spec::qs_kp::qs_kp_deadline(g.q.view()) == quictls::api_spec::qs_kp::qs_kp_deadline(q0));
            }
            assert(quictls::api::qs_reset_at(q0, tail@, path as PathId, now, g.q.view(), ev));
            assert(crate::told_token::silent(g.q.view()));
            assert(quic::api::conn::conn_inv(q0.h3s.conn));
        }
        let ghost base0 = SpecServer { hist: v0.hist, ..slot_left(v0, cc, g.q.view(), g.q.mem_len()) };
        let ghost qs = seq![g.q.view()];
        let ghost ts = seq![v0.route];
        proof {
            assert(quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(q0, g.q.view(), tail@, now, Seq::empty(), ev));
            assert(quictls::api::qs_reset_step(q0, tail@, now, g.q.view(), ev));
            g.q.lemma_wf();
            lemma_told_mid(a, *self, c, g0, g, base0, tail@, now, ev);
        }
        let ghost q1 = g.q.view();
        let ghost mem0 = g.q.mem_len();
        let r = self.finish_kept(c, g, false, Ghost(a), Ghost(base0), Ghost(qs), Ghost(ts), Tracked(b));
        proof {
            lemma_told_after(v0, self.v@, r, cc, path as PathId, d@, from, now, q1, base0, qs, ev, mem0);
        }
        r

    }
}

/// What the step and the slot's tail leave, of `UnitsG::told`.
#[verifier::spinoff_prover]
proof fn lemma_told_after(v0: SpecServer, new: SpecServer, r: UnitOut, cc: ConnId, path: PathId, d: Seq<u8>, from: Addr, now: u64, q1: SpecQuicServer,
    base0: SpecServer, qs: Seq<SpecQuicServer>, ev: Seq<AppEvent>, mem: nat)
    requires
        v0.slots.contains_key(cc),
        v0.slots[cc].addrs.contains_key(path) && v0.slots[cc].addrs[path] == from,
        d.len() >= 21,
        v0.slots.dom().len() <= MAX_CONNS,
        quic::api::conn::conn_inv(v0.slots[cc].q.h3s.conn),
        v0.slots[cc].q.v_conn_spec().v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), path),
        quictls::api::qs_reset_at(v0.slots[cc].q, d.subrange(d.len() - 16, d.len() as int), path, now, q1, ev),
        quictls::api::qs_reset_step(v0.slots[cc].q, d.subrange(d.len() - 16, d.len() as int), now, q1, ev),
        quic::h3_server_api::h3s_held_ok(q1.h3s),
        qs == seq![q1],
        !quic::h3_server_api::h3s_req_due(q1.h3s),
        q1.v_conn_spec().v_phase_spec() is Draining,
        base0 == (SpecServer { hist: v0.hist, ..slot_left(v0, cc, q1, mem) }),
        r.0 == Some(cc) && r.1@ == cc,
        unit_left(v0, r, new),
        new.slots.contains_key(cc) && new.slots[cc].q == q1,
        new.route == v0.route,
        new.hist == base0.hist,
        crate::units_g::impl_units::first_view(v0, base0, r.2@[0], cc),
        crate::units_g::tail_view::tail_shows(cc, qs, r.2@),
        crate::wake::timers_armed(new),
    ensures
        forall|t: u64| #[trigger] timer_left(v0, t, r, new),
        crate::units::unit_served(v0, cc, r.2@),
        crate::told_token::told_step(v0, cc, d, from, now, r.2@[0]),
        admitted_ok(v0, r.2@[0]),
        new.slots.dom() =~= v0.slots.dom(),
{
    crate::units_g::impl_units::lemma_left_kept(v0, r, new);
    assert(crate::units_g::tail_view::tail_done(qs)) by {
        reveal(crate::units_g::tail_view::tail_done);
        assert(crate::units_g::tail_view::met_at(qs, 0));
    }
    crate::units_g::tail_view::lemma_unit_served(v0, cc, qs, r.2@);
    lemma_told_end(v0, r.2@[0], cc, d, from, path, now, ev);
}

} // verus!
