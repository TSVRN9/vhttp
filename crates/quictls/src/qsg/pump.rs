//! `pump_backlog` (legacy `pump_backlog_b` over `S` and `T`): h3's drain once the connection has left Open, the
//! connection's `backlog_step`, one level's CRYPTO feed of `B_PUMP` bytes while open, the stash refed once 1-RTT
//! completed, then `settle`. Here: D13's measure argument over the steps' views (`lemma_pump_measure`).
#![allow(unused_imports)]
use vstd::prelude::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_heard::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_late::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use quic::api::p4d::H3sKpApi;
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[allow(unused_imports)]
use super::kp::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{cids_kept, conn_cids_by, lemma_cids_by_trans};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::qs_rand_cids;

use super::apply::*;
use super::cost::*;
use super::events::*;
use super::feed::*;
use super::inv::*;
use super::pipe::*;
use super::receive::*;
use super::settle::*;
use super::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use crate::api::{qs_events, qs_rand, x_qs_bytes, x_qs_pump};
use crate::glue::{Rand, MAX_FEED};
#[cfg(verus_keep_ghost)]
use crate::glue::{level_kind, level_rank};
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use quic::aead::MAX_UDP_PAYLOAD;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_backlog_step;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_ensures::{h3s_own_kept, h3s_talked, v_fed, v_one_call};
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_start_ok;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_step_crypto_drop;
use quic::recv_stream::SpecStreamEvent;
use h3::api_spec::h3_view::SpecH3;
use h3::conn::Output;
#[cfg(verus_keep_ghost)]
use quic::conn::{conn_rec_kept, v_rec_backlog, v_rec_measure};
#[cfg(verus_keep_ghost)]
use quic::conn::rx_cap;
use quic::conn::B_PUMP;
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::h3s_event::AppEvent;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::recv_stream::event_views;
#[cfg(verus_keep_ghost)]
use quic::streams::{ev_pushed, lemma_events_load_cat};
#[cfg(verus_keep_ghost)]
use h3::api::{h3_droppable, h3_load, h3_load_ok, h3_step_drain};
use tls::api::TLS_SEND_MAX;
use tls::flight::Level;
use tls::hs_exec::EV_CAP;

#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::{lemma_fed_none, lemma_fed_trans, tls_fed_by};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

verus! {

/// h3's part of the measure does not rise: once the connection has left Open, a closed h3 is left as it is (G13);
/// every table stays within the stream credit, which is the whole part while open.
pub open spec fn h3_kept(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& !(o.h3s.conn.v_phase_spec() is Open) && o.h3s.h3.closed ==> n.h3s.h3 == o.h3s.h3
    &&& h3_load_ok(n.h3s.h3)
    &&& n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open
}

/// A step that raises no part of `v_backlog_measure`, no stash appearing.
pub open spec fn m_kept(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& n.h3s.conn.v_crypto_backlog() <= o.h3s.conn.v_crypto_backlog()
    &&& n.h3s.conn.v_rx_measure() <= o.h3s.conn.v_rx_measure()
    &&& v_rec_measure(n.h3s.conn) <= v_rec_measure(o.h3s.conn)
    &&& h3_kept(o, n)
    &&& n.stash is Some ==> o.stash is Some
}

pub proof fn lemma_h3_measure_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        h3_kept(o, n),
    ensures
        n.v_h3_measure() <= o.v_h3_measure(),
{
}

pub proof fn lemma_m_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        m_kept(o, n),
    ensures
        n.v_backlog_measure() <= o.v_backlog_measure(),
{
    lemma_h3_measure_kept(o, n);
}

/// The refeed of the stash: the reads backlog grows by at most the datagram, the streams' measure stays within
/// `rx_cap` (G10), and the stash's term, which covers both, is gone.
pub open spec fn refeed_kept(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& o.stash is Some
    &&& n.stash is None
    &&& n.h3s.conn.v_crypto_backlog() <= o.h3s.conn.v_crypto_backlog() + MAX_UDP_PAYLOAD
    &&& n.h3s.conn.v_rx_measure() <= rx_cap()
    &&& v_rec_measure(n.h3s.conn) <= v_rec_measure(o.h3s.conn)
    &&& h3_kept(o, n)
}

pub proof fn lemma_refeed_measure(o: SpecQuicServer, n: SpecQuicServer)
    requires
        refeed_kept(o, n),
    ensures
        n.v_backlog_measure() < o.v_backlog_measure(),
{
    lemma_h3_measure_kept(o, n);
}

/// The drain that opens a pump of a connection no longer Open whose h3 still tracks a stream (QSG-R3): h3 closes and
/// its load falls, the rest kept.
pub proof fn lemma_drain_measure(o: SpecQuicServer, n: SpecQuicServer)
    requires
        !(o.h3s.conn.v_phase_spec() is Open),
        !h3_droppable(o.h3s.h3),
        h3_load_ok(o.h3s.h3),
        h3_step_drain(o.h3s.h3, n.h3s.h3),
        n == (SpecQuicServer { h3s: n.h3s, ..o }),
        n.h3s.conn == o.h3s.conn,
    ensures
        n.v_backlog_measure() < o.v_backlog_measure(),
        n.h3s.h3.closed,
{
}

/// D13 over the pump's views: `va` after the drain (if any), `v1` after `backlog_step` and the sync, `v2` after the
/// CRYPTO feed, `v3` after the refeed (if any), `v4` after `settle`. A backlog makes the measure fall.
pub proof fn lemma_pump_measure(
    v0: SpecQuicServer,
    va: SpecQuicServer,
    v1: SpecQuicServer,
    v2: SpecQuicServer,
    v3: SpecQuicServer,
    v4: SpecQuicServer,
    drained: bool,
    refed: bool,
)
    requires
        drained == (!(v0.h3s.conn.v_phase_spec() is Open) && !h3_droppable(v0.h3s.h3)),
        h3_load_ok(v0.h3s.h3),
        drained ==> h3_step_drain(v0.h3s.h3, va.h3s.h3) && va == (SpecQuicServer { h3s: va.h3s, ..v0 })
            && va.h3s.conn == v0.h3s.conn,
        !drained ==> va == v0,
        conn_step_backlog_step(va.h3s.conn, v1.h3s.conn),
        m_kept(va, v1),
        v1.v_crypto_pending_spec() == va.v_crypto_pending_spec(),
        m_kept(v1, v2),
        v1.h3s.conn.v_phase_spec() is Open && v1.v_crypto_pending_spec() && v2.h3s.conn.v_phase_spec() is Open
            ==> v2.h3s.conn.v_crypto_backlog() < v1.h3s.conn.v_crypto_backlog(),
        refed ==> refeed_kept(v2, v3),
        !refed ==> m_kept(v2, v3),
        m_kept(v3, v4),
    ensures
        v0.v_has_backlog_spec() ==> v4.v_backlog_measure() < v0.v_backlog_measure(),
        v4.v_backlog_measure() <= v0.v_backlog_measure(),
{
    if drained {
        lemma_drain_measure(v0, va);
    }
    lemma_m_kept(va, v1);
    lemma_m_kept(v1, v2);
    if refed {
        lemma_refeed_measure(v2, v3);
    } else {
        lemma_m_kept(v2, v3);
    }
    lemma_m_kept(v3, v4);
    let c0 = va.h3s.conn;
    let c1 = v1.h3s.conn;
    if v0.v_has_backlog_spec() && !drained && !refed {
        // va == v0: one of the connection's backlogs, its step, or the CRYPTO feed lowers a part strictly.
        lemma_h3_measure_kept(va, v1);
        lemma_h3_measure_kept(v1, v2);
        if c0.v_crypto_td_total() > 0 {
        } else if c0.v_phase_spec() is Open && va.v_crypto_pending_spec() {
            if v2.h3s.conn.v_phase_spec() is Open {
            } else {
            }
        } else {
        }
    }
}

/// The least of `B_PUMP` and the unread bytes at the level the pump feeds: what one pump takes off the backlog.
pub open spec fn pu_min(v: SpecQuicServer) -> nat {
    if v.v_pending_unread() < B_PUMP as nat {
        v.v_pending_unread()
    } else {
        B_PUMP as nat
    }
}

/// `backlog_step` appends at most `B_PUMP + 1` of load to the events h3 is fed.
pub proof fn lemma_backlog_events(o: SpecConn, c: SpecConn)
    requires
        conn_step_backlog_step(o, c),
    ensures
        ev_load(c) <= ev_load(o) + B_PUMP as nat + 1,
{
    lemma_unfold_v_events_spec(o);
    lemma_unfold_v_events_spec(c);
    lemma_events_load_cat(event_views(o.streams.events), ev_pushed(o.streams.events, c.streams.events));
}

/// The refeed's part of the measure: the reads grow by at most the datagram, the recovery's weight does not rise
/// (`refeed_step`'s `on_datagram`, then the 1-RTT feed's `v_fed_kept`).
pub proof fn lemma_refeed_meas(v0: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64,
    r: SpecRand, max: nat, s2b: SpecQuicServer)
    requires
        refeed_post(v0, v, d, path, now, r, max, s2b),
    ensures
        v.h3s.conn.v_crypto_backlog() <= v0.h3s.conn.v_crypto_backlog() + MAX_UDP_PAYLOAD,
        v_rec_measure(v.h3s.conn) <= v_rec_measure(v0.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open ==> v0.h3s.conn.v_phase_spec() is Open,
        v.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(v.h3s.conn),
        v_loads_ok(v.h3s.conn),
        ev_load(v.h3s.conn) <= ev_load(v0.h3s.conn) + d.len(),
        v.stash == v0.stash,
        qsg_core_ok(v),
        ended_ok(v0) ==> ended_ok(v),
{
    reveal(refeed_post);
    reveal(h3s_step_refeed_kp);
    lemma_refeed_pipe(v0.h3s.conn, v0.keys, v0.kp, v0.failed_lh, qs_nn(v0), d, path, now, r.refeed, s2b.h3s.conn, s2b.kp,
        s2b.failed_lh);
    let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, v, Level::OneRtt, now, r, true, max, ok, w, wb);
    reveal(conn_rec_kept);
}

/// D6 across the glue's TLS steps: no level holds or loads more than before.
pub proof fn lemma_held_fed(c: SpecConn, o: SpecConn)
    requires
        v_fed_kept(c, o),
        v_crypto_held_ok(o),
        conn_inv(c),
    ensures
        v_crypto_held_ok(c),
        v_loads_ok(c),
{
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER && c.v_crypto_base_spec(k)
        <= c.v_crypto_contiguous_spec(k) && c.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
        assert(o.v_crypto_held(k) <= MAX_CRYPTO_BUFFER);
        assert(o.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
        assert(o.v_crypto_held(k) <= MAX_CRYPTO_BUFFER);
        assert(o.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
    }
}

/// `feed` at any level costs at most an Initial feed of the same bound.
pub proof fn lemma_feed_cost_le(l: Level, m: nat)
    ensures
        x_feed(l, m) <= x_feed(Level::Initial, m),
{
    tls::api::lemma_tls_cost_values();
    assert(EV_CAP == 6);
    assert(x_apply(EV_CAP as nat, TLS_SEND_MAX as nat) == 0x107b719000);
    assert(x_apply(EV_CAP as nat, 0) == 0xbd19000);
    assert(x_feed(Level::Initial, m) == 0x1089c8b3c8 + 0x100800 * m);
    assert(x_feed(Level::Handshake, m) == 0x1a28b3c8 + 0x100800 * m);
    assert(x_feed(Level::OneRtt, m) == 0x1a28b3c8 + 0x100800 * m);
}

/// The refeed of a stashed datagram costs at most a full UDP payload's.
pub proof fn lemma_refeed_cost_le(d: nat)
    requires
        d <= MAX_UDP_PAYLOAD,
    ensures
        x_refeed(d, d) <= x_refeed(MAX_UDP_PAYLOAD as nat, MAX_UDP_PAYLOAD as nat),
{
    tls::api::lemma_tls_cost_values();
    assert(EV_CAP == 6);
    assert(x_apply(EV_CAP as nat, 0) == 0xbd19000);
    assert(x_feed(Level::OneRtt, d) == 0x1a28b3c8 + 0x100800 * d);
    assert(x_feed(Level::OneRtt, MAX_UDP_PAYLOAD as nat) == 0x1a28b3c8 + 0x100800 * MAX_UDP_PAYLOAD);
}

/// `pump_drain`'s charge: the phase, the droppable test and the drain step.
pub open spec fn x_pump_drain() -> nat {
    3 * k_h3s()
}

/// `pump_step`'s charge: `backlog_step` (`B_PUMP` bytes), the sync and the completion getter.
pub open spec fn x_pump_step() -> nat {
    0x10_0000 * (B_PUMP as nat + 1) + k_h3s() + 4 * k_h3s() + k_h3s()
}

/// `pump_crypto`'s charge: the phase, two unread counts and one feed of `B_PUMP` bytes at most.
pub open spec fn x_pump_crypto() -> nat {
    3 * k_h3s() + x_feed(Level::Initial, B_PUMP as nat)
}

/// `pump_refeed`'s charge: the completion and phase getters, the stash's free, and the refeed of a UDP payload.
pub open spec fn x_pump_refeed() -> nat {
    2 * k_h3s() + 1 + x_refeed(MAX_UDP_PAYLOAD as nat, MAX_UDP_PAYLOAD as nat) + x_aead()
}

/// `pump_run`'s charge on `e` events held: its parts, and `settle`'s pump on those plus what `backlog_step`
/// (`B_PUMP + 1`) and the refeed (a UDP payload) queued.
pub open spec fn x_pump_run(e: nat) -> nat {
    x_pump_drain() + x_pump_step() + x_pump_crypto() + x_pump_refeed() + x_settle(
        e + B_PUMP as nat + 1 + MAX_UDP_PAYLOAD as nat,
    )
}

/// `pump_backlog`'s ledger (ruling QSG-R2): the parts above, and `settle`'s pump on the
/// events held before plus what `backlog_step` (`B_PUMP + 1`) and the refeed (a UDP payload) queued.
pub proof fn lemma_ledger_pump(e: nat, n: nat)
    ensures
        x_pump_drain() + x_pump_step() + x_pump_crypto() + x_pump_refeed() + x_settle(
            e + B_PUMP as nat + 1 + MAX_UDP_PAYLOAD as nat,
        ) <= x_qs_bytes(3 * B_PUMP as nat + MAX_UDP_PAYLOAD as nat + e, n),
{
    lemma_ledger_flight();
    lemma_cost_floor(0, 3 * B_PUMP as nat + MAX_UDP_PAYLOAD as nat + e, n);
    tls::api::lemma_tls_cost_values();
    assert(EV_CAP == 6);
    assert(u_ev() == 0x30_0000 + 3 * k_h3s() + 0x2000);
    assert(x_apply(EV_CAP as nat, TLS_SEND_MAX as nat) == 0x107b719000);
    assert(x_apply(EV_CAP as nat, 0) == 0xbd19000);
    assert(x_feed(Level::Initial, B_PUMP as nat) == 0x1089c8b3c8 + 0x100800 * 8192);
    assert(x_feed(Level::OneRtt, MAX_UDP_PAYLOAD as nat) == 0x1a28b3c8 + 0x100800 * 65535);
    assert(x_aead() <= 0x300_0000);
    assert(k_rx(MAX_UDP_PAYLOAD as nat) <= 0x20_0000_0000);
    let l = e + B_PUMP as nat + 1 + MAX_UDP_PAYLOAD as nat;
    assert((l + 1) * k_h3s() == 0x819000 * l + 0x819000);
    assert(x_settle(l) == 0x403aaf000 + 0x919000 * l);
}

/// `pump_run`'s charge is within `pump_backlog`'s.
proof fn lemma_pump_within(v: SpecQuicServer, n: nat)
    ensures
        x_pump_run(qs_events(v)) <= x_qs_pump(v, n),
{
    lemma_ledger_pump(qs_events(v), n);
}

/// A closed h3 fed any events is left as it is (G13: `v_one_call` of a closed h3 changes nothing).
pub proof fn lemma_fed_closed(h0: SpecH3, evs: Seq<SpecStreamEvent>, h1: SpecH3)
    requires
        v_fed(h0, evs, h1),
        h0.closed,
    ensures
        h1 == h0,
    decreases evs.len(),
{
    if evs.len() > 0 {
        let (hm, o0, o1) = choose|hm: SpecH3, o0: Seq<Output>, o1: Seq<Output>|
            #[trigger] v_one_call(hm, h1, evs.last(), o0, o1) && v_fed(h0, evs.drop_last(), hm);
        lemma_fed_closed(h0, evs.drop_last(), hm);
    }
}

/// What `settle` leaves of the measure (G12, G13): the recovery's weight does not rise, and a closed h3 on a
/// connection no longer Open is left as it is (h3 does not start there, and a started one is fed as `v_fed`).
pub proof fn lemma_settle_meas(v3: SpecQuicServer, v4: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        v_rec_measure(v4.h3s.conn) <= v_rec_measure(v3.h3s.conn),
        !(v3.h3s.conn.v_phase_spec() is Open) && v3.h3s.h3.closed ==> v4.h3s.h3 == v3.h3s.h3,
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(v3.h3s, m, Seq::empty(), ev) && h3s_start_ok(v3.h3s, m)
        && (v4.h3s == m || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, v4.h3s.conn)
        && h3s_conn_only(m, v4.h3s));
    reveal(h3s_step_pump);
    reveal(conn_rec_kept);
    if !(v3.h3s.conn.v_phase_spec() is Open) && v3.h3s.h3.closed && v3.h3s.started {
        lemma_fed_closed(v3.h3s.h3, event_views(v3.h3s.conn.v_events_spec()), m.h3);
    }
}

/// `pump_drain`'s outcome from `v0`.
#[verifier::opaque]
pub open spec fn drain_post(v0: SpecQuicServer, va: SpecQuicServer, drained: bool) -> bool {
    &&& drained == (!(v0.h3s.conn.v_phase_spec() is Open) && !h3_droppable(v0.h3s.h3))
    &&& drained ==> h3_step_drain(v0.h3s.h3, va.h3s.h3) && h3_droppable(va.h3s.h3) && va == (SpecQuicServer { h3s: va.h3s, ..v0 })
        && va.h3s.conn == v0.h3s.conn && va.h3s.emitted == v0.h3s.emitted && va.h3s.parts == v0.h3s.parts && va.h3s.heard == v0.h3s.heard
        && va.h3s.started == v0.h3s.started && va.h3s.refused == v0.h3s.refused
    &&& !drained ==> va == v0
}

/// `pump_step`'s outcome from `va`: the connection's `backlog_step`, h3 and the glue's fields but the keys untouched.
#[verifier::opaque]
pub open spec fn step_post(va: SpecQuicServer, v1: SpecQuicServer) -> bool {
    &&& conn_step_backlog_step(va.h3s.conn, v1.h3s.conn)
    &&& h3s_conn_only(va.h3s, v1.h3s)
    &&& v1 == (SpecQuicServer { h3s: v1.h3s, keys: v1.keys, kp: v1.kp, sec: v1.sec, ..va })
}

/// Up to `v1` the connection's phase stays.
proof fn lemma_front_told(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, drained: bool)
    requires
        drain_post(v0, va, drained),
        step_post(va, v1),
        crate::api_spec::tls_broke::tls_told(v1, v2),
    ensures
        crate::api_spec::tls_broke::tls_told(v0, v2),
{
    reveal(drain_post);
    reveal(step_post);
    reveal(crate::api_spec::tls_broke::tls_told);
}

/// Up to `v1` nothing was heard or emitted, on our control stream too.
proof fn lemma_front_silent(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, drained: bool)
    requires
        drain_post(v0, va, drained),
        step_post(va, v1),
    ensures
        v1.h3s.emitted == v0.h3s.emitted,
        v1.h3s.parts == v0.h3s.parts,
        v1.h3s.heard == v0.h3s.heard,
        v1.h3s.started == v0.h3s.started,
        v1.h3s.refused == v0.h3s.refused,
        v1.h3s.h3.v_ctrl_bytes() == v0.h3s.h3.v_ctrl_bytes(),
        v1.h3s.h3.v_goaways() == v0.h3s.h3.v_goaways(),
{
    reveal(drain_post);
    reveal(step_post);
}

/// Up to `v1` h3 took no request back.
proof fn lemma_front_took(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, drained: bool)
    requires
        drain_post(v0, va, drained),
        step_post(va, v1),
        v1.h3s.conn.v_phase_spec() is Open ==> v0.h3s.conn.v_phase_spec() is Open,
    ensures
        crate::told::h3s_told_kept(v0.h3s, v1.h3s),
{
    reveal(drain_post);
    reveal(step_post);
    quic::h3s_once::lemma_once_same(v0.h3s, v1.h3s);
}

/// `pump_crypto`'s outcome from `v1`.
#[verifier::opaque]
pub open spec fn crypto_post(v1: SpecQuicServer, v2: SpecQuicServer) -> bool {
    &&& v_fed_kept(v2.h3s.conn, v1.h3s.conn)
    &&& v2.h3s.conn.now == v1.h3s.conn.now
    &&& v2.stash == v1.stash
    &&& !(v1.h3s.conn.v_phase_spec() is Open) ==> v2 == v1
    &&& v1.h3s.conn.v_phase_spec() is Open && v1.v_crypto_pending_spec() ==> pu_min(v1) >= 1
        && v2.h3s.conn.v_crypto_backlog() + pu_min(v1) <= v1.h3s.conn.v_crypto_backlog()
}

/// `pump_refeed`'s outcome from `v2`.
#[verifier::opaque]
pub open spec fn refeed_post2(v2: SpecQuicServer, v3: SpecQuicServer, refed: bool) -> bool {
    &&& refed ==> refeed_kept(v2, v3)
    &&& !refed ==> m_kept(v2, v3) && v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) && (v3.stash == v2.stash || v3.stash is None)
    // N7 (COORD-R3b): at most the stash's path more, the stash then gone.
    &&& qs_paths(v3).subset_of(qs_paths(v2))
}

/// `pump_backlog`'s progress `(delivered, freed, popped)`: the CRYPTO backlog the feed took, the teardown nodes
/// `backlog_step` freed and h3's drain step, the STREAM and recovery work `backlog_step` did.
pub open spec fn pump_prog(va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, drained: bool) -> (nat, nat, nat) {
    (
        (v1.h3s.conn.v_crypto_backlog() - v2.h3s.conn.v_crypto_backlog()) as nat,
        ((va.h3s.conn.v_crypto_td_total() - v1.h3s.conn.v_crypto_td_total()) + (if drained { 1int } else { 0int })) as nat,
        ((va.h3s.conn.v_rx_measure() - v1.h3s.conn.v_rx_measure()) + (v_rec_measure(va.h3s.conn) - v_rec_measure(
            v1.h3s.conn,
        ))) as nat,
    )
}

/// D13's progress clauses of `qs_ensures_pump_backlog` from the steps.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_progress(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer,
    v4: SpecQuicServer, drained: bool)
    requires
        drain_post(v0, va, drained),
        step_post(va, v1),
        crypto_post(v1, v2),
        v4.h3s.conn.v_phase_spec() is Open ==> v2.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let prog = pump_prog(va, v1, v2, drained);
            &&& v0.v_has_backlog_spec() ==> prog.1 >= 1 || prog.2 >= 1 || (prog.0 >= 1 && prog.0 >= (
                if v0.v_pending_unread() < B_PUMP {
                    v0.v_pending_unread()
                } else {
                    B_PUMP as nat
                })) || (v0.v_conn_spec().v_phase_spec() is Open && !(v4.v_conn_spec().v_phase_spec() is Open))
            &&& v0.v_conn_spec().v_stream_backlog() ==> prog.2 >= 1
        }),
{
    reveal(drain_post);
    reveal(step_post);
    reveal(crypto_post);
    let c0 = va.h3s.conn;
    let c1 = v1.h3s.conn;
    assert(v_rec_measure(c1) <= v_rec_measure(c0));
    assert(v1.v_crypto_pending_spec() == va.v_crypto_pending_spec());
    assert(v1.v_pending_unread() == va.v_pending_unread());
}

/// `pump_backlog` moves TLS by reading CRYPTO bytes alone: the feed's and the refeed's.
#[verifier::spinoff_prover]
proof fn lemma_pump_tls(v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
    ensures
        tls_fed_by(v1.tls, v3.tls, r.tls),
{
    hide(qs_ensures_feed);
    reveal(pump_feed);
    reveal(pump_refeed);
    lemma_fed_none(v1.tls, r.tls);
    lemma_fed_none(v2.tls, r.tls);
    if v2 != v1 {
        let (l, ok, w, wb) = choose|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(v1, v2, l, now, r, v1.v_conn_spec().v_live(PacketKind::OneRtt), B_PUMP as nat, ok, w, wb);
        lemma_feed_tls(v1, v2, l, now, r, v1.v_conn_spec().v_live(PacketKind::OneRtt), B_PUMP as nat, ok, w, wb);
    }
    if v3.tls != v2.tls {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
        lemma_feed_tls(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb);
    }
    lemma_fed_trans(v1.tls, v2.tls, v3.tls, r.tls);
}

/// `pump_backlog` logs the stash's packets alone, and calls TLS with this call's draw.
#[verifier::spinoff_prover]
proof fn lemma_pump_heard(v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
    ensures
        log_by(v1.log, v3.log, stashed(v2), r.tls),
{
    reveal(pump_feed);
    reveal(pump_refeed);
    lemma_by_refl(v1.log, None, r.tls);
    lemma_by_refl(v2.log, None, r.tls);
    if !(v3 == (SpecQuicServer { stash: v3.stash, ..v2 })) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        reveal(crate::api_spec::qs_taken::rx_logged);
        lemma_rx_by(v2.log, s2b.log, d, r.tls);
        lemma_by_trans(v2.log, s2b.log, s3.log, Some(d), r.tls);
    }
    lemma_by_trans(v1.log, v2.log, v3.log, stashed(v2), r.tls);
}

/// TLS's run is under way on an open connection whose 1-RTT space is not live.
proof fn lemma_undone(v: SpecQuicServer)
    requires
        qsg_core_ok(v),
        tls::api_spec::tls_left_ok(v.tls),
        v.h3s.conn.v_phase_spec() is Open,
        !v.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        undone(v.tls.cfg, v.tls.tp, v.log),
{
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
    reveal(crate::api_spec::qs_tls::ran_ok);
}

/// And so at a pump's start, if it is after the pump's first steps, which leave TLS alone.
proof fn lemma_pump_undone(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, drained: bool)
    requires
        qsg_core_ok(v0),
        tls::api_spec::tls_left_ok(v0.tls),
        drain_post(v0, va, drained),
        step_post(va, v1),
        v1.h3s.conn.v_phase_spec() is Open,
        !v1.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        undone(v0.tls.cfg, v0.tls.tp, v0.log),
{
    reveal(drain_post);
    reveal(step_post);
    lemma_kept_elim(v1.h3s.conn, va.h3s.conn);
    lemma_undone(v0);
}

/// The packets a pump logs are 1-RTT packets of a datagram kept until the handshake completed.
#[verifier::spinoff_prover]
proof fn lemma_pump_late(v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, was: bool, now: u64, r: SpecRand)
    requires
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        crypto_post(v1, v2),
        exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger] pump_refeed_post(was, v2, now, r, s2b, s3, v3),
        !was && v1.h3s.conn.v_phase_spec() is Open ==> undone(v1.tls.cfg, v1.tls.tp, v1.log),
    ensures
        late(v1.tls.cfg, v1.tls.tp, v1.log, v3.log),
{
    reveal(pump_feed);
    reveal(pump_refeed);
    lemma_by_refl(v1.log, None, r.tls);
    lemma_app_refl(v2.log);
    crate::api_spec::qs_held::lemma_ext_refl(v2.log);
    if !was && v2.h3s.conn.v_live(PacketKind::OneRtt) && v2.h3s.conn.v_phase_spec() is Open && v2.stash is Some && !(v3 == (SpecQuicServer {
        stash: v3.stash,
        ..v2
    })) {
        assert(v1.h3s.conn.v_phase_spec() is Open) by {
            reveal(crypto_post);
        }
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        reveal(crate::api_spec::qs_taken::rx_logged);
        reveal(crate::api_spec::qs_taken::rx_ext);
        lemma_app_tls(v2.log, s2b.log, s3.log, r.tls);
        assert(crate::api_spec::qs_held::log_ext(v2.log, s3.log)) by {
            reveal(log_by);
            crate::api_spec::qs_held::lemma_ext_trans(v2.log, s2b.log, s3.log);
        }
    }
    lemma_late(v1.tls.cfg, v1.tls.tp, v1.log, v2.log, v3.log, r.tls);
}

/// An open connection's pump is its three steps, in order (`pump_mid`).
proof fn lemma_pump_mid(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        drain_post(v0, va, drained),
        step_post(va, v1),
        v1.h3s.conn.now == quic::api_spec::ld_run::clamped(now, v0.h3s.conn.now),
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        crate::api_spec::tls_broke::tls_told(v0, v2),
        kp_step(va, v1),
        kp_step(v1, v2),
        kp_step(v3, v4),
        kp_ok(v0),
        kp_ok(v3),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
        v2.stash == v0.stash,
        v0.h3s.conn.v_phase_spec() is Open,
        v2.h3s.conn.v_phase_spec() is Open ==> qsg_core_ok(v2),
        crate::api_spec::qs_second::mid_told(v2),
    ensures
        pump_mid(v0, now, r, v4, ev, v1, v2, v3),
{
    reveal(drain_post);
    reveal(step_post);
    lemma_kp_step_glue(v0, v1);
    lemma_kp_step_glue(v1, v2);
    lemma_kp_step_glue(v3, v4);
    assert(crate::api_spec::tls_broke::tls_told(v1, v2)) by {
        reveal(crate::api_spec::tls_broke::tls_told);
    }
    assert(v2.h3s.conn.v_phase_spec() is Open ==> crate::api_spec::qs_ensures::open_told(v1, v2)) by {
        reveal(crate::api_spec::qs_tls::ran_ok);
    }
}

/// The progress, measure and CIDs of a pump (`qs_ensures_pump_backlog`), and that its steps before the crypto one leave
/// 1-RTT as it was.
#[verifier::spinoff_prover]
proof fn lemma_pump_rel(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, refed: bool, was: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        drain_post(v0, va, drained),
        step_post(va, v1),
        crypto_post(v1, v2),
        refeed_post2(v2, v3, refed),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
        conn_cids_by(v0.h3s.conn, v3.h3s.conn, qs_rand_cids(r)),
        h3_load_ok(v0.h3s.h3),
        h3_load_ok(v1.h3s.h3),
        h3_load_ok(v2.h3s.h3),
        h3_load_ok(v4.h3s.h3),
        v1.h3s.conn.v_live(PacketKind::OneRtt) == was,
        exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refeed_post(was, v2, now, r, s2b, s3, v3),
        h3s_talked(v0.h3s.emitted, v0.h3s.heard, v4.h3s.emitted, v4.h3s.heard),
        h3s_own_kept(v0.h3s, v4.h3s),
        v4.h3s.refused == v0.h3s.refused,
        v4.h3s.parts == v0.h3s.parts,
        v4.h3s.h3.v_goaways() == v0.h3s.h3.v_goaways(),
        qs_left_kept(v0, v4),
        crate::told::h3s_told_kept(v0.h3s, v4.h3s),
        v0.h3s.conn.v_phase_spec() is Closed ==> !quic::conn::v_rec_left(v4.h3s.conn),
        v0.h3s.conn.v_phase_spec() is Closed && v0.h3s.conn.v_closed_retired() ==> h3::api::h3_droppable(v4.h3s.h3),
    ensures
        qs_ensures_pump_backlog(v0, v4, now, r, Seq::empty(), ev, pump_prog(va, v1, v2, drained)),
        was == v0.h3s.conn.v_live(PacketKind::OneRtt),
        // Only the feeds move TLS.
        v1.tls == v0.tls,
        v4.tls == v3.tls,
        v1.log == v0.log,
{
    reveal(drain_post);
    reveal(step_post);
    reveal(crypto_post);
    reveal(refeed_post2);
    lemma_settle_meas(v3, v4, ev);
    lemma_kept_elim(v1.h3s.conn, va.h3s.conn);
    reveal(conn_rec_kept);
    assert(v4.h3s.conn.v_phase_spec() is Open ==> v2.h3s.conn.v_phase_spec() is Open);
    lemma_pump_progress(v0, va, v1, v2, v4, drained);
    lemma_pump_measure(v0, va, v1, v2, v3, v4, drained, refed);
    crate::cids::lemma_settle_cids(v3, v4, Seq::empty(), ev);
    lemma_cids_by_trans(v0.h3s.conn, v3.h3s.conn, v4.h3s.conn, qs_rand_cids(r));
    crate::latch::lemma_live_settle(v3, v4, Seq::empty(), ev);
}

/// `lemma_pump_post`'s connection that had ended and is not Closed (split off it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_pump_unsampled(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        !(v0.h3s.conn.v_phase_spec() is Open),
        !(v0.h3s.conn.v_phase_spec() is Closed),
        drain_post(v0, va, drained),
        step_post(va, v1),
        crypto_post(v1, v2),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        super::cuts::unsampled(v0.h3s.conn.ld, v4.h3s.conn.ld),
{
    assert(va.h3s.conn == v0.h3s.conn) by {
        reveal(drain_post);
    }
    assert(conn_step_backlog_step(va.h3s.conn, v1.h3s.conn)) by {
        reveal(step_post);
    }
    assert(v2 == v1) by {
        reveal(crypto_post);
    }
    super::cuts::lemma_unsampled_steps(v0, v1, v2, v3, v4, now, r, ev);
}

/// `pump_backlog`'s relation from its steps' outcomes (`pump_step`, D13).
#[verifier::spinoff_prover]
pub proof fn lemma_pump_post(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer, v4: SpecQuicServer, drained: bool, refed: bool, was: bool, now: u64, r: SpecRand,
    ev: Seq<AppEvent>)
    requires
        v0.h3s.conn.rs is Some,
        drain_post(v0, va, drained),
        step_post(va, v1),
        v1.h3s.conn.now == quic::api_spec::ld_run::clamped(now, v0.h3s.conn.now),
        crypto_post(v1, v2),
        qsg_core_ok(v0),
        qsg_core_ok(v2),
        tls::api_spec::tls_left_ok(v0.tls),
        refeed_post2(v2, v3, refed),
        pump_feed(v1, v2, now, r),
        crate::api_spec::qs_second::mid_told(v2),
        pump_refeed(v2, v3, now, r),
        // the key phase: only the refeed opens packets
        kp_step(va, v1),
        kp_step(v1, v2),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
        conn_cids_by(v0.h3s.conn, v3.h3s.conn, qs_rand_cids(r)),
        ev.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
        crate::api_spec::qs_view::peer_told(v4.h3s.conn, v4.tls),
        h3_load_ok(v0.h3s.h3),
        h3_load_ok(v1.h3s.h3),
        h3_load_ok(v2.h3s.h3),
        h3_load_ok(v4.h3s.h3),
        quic::h3_server_api::h3s_held_ok(v4.h3s),
        kp_ok(v0),
        kp_step(v0, v2),
        crate::api_spec::tls_broke::tls_told(v0, v2),
        v1.h3s.conn.v_live(PacketKind::OneRtt) == was,
        v2.stash == v0.stash,
        exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refeed_post(was, v2, now, r, s2b, s3, v3),
        kp_ok(v3),
        kp_step(v3, v4),
        h3s_talked(v0.h3s.emitted, v0.h3s.heard, v4.h3s.emitted, v4.h3s.heard),
        h3s_own_kept(v0.h3s, v4.h3s),
        v4.h3s.refused == v0.h3s.refused,
        v4.h3s.parts == v0.h3s.parts,
        v4.h3s.h3.v_goaways() == v0.h3s.h3.v_goaways(),
        crate::api_spec::qs_tls::ran_ok(v4.log, v4.tls),
        crate::api_spec::tls_broke::unbroken(v4),
        crate::api_spec::qs_credit::few_told(v4),
        crate::api_spec::qs_link::rx_pkts(v4.v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(v4.log),
        crate::api_spec::qs_gone::gone_told(v4),
        quic::conn::conn_ld_ok(v0.v_conn_spec()) && quic::conn::conn_ld_ok(v4.v_conn_spec()),
        crate::api_spec::qs_gone::timer_told(v0),
        quic::api_spec::conn_fed::trs_lawful(v0.v_conn_spec()),
        quic::api_spec::conn_fed::trs_lawful(v4.v_conn_spec()),
        v4.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(v4.v_conn_spec()),
        quic::api::conn::conn_inv(v4.v_conn_spec()),
    ensures
        pump_step(v0, now, r, v4, ev, pump_prog(va, v1, v2, drained)),
{
    crate::ended::lemma_left_backlog(v0, va, v1, v2, v3, v4, drained, now, r, ev);
    assert(crate::told::h3s_told_kept(v0.h3s, v4.h3s)) by {
        assert(v1.h3s.conn.v_phase_spec() is Open ==> v0.h3s.conn.v_phase_spec() is Open) by {
            reveal(drain_post);
            reveal(step_post);
        }
        lemma_front_took(v0, va, v1, drained);
        crate::told::lemma_told_pumped(v0, v1, v2, v3, v4, now, r, ev);
    }
    lemma_pump_rel(v0, va, v1, v2, v3, v4, drained, refed, was, now, r, ev);
    lemma_pump_tls(v1, v2, v3, now, r);
    lemma_pump_heard(v1, v2, v3, now, r);
    if !was && v1.h3s.conn.v_phase_spec() is Open {
        lemma_pump_undone(v0, va, v1, drained);
    }
    lemma_pump_late(v1, v2, v3, was, now, r);
    assert(kp_ok(v4));
    assert(v4.stash == v0.stash || v4.stash is None) by {
        reveal(refeed_post2);
    }
    super::paths::lemma_pump_paths(v0, va, v1, v2, v3, v4, drained, refed, ev);
    assert(pump_chals(v0, now, r, v4, v2, v3));
    if v0.h3s.conn.v_phase_spec() is Open {
        lemma_pump_mid(v0, va, v1, v2, v3, v4, drained, now, r, ev);
    } else if !(v0.h3s.conn.v_phase_spec() is Closed) {
        lemma_pump_unsampled(v0, va, v1, v2, v3, v4, drained, now, r, ev);
    }
    crate::cids::lemma_settle_cids(v3, v4, Seq::empty(), ev);
    crate::why_known::lemma_settle_aside(v3, v4, ev);
    lemma_pump_kp(v0, v2, v3, v4, was, now, r);
    super::sends::lemma_pump_sent(v0, va, v1, v2, v3, v4, drained, now, r, ev);
    super::recs::lemma_pump_recs(v0, va, v1, v2, v3, v4, drained, now, r, ev);
    crate::shut::lemma_pump_rest(v1, v2, v3, v4, now, r, ev);
    if stash_on_path(v0) {
        super::feds::lemma_pump_feds(v0, va, v1, v2, v3, v4, drained, now, r, ev);
    }
    super::stamps::lemma_pump_stamps(v0, va, v1, v2, v3, v4, drained, now, r, ev);
    reveal(pump_step);
}

/// What `pump_run` did before `settle`: `v0` as it began, `va` after h3's drain, `v1` after the connection's step, `v2` after TLS's feed,
/// `v3` after the refeed.
#[verifier::opaque]
spec fn run_to(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, drained: bool, refed: bool,
    was: bool, now: u64, r: SpecRand) -> bool {
    &&& v0.h3s.conn.rs is Some
    &&& drain_post(v0, va, drained)
    &&& step_post(va, v1)
    &&& v1.h3s.conn.now == quic::api_spec::ld_run::clamped(now, v0.h3s.conn.now)
    &&& crypto_post(v1, v2)
    &&& qsg_core_ok(v0)
    &&& qsg_core_ok(v2)
    &&& tls::api_spec::tls_left_ok(v0.tls)
    &&& refeed_post2(v2, v3, refed)
    &&& pump_feed(v1, v2, now, r)
    &&& pump_refeed(v2, v3, now, r)
    // the key phase: only the refeed opens packets
    &&& kp_step(va, v1)
    &&& kp_step(v1, v2)
    &&& conn_cids_by(v0.h3s.conn, v2.h3s.conn, qs_rand_cids(r))
    &&& conn_cids_by(v2.h3s.conn, v3.h3s.conn, qs_rand_cids(r))
    &&& h3_load_ok(v0.h3s.h3)
    &&& h3_load_ok(v1.h3s.h3)
    &&& h3_load_ok(v2.h3s.h3)
    &&& kp_ok(v0)
    &&& kp_step(v0, v2)
    &&& crate::api_spec::tls_broke::tls_told(v0, v2)
    &&& v1.h3s.conn.v_live(PacketKind::OneRtt) == was
    &&& v2.stash == v0.stash
    &&& exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger] pump_refeed_post(was, v2, now, r, s2b, s3, v3)
    &&& crate::api_spec::qs_second::mid_told(v2)
    &&& kp_ok(v3)
}

/// `pump_run`'s end: its steps' outcomes are `pump_step`, h3 quiet in all but `settle` (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_pump_end(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, drained: bool, refed: bool, was: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        run_to(v0, va, v1, v2, v3, drained, refed, was, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
        ev.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
        h3_load_ok(v4.h3s.h3),
        quic::h3_server_api::h3s_held_ok(v4.h3s),
        kp_step(v3, v4),
        crate::api_spec::qs_tls::ran_ok(v4.log, v4.tls),
        crate::api_spec::tls_broke::unbroken(v4),
        crate::api_spec::qs_credit::few_told(v4),
        crate::api_spec::qs_view::peer_told(v4.h3s.conn, v4.tls),
        crate::api_spec::qs_gone::gone_told(v4),
        quic::conn::conn_ld_ok(v0.v_conn_spec()) && quic::conn::conn_ld_ok(v4.v_conn_spec()),
        crate::api_spec::qs_gone::timer_told(v0),
        crate::api_spec::qs_link::rx_pkts(v4.v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(v4.log),
        quic::api_spec::conn_fed::trs_lawful(v0.v_conn_spec()),
        quic::api_spec::conn_fed::trs_lawful(v4.v_conn_spec()),
        v4.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(v4.v_conn_spec()),
        quic::api::conn::conn_inv(v4.v_conn_spec()),
    ensures
        pump_step(v0, now, r, v4, ev, pump_prog(va, v1, v2, drained)),
{
    reveal(run_to);
    lemma_cids_by_trans(v0.h3s.conn, v2.h3s.conn, v3.h3s.conn, qs_rand_cids(r));
    lemma_front_silent(v0, va, v1, drained);
    crate::talked::lemma_quiet_backlog(v0, v1, v2, v3, v4, now, r, ev);
    lemma_pump_post(v0, va, v1, v2, v3, v4, drained, refed, was, now, r, ev);
}

/// `pump_refeed`'s key phase from `v2` to `v3`: `pump_refeed_kp`, refed when `was` (1-RTT complete before the CRYPTO
/// feed) was false.
pub open spec fn pump_refeed_post(was: bool, v2: SpecQuicServer, now: u64, r: SpecRand, s2b: SpecQuicServer,
    s3: SpecQuicServer, v3: SpecQuicServer) -> bool {
    pump_refeed_kp(
        !was && v2.h3s.conn.v_live(PacketKind::OneRtt) && v2.h3s.conn.v_phase_spec() is Open && v2.stash is Some,
        v2.stash,
        v2,
        now,
        r,
        s2b,
        s3,
        v3,
    )
}

/// The stash is no part of what the log says.
proof fn lemma_unstashed_logged(v0: SpecQuicServer, v1: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        v1 == (SpecQuicServer { stash: None, ..v0 }),
        crate::api_spec::qs_taken::rx_logged(v1, n, d),
    ensures
        crate::api_spec::qs_taken::rx_logged(v0, n, d),
{
    reveal(crate::api_spec::qs_taken::rx_logged);
    reveal(crate::api_spec::qs_link::pkts_told);
    reveal(crate::api_spec::qs_taken::recs_told);
}

/// `lemma_pump_refed`'s step relations, from the refeed's `s2b` (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_pump_refed_steps(v0: SpecQuicServer, vf: SpecQuicServer, va: SpecQuicServer, d: Seq<u8>, p: PathId,
    was: bool, now: u64, r: SpecRand, s2b: SpecQuicServer)
    requires
        v0.stash == Some((d, p)),
        !was,
        v0.h3s.conn.v_live(PacketKind::OneRtt),
        v0.h3s.conn.v_phase_spec() is Open,
        refeed_post(SpecQuicServer { stash: None, ..v0 }, vf, d, p, now, r, d.len(), s2b),
        qs_aead_close(vf, va, now),
    ensures
        pump_refeed(v0, va, now, r),
        pump_refeed_post(was, v0, now, r, s2b, vf, va),
{
    reveal(quic::api_spec::conn_paths::v_armed);
    reveal(quic::api_spec::conn_paths::v_due);
    let v1 = SpecQuicServer { stash: None, ..v0 };
    reveal(refeed_post);
    lemma_unstashed_logged(v0, v1, s2b, d);
    assert(conn_cids_by(s2b.h3s.conn, va.h3s.conn, qs_rand_cids(r))) by {
        let n = d.len();
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, vf, Level::OneRtt, now, r, true, n, ok, w, wb);
        lemma_cids_by_trans(s2b.h3s.conn, vf.h3s.conn, va.h3s.conn, qs_rand_cids(r));
    }
    assert(pump_refeed_post(was, v0, now, r, s2b, vf, va));
    assert(qs_nn(v1) == qs_nn(v0));
    assert(pump_refed(v0, vf, now, r, d, p, s2b));
    assert(pump_refeed(v0, va, now, r)) by {
        reveal(pump_refeed);
    }
}

/// `lemma_pump_refed`'s frame, from the refeed's `s2b` (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_pump_refed_kept(v0: SpecQuicServer, vf: SpecQuicServer, va: SpecQuicServer, d: Seq<u8>, p: PathId,
    now: u64, r: SpecRand, s2b: SpecQuicServer)
    requires
        v0.stash == Some((d, p)),
        v0.h3s.conn.v_live(PacketKind::OneRtt),
        v0.h3s.conn.v_phase_spec() is Open,
        refeed_post(SpecQuicServer { stash: None, ..v0 }, vf, d, p, now, r, d.len(), s2b),
        qs_aead_close(vf, va, now),
        h3_load_ok(va.h3s.h3),
        conn_inv(va.h3s.conn),
        va.h3s.conn.v_rx_measure() <= rx_cap(),
        va.h3s.conn.v_phase_spec() is Open ==> vf.h3s.conn.v_phase_spec() is Open,
    ensures
        refeed_post2(v0, va, true),
{
    let v1 = SpecQuicServer { stash: None, ..v0 };
    lemma_refeed_meas(v1, vf, d, p, now, r, d.len(), s2b);
    super::paths::lemma_refeed_paths(v1, vf, d, p, now, r, d.len(), s2b);
    lemma_aead_close_kept(vf, va, now);
    super::paths::lemma_qs_paths_same(vf, va);
    reveal(refeed_post);
    super::paths::lemma_qs_paths_refeed(v0, vf, p);
    reveal(refeed_post2);
    reveal(conn_rec_kept);
}

/// `pump_refeed`'s outcome when it refeeds the stash `d` of `v0`: to `vf`, then AEAD_LIMIT_REACHED's check to `va`.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_refed(v0: SpecQuicServer, vf: SpecQuicServer, va: SpecQuicServer, d: Seq<u8>, p: PathId,
    was: bool, now: u64, r: SpecRand)
    requires
        v0.stash == Some((d, p)),
        d.len() <= MAX_UDP_PAYLOAD,
        !was,
        v0.h3s.conn.v_live(PacketKind::OneRtt),
        v0.h3s.conn.v_phase_spec() is Open,
        exists|w: SpecQuicServer| #[trigger]
            refeed_post(SpecQuicServer { stash: None, ..v0 }, vf, d, p, now, r, d.len(), w),
        qs_aead_close(vf, va, now),
        h3_load_ok(va.h3s.h3),
        conn_inv(va.h3s.conn),
        v_loads_ok(vf.h3s.conn),
        vf.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(vf.h3s.conn),
        va.h3s.conn.v_rx_measure() <= rx_cap(),
        va.h3s.conn.v_phase_spec() is Open ==> vf.h3s.conn.v_phase_spec() is Open,
    ensures
        conn_cids_by(v0.h3s.conn, va.h3s.conn, qs_rand_cids(r)),
        refeed_post2(v0, va, true),
        // Acceptance (rule 5): a stop is the pipeline's or the 1-RTT feed's, with its code.
        pump_refeed(v0, va, now, r),
        exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger] pump_refeed_post(was, v0, now, r, s2b, s3, va),
        va.h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(va.h3s.conn),
        v_loads_ok(va.h3s.conn),
        ev_load(va.h3s.conn) <= ev_load(v0.h3s.conn) + MAX_UDP_PAYLOAD,
{
    let v1 = SpecQuicServer { stash: None, ..v0 };
    let n = d.len();
    let s2b = choose|w: SpecQuicServer| #[trigger] refeed_post(v1, vf, d, p, now, r, n, w);
    super::receive::lemma_refeed_post_cids(v1, vf, d, p, now, r, n, s2b);
    lemma_aead_close_kept(vf, va, now);
    lemma_ev_fed(va.h3s.conn, vf.h3s.conn);
    lemma_pump_refed_kept(v0, vf, va, d, p, now, r, s2b);
    assert(ev_load(vf.h3s.conn) <= ev_load(v0.h3s.conn) + d.len()) by { reveal(refeed_post); }
    if va.h3s.conn.v_phase_spec() is Open {
        lemma_held_fed(va.h3s.conn, vf.h3s.conn);
    }
    lemma_pump_refed_steps(v0, vf, va, d, p, was, now, r, s2b);
}

/// `pump_refeed`'s outcome when it refeeds nothing: at most the stash is dropped (rlimit: apart from the refed arm).
pub proof fn lemma_pump_unrefed(v0: SpecQuicServer, va: SpecQuicServer, was: bool, now: u64, r: SpecRand)
    requires
        va == (SpecQuicServer { stash: va.stash, ..v0 }),
        va.stash is None || va.stash == v0.stash,
        was || !v0.h3s.conn.v_live(PacketKind::OneRtt) || v0.stash is None || !(v0.h3s.conn.v_phase_spec() is Open),
        kp_pre(v0),
        h3_load_ok(v0.h3s.h3),
    ensures
        conn_cids_by(v0.h3s.conn, va.h3s.conn, qs_rand_cids(r)),
        refeed_post2(v0, va, false),
        pump_refeed(v0, va, now, r),
        exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger] pump_refeed_post(was, v0, now, r, s2b, s3, va),
        kp_pre(va),
{
    reveal(refeed_post2);
    reveal(pump_refeed);
    assert(pump_refeed_post(was, v0, now, r, v0, v0, va));
    super::paths::lemma_qs_paths_unstash(v0, va);
    lemma_frames_refl(v0.h3s.conn);
    lemma_kp_same(v0, va);
    lemma_kp_step_pre(v0, va);
}

/// `pump_step`'s key-phase clauses from its steps' (`pump_mid_kp`).
pub proof fn lemma_pump_kp(v0: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, v4: SpecQuicServer, was: bool,
    now: u64, r: SpecRand)
    requires
        was == v0.h3s.conn.v_live(PacketKind::OneRtt),
        kp_ok(v0),
        kp_step(v0, v2),
        crate::api_spec::tls_broke::tls_told(v0, v2),
        v2.stash == v0.stash,
        exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger] pump_refeed_post(was, v2, now, r, s2b, s3, v3),
        kp_ok(v3),
        kp_step(v3, v4),
        v4.stash == v3.stash,
        conn_cids_by(v3.h3s.conn, v4.h3s.conn, qs_rand_cids(r)),
        crate::api_spec::tls_broke::aside_told(v3, v4) && !crate::api_spec::tls_broke::closes_aead(v3, v4),
    ensures
        exists|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer| #[trigger]
            pump_mid_kp(v0, now, r, v4, s2, s2b, s3, s3c),
        v0.kp is Some && was ==> v4.kp == kp_synced(v4.keys, v0.kp) && v4.sec == sec_synced(v4.keys, v0.sec)
            && v4.failed_lh == v0.failed_lh,
{
    let (s2b, s3) = choose|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
        pump_refeed_post(was, v2, now, r, s2b, s3, v3);
    lemma_kp_step_glue(v0, v2);
    lemma_kp_step_glue(v3, v4);
    if !pump_refeeds(v0, v2) {
        lemma_frames_refl(v2.h3s.conn);
        lemma_kp_same(v2, v3);
        lemma_kp_step_trans(v0, v2, v3);
        lemma_kp_step_trans(v0, v3, v4);
        lemma_kp_step_glue(v0, v4);
    }
    assert(pump_mid_kp(v0, now, r, v4, v2, s2b, s3, v3));
}

/// `pump_crypto`'s relation when it feeds nothing.
proof fn lemma_pump_idle(v0: SpecQuicServer, now: u64, r: SpecRand)
    requires
        v_crypto_held_ok(v0.h3s.conn),
        conn_inv(v0.h3s.conn),
        v0.h3s.conn.v_phase_spec() is Open ==> !v0.v_crypto_pending_spec(),
    ensures
        crypto_post(v0, v0),
        pump_feed(v0, v0, now, r),
        kp_step(v0, v0),
        v_loads_ok(v0.h3s.conn),
        conn_cids_by(v0.h3s.conn, v0.h3s.conn, qs_rand_cids(r)),
{
    reveal(crypto_post);
    reveal(pump_feed);
    lemma_kept_refl(v0.h3s.conn);
    lemma_frames_refl(v0.h3s.conn);
    lemma_kp_same(v0, v0);
    lemma_held_fed(v0.h3s.conn, v0.h3s.conn);
}

/// `pump_crypto`'s relation from its feed's.
#[verifier::spinoff_prover]
proof fn lemma_pump_fed(v0: SpecQuicServer, v: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, ok: bool, w: SpecQuicServer,
    wb: Seq<u8>)
    requires
        qs_ensures_feed(v0, v, l, now, r, was, B_PUMP as nat, ok, w, wb),
        was == v0.h3s.conn.v_live(PacketKind::OneRtt),
        pump_level(v0, l),
        v_crypto_held_ok(v0.h3s.conn),
        v0.h3s.conn.v_phase_spec() is Open,
        v.stash == v0.stash,
        conn_inv(v.h3s.conn),
        v0.v_crypto_pending_spec() ==> v_crypto_read_len(v0.h3s.conn, level_kind(l), B_PUMP) == pu_min(v0),
    ensures
        crypto_post(v0, v),
        pump_feed(v0, v, now, r),
        v_crypto_held_ok(v.h3s.conn),
        conn_cids_by(v0.h3s.conn, v.h3s.conn, qs_rand_cids(r)),
        ev_load(v.h3s.conn) == ev_load(v0.h3s.conn),
        v_loads_ok(v.h3s.conn),
        v.h3s.h3 == v0.h3s.h3,
{
    reveal(crypto_post);
    reveal(pump_feed);
    reveal(qs_ensures_feed);
    lemma_ev_fed(v.h3s.conn, v0.h3s.conn);
    lemma_held_fed(v.h3s.conn, v0.h3s.conn);
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// h3's drain once the connection has left Open and h3 still tracks a stream (ruling QSG-R3).
    #[verifier::spinoff_prover]
    fn pump_drain(&mut self, Tracked(b): Tracked<&mut Budget>) -> (drained: bool)
        requires
            old(self).s.wf(),
            old(b).n() >= x_pump_drain(),
        ensures
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            final(self).keys == old(self).keys,
            drain_post(old(self).view(), final(self).view(), drained),
            h3_load_ok(old(self).view().h3s.h3),
            final(self).view() == (SpecQuicServer { h3s: final(self).view().h3s, ..old(self).view() }),
            final(self).view().h3s.conn == old(self).view().h3s.conn,
            old(b).n() - final(b).n() <= x_pump_drain(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small(),
    {
        reveal(drain_post);
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let ph = self.s.phase(Tracked(b));
        if matches!(ph, Phase::Open) {
            return false;
        }
        if self.s.h3_droppable(Tracked(b)) {
            return false;
        }
        self.s.drain_h3(Tracked(b));
        true
    }

    /// The connection's `backlog_step`, then the key sync.
    #[verifier::spinoff_prover]
    fn pump_step(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (was: bool)
        requires
            old(self).s.wf(),
            qsg_core_ok(old(self).view()),
            old(self).view().keys.len() == 3,
            ended_ok(old(self).view()),
            v_crypto_held_ok(old(self).view().h3s.conn),
            old(b).n() >= x_pump_step(),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            step_post(old(self).view(), final(self).view()),
            final(self).view().h3s.conn.now == quic::api_spec::ld_run::clamped(now, old(self).view().h3s.conn.now),
            kp_step(old(self).view(), final(self).view()),
            final(self).view() == (SpecQuicServer { h3s: final(self).view().h3s, keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec, ..old(self).view() }),
            was == final(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            h3_load_ok(final(self).view().h3s.h3),
            v_crypto_held_ok(final(self).view().h3s.conn),
            ev_load(final(self).view().h3s.conn) <= ev_load(old(self).view().h3s.conn) + B_PUMP as nat + 1,
            qsg_core_ok(final(self).view()),
            ended_ok(final(self).view()),
            qsg_keys_ok(final(self).view()),
            old(b).n() - final(b).n() <= x_pump_step(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_backlog(),
    {
        proof {
            reveal(quic::api_spec::conn_paths::v_armed);
            reveal(quic::api_spec::conn_paths::v_due);
        }
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_bpump_le(self.s.mem_len());
        }
        self.s.backlog_step(now, Tracked(b));
        proof {
            let c0 = v0.h3s.conn;
            let c1 = self.view().h3s.conn;
            self.s.lemma_wf();
            lemma_tp_kept_of(c1, c0);
            lemma_core_kept(v0, self.view());
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            lemma_backlog_events(c0, c1);
            lemma_kept_elim(c1, c0);
            assert(ended_ok(self.view())) by {
                reveal(ended_ok);
            }
            assert(v_crypto_held_ok(c1)) by {
                assert forall|k: PacketKind| #[trigger] c1.v_crypto_held(k) <= MAX_CRYPTO_BUFFER
                    && c1.v_crypto_base_spec(k) <= c1.v_crypto_contiguous_spec(k)
                    && c1.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD by {
                    assert(c0.v_crypto_held(k) <= MAX_CRYPTO_BUFFER);
                    assert(c0.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
                }
            }
        }
        let ghost vm = self.view();
        proof {
            lemma_kp_same(v0, vm);
        }
        self.sync_keys(Tracked(b));
        proof {
            lemma_kp_step_trans(v0, vm, self.view());
            lemma_ended_same(self.view(), vm);
            reveal(step_post);
            self.s.lemma_wf();
        }
        self.s.is_live(PacketKind::OneRtt, Tracked(b))
    }

    /// The level `pump_crypto` feeds: none if the connection has left Open or no bytes wait there.
    #[verifier::spinoff_prover]
    fn pump_next(&self, was: bool, Tracked(b): Tracked<&mut Budget>) -> (res: Option<Level>)
        requires
            self.s.wf(),
            qsg_core_ok(self.view()),
            was == self.view().h3s.conn.v_live(PacketKind::OneRtt),
            ended_ok(self.view()),
            v_crypto_held_ok(self.view().h3s.conn),
            old(b).n() >= 3 * k_h3s(),
        ensures
            res matches Some(l) ==> self.view().h3s.conn.v_phase_spec() is Open && on_level(self.view(), l) && (was ==> l is OneRtt)
                && level_rank(l) >= level_rank(self.view().level) && pump_level(self.view(), l)
                && (self.view().v_crypto_pending_spec() ==> v_crypto_read_len(self.view().h3s.conn, level_kind(l), B_PUMP) == pu_min(
                self.view(),
            )),
            res is None && self.view().h3s.conn.v_phase_spec() is Open ==> !self.view().v_crypto_pending_spec(),
            old(b).n() - final(b).n() <= 3 * k_h3s(),
            final(b).asked() <= old(b).asked(),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
            assert(v_crypto_drained(c0, PacketKind::Initial) || c0.v_live(PacketKind::Initial));
            assert(v_crypto_drained(c0, PacketKind::Handshake) || c0.v_live(PacketKind::Handshake));
            assert(v_crypto_drained(c0, PacketKind::OneRtt) || c0.v_live(PacketKind::OneRtt));
        }
        let ph = self.s.phase(Tracked(b));
        if !matches!(ph, Phase::Open) {
            return None;
        }
        let l: Level;
        let fed: bool;
        if was {
            let u1 = self.s.crypto_unread(PacketKind::OneRtt, Tracked(b));
            l = Level::OneRtt;
            fed = u1 > 0;
        } else {
            let ui = if matches!(self.level, Level::Initial) {
                self.s.crypto_unread(PacketKind::Initial, Tracked(b))
            } else {
                0
            };
            if ui > 0 {
                l = Level::Initial;
                fed = true;
            } else {
                let uh = if !matches!(self.level, Level::OneRtt) {
                    self.s.crypto_unread(PacketKind::Handshake, Tracked(b))
                } else {
                    0
                };
                l = Level::Handshake;
                fed = uh > 0;
            }
        }
        proof {
            if v0.v_crypto_pending_spec() {
                assert(fed);
                assert(v_crypto_read_len(c0, level_kind(l), B_PUMP) == pu_min(v0));
            }
        }
        if fed {
            Some(l)
        } else {
            None
        }
    }

    /// One level's CRYPTO bytes to TLS, `B_PUMP` at most (legacy `pump_crypto_b`): the lowest level at or above TLS's
    /// with unread bytes, 1-RTT once complete (`was`). Nothing once the connection has left Open.
    #[verifier::spinoff_prover]
    fn pump_crypto(&mut self, now: u64, r: &Rand, was: bool, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            qsg_core_ok(old(self).view()),
            was == old(self).view().h3s.conn.v_live(PacketKind::OneRtt),
            ended_ok(old(self).view()),
            v_crypto_held_ok(old(self).view().h3s.conn),
            old(b).n() >= x_pump_crypto(),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            qsg_core_ok(final(self).view()),
            ended_ok(final(self).view()),
            final(self).view() == (SpecQuicServer {
                h3s: final(self).view().h3s,
                tls: final(self).view().tls,
                keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec,
                level: final(self).view().level,
                init_end: final(self).view().init_end,
                fed_i: final(self).view().fed_i,
                fed_h: final(self).view().fed_h,
                init_rx: final(self).view().init_rx,
                log: final(self).view().log,
                ..old(self).view()
            }),
            crypto_post(old(self).view(), final(self).view()),
            // Acceptance (rule 5): a stop is the feed's, with its code.
            pump_feed(old(self).view(), final(self).view(), now, qs_rand(*r)),
            kp_step(old(self).view(), final(self).view()),
            kp_ok(old(self).view()) ==> crate::api_spec::tls_broke::tls_told(old(self).view(), final(self).view()),
            v_crypto_held_ok(final(self).view().h3s.conn),
            v_loads_ok(final(self).view().h3s.conn),
            h3_load_ok(final(self).view().h3s.h3),
            ev_load(final(self).view().h3s.conn) == ev_load(old(self).view().h3s.conn),
            old(b).n() - final(b).n() <= x_pump_crypto(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_feed(),
    {
        let ghost v0 = self.view();
        match self.pump_next(was, Tracked(b)) {
            None => {
                proof {
                    self.s.lemma_wf();
                    lemma_pump_idle(v0, now, qs_rand(*r));
                    crate::api_spec::tls_broke::lemma_tls_told_on(v0, self.view());
                }
            },
            Some(l) => {
                proof {
                    lemma_feed_cost_le(l, B_PUMP as nat);
                }
                let _res = self.feed(l, now, r, was, B_PUMP as usize, Tracked(b));
                proof {
                    self.s.lemma_wf();
                    lemma_pump_fed(v0, self.view(), l, now, qs_rand(*r), was, _res.0, _res.1@.0, _res.1@.1);
                }
            },
        }
    }

    /// `pump_refeed`'s refed arm: `v0`'s stash `(d, p)`, taken by the caller, put back through the pipeline, then the AEAD
    /// limit's close.
    #[verifier::spinoff_prover]
    fn refeed_stash(&mut self, Ghost(v0): Ghost<SpecQuicServer>, d: &[u8], p: PathId, now: u64, r: &Rand,
        Ghost(was): Ghost<bool>, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            old(self).stash is None,
            old(self).view() == (SpecQuicServer { stash: None, ..v0 }),
            v0.stash == Some((d@, p)),
            d@.len() <= MAX_UDP_PAYLOAD,
            !was,
            v0.h3s.conn.v_live(PacketKind::OneRtt),
            v0.h3s.conn.v_phase_spec() is Open,
            qsg_core_ok(old(self).view()),
            ended_ok(old(self).view()),
            v_crypto_held_ok(v0.h3s.conn),
            v_loads_ok(v0.h3s.conn),
            opt_kp_wf(old(self).kp),
            kp_pre(old(self).view()),
            old(b).n() >= x_refeed(MAX_UDP_PAYLOAD as nat, MAX_UDP_PAYLOAD as nat) + x_aead(),
        ensures
            conn_cids_by(v0.h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash is None,
            qsg_core_ok(final(self).view()),
            ended_ok(final(self).view()),
            final(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(final(self).view().h3s.conn),
            v_loads_ok(final(self).view().h3s.conn),
            refeed_post2(v0, final(self).view(), true),
            pump_refeed(v0, final(self).view(), now, qs_rand(*r)),
            exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
                pump_refeed_post(was, v0, now, qs_rand(*r), s2b, s3, final(self).view()),
            opt_kp_wf(final(self).kp),
            kp_pre(final(self).view()),
            ev_load(final(self).view().h3s.conn) <= ev_load(v0.h3s.conn) + MAX_UDP_PAYLOAD,
            old(b).n() - final(b).n() <= x_refeed(MAX_UDP_PAYLOAD as nat, MAX_UDP_PAYLOAD as nat) + x_aead(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(65_535) + m_feed() + m_h3s_close(0),
    {
        let ghost v1 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_receive_mono(d@.len(), 65_535);
            lemma_refeed_cost_le(d@.len());
        }
        self.refeed(d, p, now, r, d.len(), Tracked(b));
        let ghost vf = self.view();
        proof {
            let s2b = choose|w: SpecQuicServer| #[trigger]
                refeed_post(v1, vf, d@, p, now, qs_rand(*r), d@.len() as nat, w);
            lemma_refeed_meas(v1, vf, d@, p, now, qs_rand(*r), d@.len() as nat, s2b);
        }
        self.aead_close(now, Tracked(b));
        proof {
            self.s.lemma_wf();
            lemma_ended_kept(self.view(), vf);
            lemma_pump_refed(v0, vf, self.view(), d@, p, was, now, qs_rand(*r));
        }
    }

    /// The stash refed once TLS has completed during this pump (D13), while the connection is open; the stash is
    /// dropped once 1-RTT is complete either way.
    #[verifier::spinoff_prover]
    fn pump_refeed(&mut self, was: bool, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (refed: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            qsg_core_ok(old(self).view()),
            ended_ok(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(old(self).view().h3s.conn),
            v_loads_ok(old(self).view().h3s.conn),
            opt_kp_wf(old(self).kp),
            kp_pre(old(self).view()),
            old(b).n() >= x_pump_refeed(),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls.wf(),
            stash_wf(final(self).stash),
            qsg_core_ok(final(self).view()),
            ended_ok(final(self).view()),
            final(self).view().keys.len() == old(self).view().keys.len(),
            final(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(final(self).view().h3s.conn),
            v_loads_ok(final(self).view().h3s.conn),
            refeed_post2(old(self).view(), final(self).view(), refed),
            // Acceptance (rule 5): a stop is the pipeline's or the 1-RTT feed's, with its code.
            pump_refeed(old(self).view(), final(self).view(), now, qs_rand(*r)),
            exists|s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
                pump_refeed_post(was, old(self).view(), now, qs_rand(*r), s2b, s3, final(self).view()),
            opt_kp_wf(final(self).kp),
            kp_pre(final(self).view()),
            ev_load(final(self).view().h3s.conn) <= ev_load(old(self).view().h3s.conn) + MAX_UDP_PAYLOAD,
            old(b).n() - final(b).n() <= x_pump_refeed(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(65_535) + m_feed() + m_h3s_close(0),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_cost_floor(self.s.mem_len(), 0, 0);
        }
        let live = self.s.is_live(PacketKind::OneRtt, Tracked(b));
        if was || !live {
            proof {
                lemma_pump_unrefed(v0, self.view(), was, now, qs_rand(*r));
            }
            return false;
        }
        let st = self.stash.take();
        proof {
            lemma_ended_same(self.view(), v0);
        }
        // The stash's datagram drops at the end of this call: one allocation (ruling QSG-R7).
        tick(Tracked(b), 1);
        match st {
            None => {
                proof {
                    lemma_pump_unrefed(v0, self.view(), was, now, qs_rand(*r));
                }
                false
            },
            Some((v, p)) => {
                let ph = self.s.phase(Tracked(b));
                if !matches!(ph, Phase::Open) {
                    proof {
                        lemma_pump_unrefed(v0, self.view(), was, now, qs_rand(*r));
                    }
                    return false;
                }
                proof {
                    lemma_frames_refl(v0.h3s.conn);
                    lemma_kp_same(v0, self.view());
                    lemma_kp_step_pre(v0, self.view());
                }
                self.refeed_stash(Ghost(v0), v.as_slice(), p, now, r, Ghost(was), Tracked(b));
                true
            },
        }
    }

    /// `pump_backlog` up to TLS's feed: h3's drain, `backlog_step`, one level's CRYPTO. `(drained, was)` and the servers
    /// after the first two.
    #[verifier::spinoff_prover]
    fn pump_front(&mut self, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (res: (
        bool,
        bool,
        Ghost<(SpecQuicServer, SpecQuicServer)>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_pump_drain() + x_pump_step() + x_pump_crypto(),
        ensures
            final(self).s.wf(),
            final(self).tls.wf(),
            final(self).stash == old(self).stash,
            opt_kp_wf(final(self).kp),
            qsg_core_ok(final(self).view()),
            ended_ok(final(self).view()),
            final(self).view().keys.len() == 3,
            v_crypto_held_ok(final(self).view().h3s.conn),
            v_loads_ok(final(self).view().h3s.conn),
            ev_load(final(self).view().h3s.conn) <= ev_load(old(self).view().h3s.conn) + B_PUMP as nat + 1,
            h3_load_ok(old(self).view().h3s.h3),
            h3_load_ok(res.2@.1.h3s.h3),
            h3_load_ok(final(self).view().h3s.h3),
            drain_post(old(self).view(), res.2@.0, res.0),
            step_post(res.2@.0, res.2@.1),
            res.2@.1.h3s.conn.now == quic::api_spec::ld_run::clamped(now, old(self).view().h3s.conn.now),
            crypto_post(res.2@.1, final(self).view()),
            pump_feed(res.2@.1, final(self).view(), now, qs_rand(*r)),
            res.1 == res.2@.1.h3s.conn.v_live(PacketKind::OneRtt),
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            kp_ok(old(self).view()),
            kp_step(res.2@.0, res.2@.1),
            kp_step(res.2@.1, final(self).view()),
            kp_step(old(self).view(), final(self).view()),
            crate::api_spec::tls_broke::tls_told(old(self).view(), final(self).view()),
            crate::api_spec::qs_second::mid_told(final(self).view()),
            kp_pre(final(self).view()),
            old(b).n() - final(b).n() <= x_pump_drain() + x_pump_step() + x_pump_crypto(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_small() + m_h3s_backlog() + m_feed(),
    {
        let ghost v0 = self.view();
        let drained = self.pump_drain(Tracked(b));
        let ghost va = self.view();
        proof {
            lemma_ended_same(va, v0);
        }
        let was = self.pump_step(now, Tracked(b));
        let ghost v1 = self.view();
        self.pump_crypto(now, r, was, Tracked(b));
        let ghost v2 = self.view();
        proof {
            lemma_cids_by_trans(v0.h3s.conn, v1.h3s.conn, v2.h3s.conn, qs_rand_cids(qs_rand(*r)));
            lemma_frames_refl(v0.h3s.conn);
            lemma_kp_same(v0, va);
            lemma_kp_step_trans(v0, va, v1);
            lemma_kp_step_trans(v0, v1, v2);
            lemma_kp_step_pre(v0, v2);
            self.lemma_mid_told();
            lemma_front_told(v0, va, v1, v2, drained);
        }
        (drained, was, Ghost((va, v1)))
    }

    /// What the feed leaves, before the refeed opens the packet kept.
    #[verifier::spinoff_prover]
    proof fn lemma_mid_told(&self)
        requires
            qsg_core_ok(self.view()),
        ensures
            crate::api_spec::qs_second::mid_told(self.view()),
    {
        let v = self.view();
        let c = v.h3s.conn;
        reveal(crate::api_spec::qs_second::mid_told);
        if c.v_phase_spec() is Open && c.v_live(PacketKind::OneRtt) {
            assert(v.tls.hs.phase is Complete) by {
                reveal(super::inv::qsg_done_ok);
            }
            assert(c.hs.peer_tp is Some) by {
                reveal(super::inv::qsg_known_ok);
                quic::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_tp_known_spec(c);
            }
            assert(crate::api_spec::qs_tls::params_ok(v.log, v.tls)) by {
                reveal(crate::api_spec::qs_tls::ran_ok);
            }
            assert(crate::api_spec::qs_view::tp_told(c, v.tls)) by {
                reveal(super::out::qsg_tp_ok);
            }
        }
    }

    /// What `lemma_pump_end` reads of the server `pump_run` begins with.
    proof fn lemma_run_ready(&self)
        requires
            self.wf(),
        ensures
            self.view().h3s.conn.rs is Some,
            tls::api_spec::tls_left_ok(self.view().tls),
    {
        self.s.lemma_wf();
        quic::api_spec::conn_on::lemma_has_rec(self.view().h3s.conn);
        self.tls.lemma_wf();
    }

    /// What `lemma_pump_end` reads of the server `pump_run` leaves.
    proof fn lemma_run_told(&self)
        requires
            self.wf(),
        ensures
            h3_load_ok(self.view().h3s.h3),
            quic::h3_server_api::h3s_held_ok(self.view().h3s),
            crate::api_spec::qs_tls::ran_ok(self.view().log, self.view().tls),
            crate::api_spec::tls_broke::unbroken(self.view()),
            crate::api_spec::qs_credit::few_told(self.view()),
            crate::api_spec::qs_view::peer_told(self.view().h3s.conn, self.view().tls),
            crate::api_spec::qs_gone::gone_told(self.view()),
            quic::conn::conn_ld_ok(self.view().v_conn_spec()),
            crate::api_spec::qs_link::rx_pkts(self.view().v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(self.view().log),
            quic::api_spec::conn_fed::trs_lawful(self.view().v_conn_spec()),
            self.view().v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(self.view().v_conn_spec()),
            quic::api::conn::conn_inv(self.view().v_conn_spec()),
    {
        self.s.lemma_wf();
        self.lemma_unbroken();
        self.lemma_credit();
    }

    /// `pump_run`'s end: `settle`, and with it the whole of `pump_step`.
    #[verifier::spinoff_prover]
    fn pump_settle(&mut self, now: u64, r: &Rand, drained: bool, refed: bool, was: bool, Ghost(g): Ghost<(
        SpecQuicServer,
        SpecQuicServer,
        SpecQuicServer,
        SpecQuicServer,
    )>, Tracked(b): Tracked<&mut Budget>) -> (ev: CapVec<AppEvent>)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            stash_wf(old(self).stash),
            qsg_core_ok(old(self).view()),
            ended_ok(old(self).view()),
            old(self).view().keys.len() == 3,
            opt_kp_wf(old(self).kp),
            kp_pre(old(self).view()),
            old(self).view().h3s.conn.v_phase_spec() is Open ==> v_crypto_held_ok(old(self).view().h3s.conn),
            v_loads_ok(old(self).view().h3s.conn),
            old(b).n() >= x_settle(qs_events(old(self).view())),
            run_to(g.0, g.1, g.2, g.3, old(self).view(), drained, refed, was, now, qs_rand(*r)),
            crate::api_spec::qs_gone::timer_told(g.0) && quic::conn::conn_ld_ok(g.0.v_conn_spec()),
            quic::api_spec::conn_fed::trs_lawful(g.0.v_conn_spec()),
        ensures
            final(self).wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            pump_step(g.0, now, qs_rand(*r), final(self).view(), ev@, pump_prog(g.1, g.2, g.3, drained)),
            old(b).n() - final(b).n() <= x_settle(qs_events(old(self).view())),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_pump() + m_h3s_small(),
    {
        let ghost v3 = self.view();
        let ev = self.settle(Tracked(b));
        proof {
            self.lemma_run_told();
            lemma_pump_end(g.0, g.1, g.2, g.3, v3, self.view(), drained, refed, was, now, qs_rand(*r), ev@);
        }
        ev
    }

    /// `pump_backlog` within its parts' charges.
    #[verifier::spinoff_prover]
    fn pump_run(&mut self, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (res: (
        CapVec<AppEvent>,
        Ghost<(nat, nat, nat)>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_pump_run(qs_events(old(self).view())),
        ensures
            final(self).wf(),
            res.0.wf(),
            res.0.cap() <= qs_ev_cap(),
            pump_step(old(self).view(), now, qs_rand(*r), final(self).view(), res.0@, res.1@),
            old(b).n() - final(b).n() <= x_pump_run(qs_events(old(self).view())),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_pump(),
    {
        let ghost v0 = self.view();
        proof {
            self.s.lemma_wf();
            self.lemma_run_ready();
            self.lemma_timer();
        }
        let (drained, was, gs) = self.pump_front(now, r, Tracked(b));
        let ghost v2 = self.view();
        proof {
            reveal(crypto_post);
        }
        let refed = self.pump_refeed(was, now, r, Tracked(b));
        let ghost v3 = self.view();
        proof {
            lemma_settle_mono(qs_events(v3), qs_events(v0) + B_PUMP as nat + 1 + MAX_UDP_PAYLOAD as nat);
        }
        proof {
            reveal(run_to);
        }
        let ev = self.pump_settle(now, r, drained, refed, was, Ghost((v0, gs@.0, gs@.1, v2)), Tracked(b));
        (ev, Ghost(pump_prog(gs@.0, gs@.1, v2, drained)))
    }

    /// One bounded step of backlog (D13, `QuicServerApi::pump_backlog`): h3's drain, the connection's
    /// `backlog_step`, one level's CRYPTO feed, the stash's refeed, then `settle`.
    #[verifier::spinoff_prover]
    pub fn pump_backlog(&mut self, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (res: (
        CapVec<AppEvent>,
        Ghost<(nat, nat, nat)>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_qs_pump(old(self).view(), old(self).mem_len()),
        ensures
            final(self).wf(),
            res.0.wf(),
            res.0.cap() <= qs_ev_cap(),
            pump_step(old(self).view(), now, qs_rand(*r), final(self).view(), res.0@, res.1@),
            old(b).n() - final(b).n() <= x_qs_pump(old(self).view(), old(self).mem_len()),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_pump(),
    {
        // the contract is `pump_run`'s, word for word but for the charge
        proof {
            lemma_pump_within(self.view(), self.mem_len());
        }
        self.pump_run(now, r, Tracked(b))
    }
}

} // verus!
