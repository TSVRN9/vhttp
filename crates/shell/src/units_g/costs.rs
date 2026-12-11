//! The consumer's cost envelope (rule 7): every provider call a unit makes, at the callee's stated bound and at its
//! largest state (`mem_qs` for a connection, `ROUTE_N` entries for the route table, `MAX_CONNS` timers), fits the
//! unit's share of `x_turn` (`x_datagram`, `x_timer`, `x_pump`, `x_transmit`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::needs::{EV_CALL_CAP, QS_EVENTS_CAP, UPDATES_CAP};
#[cfg(verus_keep_ghost)]
use crate::cost::ROUTE_N;
#[cfg(verus_keep_ghost)]
use crate::handler::{c_resp, RESP_MAX};
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::timers::{lg, tcost};
#[cfg(verus_keep_ghost)]
use quic::codes::MAX_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::conn::B_PUMP;
#[cfg(verus_keep_ghost)]
use quic::datagram::MAX_DATAGRAM;
#[cfg(verus_keep_ghost)]
use quic::route::MAX_CONNS;

verus! {

/// Responses one unit sends; the rest are owed (carryover mem-busy). One: a backlog unit's
/// `pump_backlog` (its refeed charged at `MAX_UDP_PAYLOAD`) and `finish` leave room for one within `x_pump`.
pub const RESP_PER_UNIT: u64 = 1;

/// The bytes one `poll_cid_updates` is charged for at `UPDATES_CAP` updates.
pub open spec fn poll_bytes() -> nat {
    UPDATES_CAP as nat * (MAX_CID_LEN as nat + 16)
}

/// One connection call on `d` bytes, at the largest connection.
pub open spec fn x_q(d: nat) -> nat {
    quictls::api::x_qs_bytes(d, quictls::api::mem_qs())
}

/// One route operation at the largest table.
pub open spec fn x_rt() -> nat {
    quic::api::cost::x_route_op(ROUTE_N as nat)
}

/// One timer operation at the full index.
pub open spec fn x_tm() -> nat {
    tcost(MAX_CONNS as nat)
}

/// The tail's calls (`tail::tail_calls`): `RESP_PER_UNIT` responses, the CID poll and its route operations, the
/// Closed check and the retire.
pub open spec fn x_tail() -> nat {
    RESP_PER_UNIT as nat * (c_resp() + x_q(RESP_MAX as nat + B_PUMP as nat)) + x_q(poll_bytes()) + UPDATES_CAP as nat
        * x_rt() + 2 * x_q(0)
}

/// `finish`'s calls: the tail, the established, timeout, backlog and droppable getters, the drop with its route and
/// timer removal, and a timer set.
pub open spec fn x_finish() -> nat {
    x_tail() + 5 * x_q(0) + quic::api::route::x_route_remove(ROUTE_N as nat) + 2 * x_tm()
}

/// A datagram unit's fixed calls besides the connection's main call: the lookup, the room check, `finish`.
pub open spec fn x_dgram_fixed() -> nat {
    2 * x_rt() + super::draw::x_draw() + x_finish()
}

/// The values the envelope is built from.
pub proof fn lemma_envelope_values()
    ensures
        x_q(0) == 0x200_0000 + 0x20_0000_0000 + 0x1_0000 * 25,
        x_rt() == 0x400 * 20 * 34 + 0x1_0000,
        super::draw::x_draw() == 24 * x_rt(),
        x_tm() <= 9,
        c_resp() == 0x1_0000,
        x_tail() <= 770_000_000_000,
        x_finish() <= 1_460_000_000_000,
{
    quictls::api::lemma_qs_cost_values();
    quic::api::cost::lemma_conn_cost_values();
    crate::handler::lemma_c_resp_value();
    assert(h3::api::cost_log2(0x124_0000) == 24) by (compute);
    assert(quic::api::cost::log2(0x1_0000) == 16) by (compute);
    assert(lg(MAX_CONNS as nat + 1) == 6) by (compute);
    let a = quictls::api::c_qs_byte();
    let u = quictls::api::c_qs_unit() + 0x1_0000 * 25;
    assert(quictls::api::x_qs_call(quictls::api::mem_qs()) == u);
    assert(x_q(0) == a + u);
    assert(x_q(RESP_MAX as nat + B_PUMP as nat) == a * 5121 + u);
    assert(UPDATES_CAP == 34 && MAX_CID_LEN == 20 && B_PUMP == 4096);
    assert(poll_bytes() == 1224) by (compute);
    assert(x_q(poll_bytes()) == a * 1225 + u);
    assert(x_rt() == 0x400 * 20 * 34 + 0x1_0000);
    assert(quic::api::route::x_route_remove(ROUTE_N as nat) == 14 * x_rt());
}

/// `x_q` and the route and timer costs at a smaller state are at most at the largest.
pub proof fn lemma_q_mono(d: nat, m: nat)
    requires
        m <= quictls::api::mem_qs(),
    ensures
        quictls::api::x_qs_bytes(d, m) <= x_q(d),
        quictls::api::x_qs_call(m) <= x_q(0),
{
    h3::api_spec::h3_height::lemma_cost_log2_mono(m, quictls::api::mem_qs());
    quictls::api::lemma_qs_cost_values();
    let l = quictls::api::c_qs_level();
    assert(l * (h3::api::cost_log2(m) + 1) <= l * (h3::api::cost_log2(quictls::api::mem_qs()) + 1)) by (nonlinear_arith)
        requires
            h3::api::cost_log2(m) <= h3::api::cost_log2(quictls::api::mem_qs()),
    ;
}

proof fn lemma_log2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        quic::api::cost::log2(a) <= quic::api::cost::log2(b),
    decreases b,
{
    if a > 1 {
        lemma_log2_mono(a / 2, b / 2);
    }
}

pub proof fn lemma_rt_mono(n: nat)
    requires
        n <= ROUTE_N,
    ensures
        quic::api::cost::x_route_op(n) <= x_rt(),
        quic::api::route::x_route_remove(n) <= quic::api::route::x_route_remove(ROUTE_N as nat),
{
    lemma_log2_mono(n + 1, ROUTE_N as nat + 1);
    quic::api::cost::lemma_conn_cost_values();
    let k = quic::api::cost::c_route_level() * 20;
    assert(k * (2 * quic::api::cost::log2(n + 1) + 2) <= k * (2 * quic::api::cost::log2(ROUTE_N as nat + 1) + 2))
        by (nonlinear_arith)
        requires
            quic::api::cost::log2(n + 1) <= quic::api::cost::log2(ROUTE_N as nat + 1),
    ;
    let x = quic::api::cost::x_route_op(n);
    assert(14 * x <= 14 * x_rt()) by (nonlinear_arith)
        requires
            x <= x_rt(),
    ;
}

pub proof fn lemma_tm_mono(n: nat)
    requires
        n <= MAX_CONNS,
    ensures
        tcost(n) <= x_tm(),
{
    crate::timers::lemma_lg_mono(n + 1, MAX_CONNS as nat + 1);
}

/// Each unit's share covers its calls: a datagram unit (the main call on the datagram and the held events, the
/// fixed calls), a timer or backlog unit, and one poll of a transmit.
pub proof fn lemma_unit_covers(d: nat, n: nat)
    ensures
        x_q(d + QS_EVENTS_CAP as nat + B_PUMP as nat) + quictls::api::mem_qs() + x_dgram_fixed() <= x_datagram(d, n),
        x_q(3 * B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat) + 2 * x_tm() + super::draw::x_draw()
            + x_finish() <= x_pump(n),
        x_q(QS_EVENTS_CAP as nat) + 2 * x_tm() + super::draw::x_draw() + x_finish() <= x_timer(n),
        x_q(MAX_DATAGRAM as nat) <= x_unit(n),
        5 * x_q(0) + 2 * x_tm() <= x_unit(n),
{
    lemma_envelope_values();
    lemma_turn_values();
    quictls::api::lemma_qs_cost_values();
    let a = quictls::api::c_qs_byte();
    let u = quictls::api::c_qs_unit() + 0x1_0000 * 25;
    assert(x_unit(n) >= 0x4000_0000_0000);
    assert(B_PUMP == 4096 && quic::aead::MAX_UDP_PAYLOAD == 65535 && QS_EVENTS_CAP == 0x10_0264 && MAX_DATAGRAM == 1200);
    assert(x_q(d + QS_EVENTS_CAP as nat + B_PUMP as nat) == a * (d + 1053285) + u);
    assert(a * (d + 1053285) <= c_turn_byte() * (d + 1) + a * 1053284) by (nonlinear_arith)
        requires
            a == 0x200_0000,
            c_turn_byte() == 0x800_0000,
    ;
    assert(x_q(3 * B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat) == a * 1127012 + u);
    assert(x_q(QS_EVENTS_CAP as nat) == a * 1049189 + u);
    assert(x_q(MAX_DATAGRAM as nat) == a * 1201 + u);
}

/// The backlog unit's calls at the state it runs on (a connection of `m` bytes, a route table of `rn` entries, `tn`
/// timers): `pump_backlog`, two timer operations, a route operation and `finish`, within `x_pump`.
pub proof fn lemma_pump_cost(n: nat, m: nat, rn: nat, tn: nat)
    requires
        m <= quictls::api::mem_qs(),
        rn <= ROUTE_N,
        tn <= MAX_CONNS,
    ensures
        quictls::api::x_qs_bytes(3 * B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat, m) + 2
            * tcost(tn) + super::draw::x_draw() + x_finish() <= x_pump(n),
        quic::api::cost::x_route_op(rn) <= x_rt(),
{
    lemma_unit_covers(0, n);
    lemma_q_mono(3 * B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat, m);
    lemma_rt_mono(rn);
    lemma_tm_mono(tn);
}

/// A connection call on `d1 <= d2` bytes, at a connection within its reservation, costs at most `x_q(d2)`.
pub proof fn lemma_q_le(d1: nat, d2: nat, m: nat)
    requires
        d1 <= d2,
        m <= quictls::api::mem_qs(),
    ensures
        quictls::api::x_qs_bytes(d1, m) <= x_q(d2),
        quictls::api::x_qs_call(m) <= x_q(0),
{
    lemma_q_mono(d1, m);
    let a = quictls::api::c_qs_byte();
    assert(a * (d1 + 1) <= a * (d2 + 1)) by (nonlinear_arith)
        requires
            d1 <= d2,
    ;
}

/// The route table at its caps (`table_wf`) is within `ROUTE_N` entries.
pub proof fn lemma_route_size(t: quic::route::SpecTable)
    requires
        quic::api::route::route_inv(t),
    ensures
        quic::api::route::route_size(t) <= ROUTE_N,
        quic::api::cost::x_route_op(quic::api::route::route_size(t)) <= x_rt(),
        quic::api::route::x_route_remove(quic::api::route::route_size(t)) <= quic::api::route::x_route_remove(
            ROUTE_N as nat,
        ),
{
    assert(quic::route::MAX_TOKENS == 816);
    lemma_rt_mono(quic::api::route::route_size(t));
}

/// `j + 1` applies of at most `x_rt()` each fit `UPDATES_CAP` of them.
pub proof fn lemma_rt_steps(j: nat)
    requires
        j < UPDATES_CAP,
    ensures
        j * x_rt() + x_rt() == (j + 1) * x_rt(),
        (j + 1) * x_rt() <= UPDATES_CAP as nat * x_rt(),
{
    let x = x_rt();
    assert(j * x + x == (j + 1) * x) by (nonlinear_arith);
    assert((j + 1) * x <= UPDATES_CAP as nat * x) by (nonlinear_arith)
        requires
            j + 1 <= UPDATES_CAP,
    ;
}

} // verus!
