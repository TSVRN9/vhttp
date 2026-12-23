//! The consumer's cost envelope (rule 7): every provider call a unit makes, at the callee's stated bound and at its
//! largest state (`mem_qs` for a connection, `ROUTE_N` entries for the route table, `MAX_CONNS` timers), fits the
//! unit's share of `x_turn` (`x_datagram`, `x_timer`, `x_pump`, `x_transmit`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::needs::{POLL_OUT_CAP, UPDATES_CAP};
#[cfg(verus_keep_ghost)]
use crate::cost::ROUTE_N;
#[cfg(verus_keep_ghost)]
use crate::handler::{c_authority, c_resp, RESP_MAX};
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::timers::{lg, tcost};
#[cfg(verus_keep_ghost)]
use quic::codes::MAX_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::route::MAX_CONNS;

verus! {

/// Responses one unit sends; the rest stay held by the glue (C34, `QuicServerApi::next_request`) and keep the slot on
/// the backlog ring (`has_backlog`). One: a backlog unit's `pump_backlog` and `finish` leave room for one within `x_pump`.
pub const RESP_PER_UNIT: u64 = 1;

/// What the shell's own table work in one unit ticks at most: the slot taken out and put back, a ring pop and two pushes
/// (one unit each, exact in their ensures), the paths held (`HELD_OPS`) and the path scan (`PATH_SCAN`). Each connection call's share (`x_q` and its
/// siblings) holds it, the call's random bytes (`pool_rand`: copied, and wiped when they go) among it, beside the call's stated cost (`lemma_q_le`).
pub const SHELL_OPS: u64 = 0x600;

/// What `pool_rand` ticks: its bytes, copied, and wiped when the `Rand` goes (`quictls::glue::Rand`'s `Drop`).
pub const RAND_COPY: u64 = 2 * 483;

/// The shell's steps around one route operation: the largest are a drawn range's (its header, the comparisons with the
/// client's DCID and the earlier ranges, a spare's copy).
pub const ROUTE_STEPS: u64 = 0x100;

/// What one scan of a slot's path addresses ticks at most (`impl_units::path_for`): `ADDR_CMP` per path.
pub const PATH_SCAN: u64 = 160;

/// One address comparison: 19 bytes and the step.
pub const ADDR_CMP: u64 = 40;

/// The bytes one `poll_cid_updates` is charged for at `UPDATES_CAP` updates.
pub open spec fn poll_bytes() -> nat {
    UPDATES_CAP as nat * (MAX_CID_LEN as nat + 16)
}

/// One connection call that copies `d` bytes in or out (0: a getter, a timeout, a teardown step), at the largest
/// connection, and the shell's own work around it.
pub open spec fn x_q(d: nat) -> nat {
    quictls::api::x_qs_copy(d, quictls::api::mem_qs()) + SHELL_OPS as nat
}

/// A datagram of `d` bytes given to a connection: the pipeline and TLS's fixed work (`c_qs_tls`).
pub open spec fn x_rx(d: nat) -> nat {
    quictls::api::x_qs_rx(d, quictls::api::mem_qs()) + SHELL_OPS as nat
}

/// One `transmit`: a datagram made and protected.
pub open spec fn x_tx() -> nat {
    quictls::api::x_qs_tx(quictls::api::mem_qs()) + SHELL_OPS as nat
}

/// One `pump_backlog`.
pub open spec fn x_bk() -> nat {
    quictls::api::x_qs_pump(quictls::api::mem_qs()) + SHELL_OPS as nat
}

/// One route operation at the largest table, and the shell's own bytes and steps around it (`ROUTE_STEPS`).
pub open spec fn x_rt() -> nat {
    quic::api::cost::x_route_op(ROUTE_N as nat) + ROUTE_STEPS as nat
}

/// One timer operation at the full index.
pub open spec fn x_tm() -> nat {
    tcost(MAX_CONNS as nat)
}

/// The tail's calls (`tail::tail`): the CID poll and its route operations, the request getter (C34) and
/// `RESP_PER_UNIT` responses, the Closed check and the retire.
pub open spec fn x_tail() -> nat {
    RESP_PER_UNIT as nat * (c_authority() + c_resp() + x_q(RESP_MAX as nat)) + x_q(poll_bytes()) + POLL_OUT_CAP as nat
        * x_rt() + 3 * x_q(0)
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

/// A client Initial's admission, for `d` datagram bytes and the 19 of its address: its token checked, at `now` and, when
/// invalid, without its expiry; then a Retry packet, its buffer's slot writes (at most 125) and its CID's copy. And the header's parse.
pub open spec fn x_adm(d: nat) -> nat {
    quic::api::cost::x_admit(d + 19) + quic::api::cost::x_admit(256) + 0x100 + quic::header::c_header(d)
}

/// The values the envelope is built from.
pub proof fn lemma_envelope_values()
    ensures
        x_q(0) == 0x80_0000 + 0x1_0000 * 24 + 0x600,
        x_tx() == 0x50_0000 + x_q(0),
        x_bk() == 0x6E00_0000 + x_q(0),
        x_rt() == 0x400 * 20 * 34 + 0x1_0000 + 0x100,
        super::draw::x_draw() == 24 * x_rt(),
        2 <= x_tm() <= 9,
        c_resp() == 0x1_0000,
        x_tail() <= 90_000_000,
        x_finish() <= 151_000_000,
        quic::api::route::x_route_remove(ROUTE_N as nat) == 14 * (x_rt() - ROUTE_STEPS),
{
    quictls::api::lemma_qs_cost_values();
    quic::api::cost::lemma_conn_cost_values();
    crate::handler::lemma_c_resp_value();
    assert(h3::api::cost_log2(0xd2_3000) == 23) by (compute);
    assert(quic::api::cost::log2(0x1_0000) == 16) by (compute);
    assert(lg(MAX_CONNS as nat + 1) == 6) by (compute);
    let a = quictls::api::c_qs_copy();
    assert(a * 0 == 0) by (nonlinear_arith);
    assert(x_q(RESP_MAX as nat) == a * 1024 + x_q(0));
    assert(UPDATES_CAP == 34 && POLL_OUT_CAP == 50 && MAX_CID_LEN == 20);
    assert(poll_bytes() == 1224) by (compute);
    assert(x_q(poll_bytes()) == a * 1224 + x_q(0));
    assert(x_rt() == 0x400 * 20 * 34 + 0x1_0000 + 0x100);
    assert(quic::api::route::x_route_remove(ROUTE_N as nat) == 14 * (x_rt() - ROUTE_STEPS));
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
        quic::api::cost::x_route_op(n) + ROUTE_STEPS <= x_rt(),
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
    let m = quic::api::cost::x_route_op(ROUTE_N as nat);
    assert(14 * x <= 14 * m) by (nonlinear_arith)
        requires
            x <= m,
    ;
}

/// Each unit's share covers its calls: a datagram unit (the main call on the datagram, the fixed calls),
/// a timer or backlog unit, one datagram sent, and a transmit unit's last call and bookkeeping.
pub proof fn lemma_unit_covers(d: nat, n: nat)
    ensures
        x_rx(d) + quictls::api::mem_qs() + x_dgram_fixed() + x_adm(d) <= x_datagram(d, n),
        x_bk() + 2 * x_tm() + super::draw::x_draw() + x_finish() <= x_pump(n),
        x_q(0) + 2 * x_tm() + super::draw::x_draw() + x_finish() <= x_timer(n),
        2 * x_q(0) + 2 * x_tm() + x_finish() <= x_timer(n),
        x_tx() <= c_turn_dgram(),
        x_tx() + 5 * x_q(0) + 2 * x_tm() <= x_unit(n),
{
    lemma_envelope_values();
    lemma_turn_values();
    quictls::api::lemma_qs_cost_values();
    let a = quictls::api::c_qs_byte();
    assert(a * (d + 1) <= c_turn_byte() * (d + 1)) by (nonlinear_arith)
        requires
            a <= c_turn_byte(),
    ;
}

/// A connection call on `d1 <= d2` bytes, at a connection within its reservation, and the shell's own work around it fit
/// the call's share.
pub proof fn lemma_q_le(d1: nat, d2: nat, m: nat)
    requires
        d1 <= d2,
        m <= quictls::api::mem_qs(),
    ensures
        quictls::api::x_qs_copy(d1, m) + SHELL_OPS <= x_q(d2),
        quictls::api::x_qs_call(m) + SHELL_OPS <= x_q(0),
        quictls::api::x_qs_rx(d1, m) + SHELL_OPS <= x_rx(d2),
        quictls::api::x_qs_call(m) + SHELL_OPS <= x_rx(d2),
        quictls::api::x_qs_tx(m) + SHELL_OPS <= x_tx(),
        quictls::api::x_qs_pump(m) + SHELL_OPS <= x_bk(),
{
    h3::api_spec::h3_height::lemma_cost_log2_mono(m, quictls::api::mem_qs());
    quictls::api::lemma_qs_cost_values();
    let l = quictls::api::c_qs_level();
    assert(l * (h3::api::cost_log2(m) + 1) <= l * (h3::api::cost_log2(quictls::api::mem_qs()) + 1)) by (nonlinear_arith)
        requires
            h3::api::cost_log2(m) <= h3::api::cost_log2(quictls::api::mem_qs()),
    ;
    let a = quictls::api::c_qs_copy();
    let c = quictls::api::c_qs_byte();
    assert(a * 0 == 0 && a * d1 <= a * d2 && c * (d1 + 1) <= c * (d2 + 1)) by (nonlinear_arith)
        requires
            d1 <= d2,
    ;
}

/// A stopping server's two calls on a connection cost less than a timer's one.
pub proof fn lemma_part_cost(m: nat)
    requires
        m <= quictls::api::mem_qs(),
    ensures
        quictls::api::x_qs_call(m) <= x_q(0),
        quictls::api::x_qs_body(0, m) + x_q(0) <= 2 * x_q(0),
{
    lemma_q_le(0, 0, m);
}

/// The route table at its caps (`table_wf`) is within `ROUTE_N` entries.
pub proof fn lemma_route_size(t: quic::route::SpecTable)
    requires
        quic::api::route::route_inv(t),
    ensures
        quic::api::route::route_size(t) <= ROUTE_N,
        quic::api::cost::x_route_op(quic::api::route::route_size(t)) + ROUTE_STEPS <= x_rt(),
        quic::api::route::x_route_remove(quic::api::route::route_size(t)) <= quic::api::route::x_route_remove(
            ROUTE_N as nat,
        ),
{
    assert(quic::route::MAX_TOKENS == 816);
    lemma_rt_mono(quic::api::route::route_size(t));
}

/// `j + 1` applies of at most `x_rt()` each fit `POLL_OUT_CAP` of them.
pub proof fn lemma_rt_steps(j: nat)
    requires
        j < POLL_OUT_CAP,
    ensures
        j * x_rt() + x_rt() == (j + 1) * x_rt(),
        (j + 1) * x_rt() <= POLL_OUT_CAP as nat * x_rt(),
{
    let x = x_rt();
    assert(j * x + x == (j + 1) * x) by (nonlinear_arith);
    assert((j + 1) * x <= POLL_OUT_CAP as nat * x) by (nonlinear_arith)
        requires
            j + 1 <= POLL_OUT_CAP,
    ;
}

} // verus!
