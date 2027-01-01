//! The consumer's cost envelope (rule 7): every provider call a unit makes, at the callee's stated bound and at its
//! largest state (`mem_qs` for a connection, `ROUTE_N` entries for the route table, `MAX_CONNS` timers), fits the
//! unit's share of `x_turn` (`x_datagram`, `x_timer`, `x_pump`, `x_transmit`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::needs::{POLL_OUT_CAP, QS_EVENTS_CAP, UPDATES_CAP};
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
use quic::conn::B_PUMP;
#[cfg(verus_keep_ghost)]
use quic::datagram::MAX_DATAGRAM;
use quic::path::MAX_PATHS;
#[cfg(verus_keep_ghost)]
use quic::route::MAX_CONNS;

verus! {

/// Responses one unit sends; the rest stay held by the glue (C34, `QuicServerApi::next_request`) and keep the slot on
/// the backlog ring (`has_backlog`). One: a backlog unit's `pump_backlog` (its refeed charged at `MAX_UDP_PAYLOAD`) and
/// `finish` leave room for one within `x_pump`.
pub const RESP_PER_UNIT: u64 = 1;

/// What the shell's own table work in one unit ticks at most: the slot taken out and put back, a ring pop and two pushes
/// (one unit each, exact in their ensures) and the path scan (`PATH_SCAN`). It fits the slack between a connection
/// call's stated cost and its share `x_q` (`lemma_q_le`), so no share grew for it.
pub const SHELL_OPS: u64 = 0x300 + 2 * X_OWN;

/// What putting one slot's keys into the owners' set, or taking them out, ticks at most (`units_g::owners`): the marks
/// asked, and for each of its 8 entries on each of 16 paths the key built and one tree operation.
pub const X_OWN: u64 = 0x20_0000;

/// What one scan of a slot's path addresses ticks at most (`impl_units::path_for`): `ADDR_CMP` per path, and one more for the
/// server's own address.
pub const PATH_SCAN: u64 = (MAX_PATHS as u64 + 1) * ADDR_CMP;

/// One address comparison: 19 bytes and the step.
pub const ADDR_CMP: u64 = 40;

/// What asking one slot whether it takes a token ticks at most (`UnitsG::taking_path`): for each path, the address compared and,
/// where it is the datagram's, the connection asked.
pub const TAKE_SCAN: u64 = MAX_PATHS as u64 * (ADDR_CMP + quic::api::conn::X_TAKES);

/// What finding the first slot that takes a token ticks at most (`UnitsG::token_owner`): the key built, one lookup in the
/// owners' set, and that slot's path.
pub const OWNER_LOOKUP: u64 = 39 + 9 * 1300 + TAKE_SCAN;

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

/// The tail's calls (`tail::tail`): the CID poll and its route operations, the request getter (C34) and
/// `RESP_PER_UNIT` responses, and the two retires.
pub open spec fn x_tail() -> nat {
    RESP_PER_UNIT as nat * (c_authority() + c_resp() + x_q(RESP_MAX as nat + B_PUMP as nat)) + x_q(poll_bytes()) + POLL_OUT_CAP as nat
        * x_rt() + 3 * x_q(0)
}

/// `finish`'s calls: the tail, the established, timeout, backlog and droppable getters, the drop with its route and
/// timer removal, a timer set, and the slot back in the table with its keys (`set_slot`).
pub open spec fn x_back() -> nat {
    x_tail() + 5 * x_q(0) + quic::api::route::x_route_remove(ROUTE_N as nat) + 2 * x_tm() + (X_OWN + 1) as nat
}

/// ... and, before it, the slot taken out with its keys (`take_slot`).
pub open spec fn x_finish() -> nat {
    x_back() + (X_OWN + 1) as nat
}

/// What `set_slot` ticks at most: an empty slot has no keys.
pub open spec fn set_cost<S>(x: Option<S>) -> nat {
    if x is Some {
        (X_OWN + 1) as nat
    } else {
        1
    }
}

/// The transmit of a connection that sends nothing: one call that says so, the slot's moves, and the poll of its CID updates.
pub open spec fn x_silent() -> nat {
    x_q(MAX_DATAGRAM as nat) + 8 * x_q(0) + 4 * x_tm() + super::slot_poll::x_slot_poll() + 0x50_0000
}

/// The connection told of a datagram (`Unit::Told`): its slot taken out, its quiet step (no event waits, so HTTP/3 is not pumped) and the
/// slot's return.
pub open spec fn x_told() -> nat {
    x_q(B_PUMP as nat) + 4 * x_q(0) + x_tm() + 2 + 2 * (X_OWN as nat)
}

/// ... its drain, and its silent transmit.
pub open spec fn x_told_all() -> nat {
    x_told() + x_drain() + x_silent()
}

/// A silent transmit's share holds its calls.
pub proof fn lemma_silent_room()
    ensures
        x_q(MAX_DATAGRAM as nat) + 6 * x_q(0) + x_tm() + 2 + super::slot_poll::x_slot_poll() + SHELL_OPS <= x_silent(),
        x_q(MAX_DATAGRAM as nat) <= x_silent(),
{
    lemma_envelope_values();
}

/// `drain`'s calls: the slot's look and count of each of at most `2 * MAX_RECORDS` records, one look more, the timer's
/// re-arm (`settle`) and the slot's moves.
pub open spec fn x_drain_loop() -> nat {
    2 * quic::api::recovery::MAX_RECORDS as nat * (quic::api::cost::x_conn(0) + quictls::api::x_qs_count())
        + 2 * quic::api::cost::x_conn(0) + quictls::api::x_qs_count() + 4 * x_q(0) + x_tm() + 4
}

/// ... with the slot taken out of the table and put back (`take_slot`, `set_slot`).
pub open spec fn x_drain() -> nat {
    x_drain_loop() + 2 * (X_OWN + 1) as nat
}

/// Two drains fit a unit share's slack (`x_two`): the queue's records are few beside a unit's own constants.
pub proof fn lemma_x_drain_bound()
    ensures
        2 * x_drain() + x_clash() <= 0x800_0000_0000,
{
    lemma_envelope_values();
    quic::api::cost::lemma_conn_cost_values();
    quictls::api::lemma_qs_cost_values();
    assert(quic::api::recovery::MAX_RECORDS == 1024);
    assert(quic::api::cost::x_conn(0) == 0x4_0000);
    assert(quictls::api::x_qs_count() == 0x21B_4000);
    assert(x_q(0) == 0x200_0000 + 0x20_0000_0000 + 0x1_0000 * 24);
    assert(2 * quic::api::recovery::MAX_RECORDS as nat * (quic::api::cost::x_conn(0) + quictls::api::x_qs_count()) == 2048 * 0x21F_4000) by (nonlinear_arith)
        requires
            quic::api::recovery::MAX_RECORDS == 1024,
            quic::api::cost::x_conn(0) == 0x4_0000,
            quictls::api::x_qs_count() == 0x21B_4000,
    ;
}

/// A datagram unit's fixed calls besides the connection's main call: the lookup, the room check, whether the path is the
/// connection's (`has_path`), its first connection ID (`first_cid`), `finish`.
pub open spec fn x_dgram_fixed() -> nat {
    // with the reset token's owner looked up, its path, and the two readings of the datagram's connection (`Unit::Told`)
    3 * x_rt() + super::draw::x_draw() + 28 * x_q(0) + x_finish() + (TAKE_SCAN + OWNER_LOOKUP) as nat
}

/// A client Initial's admission, for `d` datagram bytes and the 19 of its address: its token checked, at `now` and, when
/// invalid, without its expiry; then a Retry packet, its buffer's slot writes (at most 125) and its CID's copy.
pub open spec fn x_adm(d: nat) -> nat {
    quic::api::cost::x_conn(d + 19) + quic::api::cost::x_conn(256) + 0x100
}

/// The values the envelope is built from.
pub proof fn lemma_envelope_values()
    ensures
        x_q(0) == 0x200_0000 + 0x20_0000_0000 + 0x1_0000 * 24,
        x_rt() == 0x400 * 20 * 34 + 0x1_0000,
        super::draw::x_draw() == 24 * x_rt(),
        2 <= x_tm() <= 9,
        c_resp() == 0x1_0000,
        x_tail() <= 1_050_000_000_000,
        x_finish() <= 1_750_000_000_000,
        quic::api::route::x_route_remove(ROUTE_N as nat) == 26 * x_rt(),
{
    quictls::api::lemma_qs_cost_values();
    quic::api::cost::lemma_conn_cost_values();
    crate::handler::lemma_c_resp_value();
    assert(h3::api::cost_log2(0xd2_3000) == 23) by (compute);
    assert(quic::api::cost::log2(0x1_0000) == 16) by (compute);
    assert(lg(MAX_CONNS as nat + 1) == 6) by (compute);
    let a = quictls::api::c_qs_byte();
    let u = quictls::api::c_qs_unit() + 0x1_0000 * 24;
    assert(quictls::api::x_qs_call(quictls::api::mem_qs()) == u);
    assert(x_q(0) == a + u);
    assert(x_q(RESP_MAX as nat + B_PUMP as nat) == a * 9217 + u);
    assert(UPDATES_CAP == 18 && POLL_OUT_CAP == 34 && MAX_CID_LEN == 20 && B_PUMP == 8192);
    assert(poll_bytes() == 648) by (compute);
    assert(x_q(poll_bytes()) == a * 649 + u);
    assert(x_rt() == 0x400 * 20 * 34 + 0x1_0000);
    assert(quic::api::route::x_route_remove(ROUTE_N as nat) == 26 * x_rt());
}

/// `x_q` and the route and timer costs at a smaller state are at most at the largest.
pub proof fn lemma_q_mono(d: nat, m: nat)
    requires
        m <= quictls::api::mem_qs(),
    ensures
        quictls::api::x_qs_bytes(d, m) <= x_q(d),
        quictls::api::x_qs_call(m) + SHELL_OPS <= x_q(0),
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
    assert(26 * x <= 26 * x_rt()) by (nonlinear_arith)
        requires
            x <= x_rt(),
    ;
}

/// Each unit's share covers its calls: a datagram unit (the main call on the datagram and the held events, the
/// fixed calls), a timer or backlog unit, and one poll of a transmit.
pub proof fn lemma_unit_covers(d: nat, n: nat)
    ensures
        x_q(d + QS_EVENTS_CAP as nat + B_PUMP as nat) + quictls::api::mem_qs() + x_dgram_fixed() + x_adm(d) + x_told_all() <= x_datagram(
            d,
            n,
        ),
        x_q(3 * B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat) + 2 * x_tm() + super::draw::x_draw()
            + x_finish() <= x_pump(n),
        x_q(QS_EVENTS_CAP as nat) + 2 * x_tm() + super::draw::x_draw() + 4 * x_rt() + x_finish() <= x_timer(n),
        x_q(MAX_DATAGRAM as nat) <= x_unit(n),
        5 * x_q(0) + 2 * x_tm() <= x_unit(n),
{
    lemma_envelope_values();
    lemma_turn_values();
    quictls::api::lemma_qs_cost_values();
    let a = quictls::api::c_qs_byte();
    let u = quictls::api::c_qs_unit() + 0x1_0000 * 24;
    assert(x_unit(n) >= 0x4000_0000_0000);
    assert(TAKE_SCAN + OWNER_LOOKUP <= 0x20_0000) by (compute);
    assert(B_PUMP == 8192 && quic::aead::MAX_UDP_PAYLOAD == 65535 && QS_EVENTS_CAP == 0x10_0150 && MAX_DATAGRAM == 1200);
    assert(x_q(d + QS_EVENTS_CAP as nat + B_PUMP as nat) == a * (d + 1057105) + u);
    quic::api::cost::lemma_conn_cost_values();
    assert(x_adm(d) == 0x4_0000 * d + 0x4_0000 * 19 + 0x4_0000 * 258 + 0x100);
    assert(a * (d + 1057105) + 0x8_0000 * d <= c_turn_byte() * (d + 1) + a * 1057104) by (nonlinear_arith)
        requires
            a == 0x200_0000,
            c_turn_byte() == 0x800_0000,
    ;
    lemma_x_drain_bound();
    assert(x_q(3 * B_PUMP as nat + quic::aead::MAX_UDP_PAYLOAD as nat + QS_EVENTS_CAP as nat) == a * 1139024 + u);
    assert(x_q(QS_EVENTS_CAP as nat) == a * 1048913 + u);
    assert(x_q(MAX_DATAGRAM as nat) == a * 1201 + u);
}

/// A connection call on `d1 <= d2` bytes, at a connection within its reservation, costs at most `x_q(d2)`.
pub proof fn lemma_q_le(d1: nat, d2: nat, m: nat)
    requires
        d1 <= d2,
        m <= quictls::api::mem_qs(),
    ensures
        quictls::api::x_qs_bytes(d1, m) <= x_q(d2),
        d1 < d2 ==> quictls::api::x_qs_bytes(d1, m) + SHELL_OPS <= x_q(d2),
        quictls::api::x_qs_call(m) + SHELL_OPS <= x_q(0),
{
    lemma_q_mono(d1, m);
    quictls::api::lemma_qs_cost_values();
    let a = quictls::api::c_qs_byte();
    if d1 < d2 {
        assert(a * (d1 + 1) + a <= a * (d2 + 1)) by (nonlinear_arith)
            requires
                d1 < d2,
        ;
    }
    assert(a * (d1 + 1) <= a * (d2 + 1)) by (nonlinear_arith)
        requires
            d1 <= d2,
    ;
}

/// A stopping server's three calls on a connection cost less than a timer's one.
pub proof fn lemma_part_cost(m: nat)
    requires
        m <= quictls::api::mem_qs(),
    ensures
        quictls::api::x_qs_call(m) <= x_q(0),
        quictls::api::x_qs_body(0, m) + 2 * x_q(0) <= x_q(QS_EVENTS_CAP as nat),
{
    lemma_q_le(B_PUMP as nat, B_PUMP as nat, m);
    lemma_envelope_values();
    quictls::api::lemma_qs_cost_values();
    let a = quictls::api::c_qs_byte();
    let u = quictls::api::c_qs_unit() + 0x1_0000 * 24;
    assert(B_PUMP == 8192 && QS_EVENTS_CAP == 0x10_0150);
    assert(x_q(B_PUMP as nat) == a * 8193 + u);
    assert(x_q(QS_EVENTS_CAP as nat) == a * 1048913 + u);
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
