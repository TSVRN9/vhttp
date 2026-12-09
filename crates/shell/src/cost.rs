//! T7's and T8's sums at the shell (design §5.3; SC-4, Task 23; RCA C23, coordinator's rulings (b) and (c) of
//! 2026-12-03): the server's memory within `MEM_TOTAL` from the derived per-slot cap (`lemma_mem_sum`), and each unit's
//! share of `x_turn` covering the calls a `Units` fill makes, at the callees' stated bounds (`lemma_turn_cost`). Kept
//! apart from `compose` so the run lemmas' context does not carry the callees' cost vocabulary.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::datagram::MAX_DATAGRAM;
#[allow(unused_imports)]
use quic::route::{ConnId, MAX_CONNS};

verus! {

// =====================================================================================================================
// T7: the memory sum (`lemma_mem_sum`)
// =====================================================================================================================

proof fn lemma_slots_mem_bound(m: Map<ConnId, SpecSlot>, k: nat, cap: nat)
    requires
        m.dom().finite(),
        m.dom().len() <= k,
        forall|c: ConnId| #[trigger] m.contains_key(c) ==> m[c].mem <= cap,
    ensures
        slots_mem(m) <= k * cap,
    decreases m.dom().len(),
{
    if m.dom().len() > 0 {
        let c = m.dom().choose();
        assert(m.dom().contains(c));
        assert(m.remove(c).dom() =~= m.dom().remove(c));
        lemma_slots_mem_bound(m.remove(c), (k - 1) as nat, cap);
        assert(slots_mem(m) == m[c].mem + slots_mem(m.remove(c)));
        assert(m[c].mem + (k - 1) * cap <= k * cap) by (nonlinear_arith)
            requires
                m[c].mem <= cap,
                k >= 1,
        ;
    }
}

/// T7 (§5.3): the server's memory, the slots' sum plus the tables', is at most `MEM_TOTAL` (each slot within the
/// derived per-slot cap `mem_conn() == mem_qs()`, at most `MAX_CONNS` of them, by `mem_ok`); and the tables' cap
/// holds the route table's cap, `recv`'s buffer, and the timer index's and backlog ring's nodes (1 MiB).
pub proof fn lemma_mem_sum(s: SpecServer, tables: nat)
    requires
        mem_ok(s),
        s.slots.dom().finite(),
        tables <= mem_tables(),
    ensures
        slots_mem(s.slots) + tables <= MEM_TOTAL(),
        quic::api::cost::route_mem_cap() + MAX_RECV + 0x10_0000 <= mem_tables(),
{
    lemma_slots_mem_bound(s.slots, MAX_CONNS as nat, mem_conn());
    quic::api::cost::lemma_conn_cost_values();
    lemma_mem_values();
}

/// The memory constants' values (closed in `theorem`).
pub proof fn lemma_mem_values()
    ensures
        mem_tables() == 0x100_0000,
        mem_conn() == quictls::api::mem_qs(),
{
    lemma_theorem_mem_values();
}

// =====================================================================================================================
// T8: one turn covers the calls it makes (`lemma_turn_cost`; RCA C23, ruling (b))
// =====================================================================================================================

/// The calls one unit may make (the envelope the `Units` fills SH-* stay within), at the callees' stated bounds:
/// - one `QuicServerApi` call on `d` units at its largest size (`mem_qs`, its `n`);
/// - besides the unit's main call, at most `UNIT_CALLS` further `QuicServerApi` calls on at most a datagram each
///   (`next_timeout`, `poll_cid_updates`, `retire`, `drop_empty`, `on_reset_candidate`) and as many route operations
///   on a table of at most `ROUTE_N` entries;
/// - the events a connection holds for h3 at a call (`qs_events`) at most a datagram (`QuicServerApi`'s `qs_inv`
///   does not bound them yet: fill QT-*, named in the T23 report).
pub const UNIT_CALLS: u64 = 8;

pub const ROUTE_N: u64 = 0xFFFF;

pub open spec fn x_qs_one(d: nat) -> nat {
    quictls::api::x_qs_bytes(d, quictls::api::mem_qs())
}

pub open spec fn x_unit_extras() -> nat {
    UNIT_CALLS as nat * (x_qs_one(MAX_DATAGRAM as nat) + quic::api::cost::x_route_op(ROUTE_N as nat))
}

/// A datagram unit: an accept (its reservation included) or a receive with a datagram of held events, and the extras.
pub open spec fn x_dgram_calls(d: nat) -> nat {
    quictls::api::x_qs_accept(d) + x_qs_one(d + MAX_DATAGRAM as nat) + x_unit_extras()
}

/// A timer unit: `on_timeout`, and the extras.
pub open spec fn x_timer_calls() -> nat {
    x_qs_one(MAX_DATAGRAM as nat) + x_unit_extras()
}

/// `x_qs_pump`'s bytes at a datagram of held events.
pub open spec fn pump_bytes() -> nat {
    3 * (quic::conn::B_PUMP as nat) + (quic::aead::MAX_UDP_PAYLOAD as nat) + (MAX_DATAGRAM as nat)
}

/// A backlog step: `pump_backlog` (`x_qs_pump`'s bytes), and the extras.
pub open spec fn x_pump_calls() -> nat {
    x_qs_one(pump_bytes()) + x_unit_extras()
}

/// One datagram of a transmit: `QuicServerApi::transmit`, and the extras.
pub open spec fn x_poll_calls() -> nat {
    x_qs_one(MAX_DATAGRAM as nat) + x_unit_extras()
}

/// Each unit's share of `x_turn` covers its calls (the catch of RCA C23): a datagram unit's, a timer unit's, a
/// backlog step's, and a transmit's `MAX_POLLS` polls.
pub proof fn lemma_turn_cost(d: nat, d_out: nat, n: nat)
    ensures
        x_dgram_calls(d) <= x_datagram(d, n),
        x_timer_calls() <= x_timer(n),
        x_pump_calls() <= x_pump(n),
        MAX_POLLS as nat * x_poll_calls() <= x_transmit(d_out, n),
{
    quictls::api::lemma_qs_cost_values();
    quic::api::cost::lemma_conn_cost_values();
    lemma_turn_values();
    assert(h3::api::cost_log2(0x124_0000) == 24) by (compute);
    assert(h3::api::cost_log2(0) == 0);
    assert(quic::api::cost::log2(0x1_0000) == 16) by (compute);
    let a = quictls::api::c_qs_byte();
    let t = c_turn_byte();
    let lq = quictls::api::x_qs_call(quictls::api::mem_qs());
    let l0 = quictls::api::x_qs_call(0);
    let r = quic::api::cost::x_route_op(ROUTE_N as nat);
    assert(lq == 0x20_0000_0000 + 0x1_0000 * 25);
    assert(l0 == 0x20_0000_0000 + 0x1_0000);
    assert(r == 0x400 * 20 * 34 + 0x1_0000);
    let one = a * 1201 + lq;
    assert(x_qs_one(MAX_DATAGRAM as nat) == one);
    let ex = 8 * (one + r);
    assert(x_unit_extras() == ex);
    let u = x_unit(n);
    assert(u >= 0x400_0000_0000);
    // the datagram unit: two calls on the datagram's bytes at `a` each fit `t` per byte
    assert(x_qs_one(d + MAX_DATAGRAM as nat) == a * (d + 1201) + lq);
    assert(quictls::api::x_qs_accept(d) == a * (d + 1) + l0 + 0x124_0000);
    assert(a * (d + 1) + a * (d + 1201) <= t * (d + 1) + a * 1200) by (nonlinear_arith)
        requires
            a == 0x200_0000,
            t == 0x800_0000,
    ;
    assert(l0 + 0x124_0000 + a * 1200 + lq + ex <= 0x400_0000_0000) by (nonlinear_arith)
        requires
            a == 0x200_0000,
            lq == 0x20_0000_0000 + 0x1_0000 * 25,
            l0 == 0x20_0000_0000 + 0x1_0000,
            r == 0x400 * 20 * 34 + 0x1_0000,
            one == a * 1201 + lq,
            ex == 8 * (one + r),
    ;
    // a backlog step: `x_qs_pump`'s bytes at `a`
    assert(x_qs_one(pump_bytes()) == a * 79024 + lq);
    assert(a * 79024 + lq + ex <= 0x400_0000_0000) by (nonlinear_arith)
        requires
            a == 0x200_0000,
            lq == 0x20_0000_0000 + 0x1_0000 * 25,
            r == 0x400 * 20 * 34 + 0x1_0000,
            one == a * 1201 + lq,
            ex == 8 * (one + r),
    ;
    // a transmit: each poll within a unit's share
    assert(one + ex <= u);
    assert(MAX_POLLS as nat * (one + ex) <= MAX_POLLS as nat * u) by (nonlinear_arith)
        requires
            one + ex <= u,
    ;
}

} // verus!
