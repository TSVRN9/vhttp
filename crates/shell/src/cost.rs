//! T7's sum at the shell (design §5.3; SC-4, Task 23; RCA C23, coordinator's ruling (c) of 2026-12-03): the server's
//! memory within `MEM_TOTAL` from the derived per-slot cap (`lemma_mem_sum`), and `ROUTE_N`, the route table's size in
//! T8's envelope (`units_g::costs`). Kept apart from `compose` so the run lemmas' context does not carry the callees'
//! cost vocabulary.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::theorem::*;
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
/// holds the route table's cap, `recv`'s buffer, the timer index's and backlog ring's nodes (1 MiB), and the certificate's
/// names (`NAMES_MEM`).
pub proof fn lemma_mem_sum(s: SpecServer, tables: nat)
    requires
        mem_ok(s),
        s.slots.dom().finite(),
        tables <= mem_tables(),
    ensures
        slots_mem(s.slots) + tables <= MEM_TOTAL(),
        quic::api::cost::route_mem_cap() + MAX_RECV + 0x10_0000 + loader::load::names::NAMES_MEM <= mem_tables(),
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
// T8: each unit's share of `x_turn` covers the calls it makes (RCA C23, ruling (b)): `units_g::costs::lemma_unit_covers`
// =====================================================================================================================

/// The route table's entries are at most this many (`units_g::costs::lemma_route_size`), so its operations' cost is
/// bounded in that envelope.
pub const ROUTE_N: u64 = 0xFFFF;

} // verus!
