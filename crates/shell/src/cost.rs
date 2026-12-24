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

/// At most `k` slots, each at most `cap`.
pub proof fn lemma_slots_mem_bound(m: Map<ConnId, SpecSlot>, k: nat, cap: nat)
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
/// holds the route table's cap, `recv`'s buffer, the slot table, the certificate's names (`NAMES_MEM`), the configuration (`CFG_MEM`), and 1 MiB more, for
/// the timer index and the two rings.
pub proof fn lemma_mem_sum(s: SpecServer, tables: nat)
    requires
        mem_ok(s),
        s.slots.dom().finite(),
        tables <= mem_tables(),
    ensures
        slots_mem(s.slots) + tables <= MEM_TOTAL(),
        quic::api::cost::route_mem_cap() + MAX_RECV + 0x10_0000 + loader::load::names::NAMES_MEM + tls::config::CFG_MEM + (MAX_CONNS as nat) * (
            crate::units_g::state::SLOT_BYTES as nat) <= mem_tables(),
{
    lemma_slots_mem_bound(s.slots, MAX_CONNS as nat, mem_conn());
    quic::api::cost::lemma_conn_cost_values();
    lemma_mem_values();
}

/// The memory constants' values (closed in `theorem`).
pub proof fn lemma_mem_values()
    ensures
        mem_tables() == 0xab_0000,
        mem_conn() == quictls::api::mem_qs(),
{
    lemma_theorem_mem_values();
}

/// The memory clause of the server's top API (`Server::boot`, `Server::turn`), in bytes and with no hidden constant: at
/// most 102 connections, each at most 13,774,848, and `mem`, the server's whole, at most 1,416,241,152. The area
/// document on memory (docs/areas) lists the parts of each number. The loaded configuration (chains, keys and names)
/// is in it. Not in it: what one turn allocates and frees. A buffer counts what it is asked for, by its
/// length or its reserved capacity, not what the allocator rounds that up to. The names' share still rests on a ghost flag
/// and on the factor 2 for a `Vec` that grew, neither tied to the capacity by a proof (carryover mem-exact-flag, open).
pub open spec fn mem_shipped(s: SpecServer, mem: nat) -> bool {
    &&& s.slots.dom().finite()
    &&& s.slots.dom().len() <= 102
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> s.slots[c].mem <= 13_774_848
    &&& slots_mem(s.slots) <= mem <= 1_416_241_152
}

/// T7 at the shipped limits (audit F15), in bytes: a connection holds at most 13,774,848 (13.14 MiB), and the server,
/// with every one of its `MAX_CONNS` (102) slots so filled, at most 1,416,241,152 (1.32 GiB; carryover mem-exact-flag is open on it). `mem_conn` is a cap summed
/// from the parts' own (`quictls::compose::lemma_qs_mem_parts`); the parts that grow with what a peer sends are
/// - the connection's receive rings (`Connection::lemma_mem`): reading a stream re-issues MAX_STREAM_DATA and MAX_DATA
///   past the bytes read (RFC 9000 §4.2), so a peer may send any number of bytes over a connection's life, but the bytes
///   received and not yet read never pass the windows `initial_max_data` and `initial_max_stream_data_*`;
/// - what h3 keeps of the bytes it has read, which no window bounds since their credit is given back: at most one
///   unfinished message per tracked stream (`H3Conn::lemma_mem`: `req_bytes_max` per request stream, `uni_bytes_max_e`
///   per uni stream), at most `H3_MAX_PEER_STREAMS` and `H3_MAX_PEER_UNI`, since a tracked stream counts against MAX_STREAMS;
/// - the request heads the application has not answered, one per request stream (`h3s_held::held_max`).
/// So the credit re-issued after a read costs h3's caps, not the windows again.
pub proof fn theorem_mem_shipped(s: SpecServer, tables: nat)
    requires
        mem_ok(s),
        s.slots.dom().finite(),
        tables <= mem_tables(),
    ensures
        forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> s.slots[c].mem <= 13_774_848,
        s.slots.dom().len() <= 102,
        slots_mem(s.slots) + tables <= MEM_TOTAL(),
        MEM_TOTAL() == 1_416_241_152,
{
    lemma_mem_sum(s, tables);
    lemma_mem_values();
    quictls::api::lemma_qs_cost_values();
}

// =====================================================================================================================
// T8: each unit's share of `x_turn` covers the calls it makes (RCA C23, ruling (b)): `units_g::costs::lemma_unit_covers`
// =====================================================================================================================

/// The route table's entries are at most this many (`units_g::costs::lemma_route_size`), so its operations' cost is
/// bounded in that envelope.
pub const ROUTE_N: u64 = 0xFFFF;

} // verus!
