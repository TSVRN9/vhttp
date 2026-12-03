//! The cost and memory constants of quic's traits (design §7.5, §9.1): closed constants `c_*()`, set with headroom
//! when the trait is written (a fill may lower one, never raise it without a ruling), and the open bounds `x_*` built
//! from them. Every bound is O(d + log n) per call (rule 7): `d` the bytes or items the call is given or produces, `n`
//! the size of the state it touches.
use vstd::prelude::*;

verus! {

/// `floor(log2(n))`, 0 for n <= 1: a tree's height term.
pub open spec fn log2(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + log2(n / 2)
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// ConnApi
// ---------------------------------------------------------------------------------------------------------------------

/// Per unit of a call's input or output (a byte of a datagram's load, a CRYPTO or STREAM byte, an event). Today's
/// receive pipeline is proved at `c_unit() + 4` = 200,004 per unit of load (`conn::c_dgram`); this is above it.
pub closed spec fn c_conn_byte() -> nat {
    0x4_0000
}

/// Per call: the work that does not scale with the call's bytes. Every table a connection holds is capped (records
/// `N` = 1024 with `h <= 21`, CIDs, paths, streams within the flow-control limits), so its trees' height terms are
/// constants folded in here. Today's largest proved per-call constants are an ACK frame's removals (`c_ack()`, about
/// 95,000) and `backlog_step`'s `B_PUMP + c_dsome()` (about 75,000); this is above both.
pub closed spec fn c_conn_call() -> nat {
    0x4_0000
}

/// A `ConnApi` call of `d` units.
pub open spec fn x_conn(d: nat) -> nat {
    c_conn_byte() * d + c_conn_call()
}

/// The memory a connection holds at most: its fixed buffers, created at full size at `accept`, and its trees' nodes
/// under their caps (§6.6, T7). A share of the shell's per-slot reservation (`shell::theorem::mem_conn`, 2 MiB), which
/// also holds the slot's TLS and h3 state (Task 23 proves the sum).
pub closed spec fn conn_mem_cap() -> nat {
    0x18_0000
}

// ---------------------------------------------------------------------------------------------------------------------
// RouteApi
// ---------------------------------------------------------------------------------------------------------------------

/// Per byte-level of the CID trie (design §9.4: `c · 20 · (h + 1)` per CID operation) and of the token index.
pub closed spec fn c_route_level() -> nat {
    0x400
}

/// Per call: the header parse, a Version Negotiation packet's build (its CIDs are at most 255 bytes each), the final
/// 16-byte token compare.
pub closed spec fn c_route_call() -> nat {
    0x1_0000
}

/// One CID or token operation on a table of `n` entries: 20 byte levels of an AVL whose height is at most
/// `2 · log2(n + 1) + 1` (`avl::lemma_height`), so at most `2 · log2(n + 1) + 2` levels plus one.
pub open spec fn x_route_op(n: nat) -> nat {
    c_route_level() * 20 * (2 * log2(n + 1) + 2) + c_route_call()
}

/// The table's memory: its fixed-capacity trees at their caps (`MAX_TABLE` CIDs, `MAX_TOKENS` tokens, `MAX_CONNS`
/// connections).
pub closed spec fn route_mem_cap() -> nat {
    0x10_0000
}

// ---------------------------------------------------------------------------------------------------------------------
// RecoveryApi
// ---------------------------------------------------------------------------------------------------------------------

/// Per tree level of the sent-packet stores and the backlog's trees (wt-6 D10, D14: `h <= 21` at `N` = 1024).
pub closed spec fn c_rec_level() -> nat {
    0x1000
}

/// Per call: the slot search over `MAX_PATHS`, the per-space counters, an RTT update, a NewReno step.
pub closed spec fn c_rec_call() -> nat {
    0x1_0000
}

/// A recovery call of `k` tree operations on a store of at most `N` records: `k · c · (h + 1)` with `h + 1 <= 22`
/// (wt-6 D14, controller ruling 2026-11-14: the height the 1024 cap allows), plus the call's constant.
pub open spec fn x_rec(k: nat) -> nat {
    c_rec_level() * 22 * k + c_rec_call()
}

/// The recovery state's memory: at most `N` records of at most `MAX_REC_FRAMES` descriptors (wt-6 D17: 1024 · (16 · 32
/// + 100) = 626,688 bytes worst case), the FIFO of capacity `N`, the slots; within the connection's `conn_mem_cap`.
pub closed spec fn rec_mem_cap() -> nat {
    0xA_0000
}

/// The shell can rely on the per-connection memory bound covering recovery's (T7's bottom-up sum).
pub proof fn lemma_rec_mem_within_conn()
    ensures
        rec_mem_cap() <= conn_mem_cap(),
{
}

} // verus!
