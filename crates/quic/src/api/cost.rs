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

/// `ConnApi::backlog_step`'s bound (ruling QC6CUT2-R1, coordinator 2026-12-07): one record's acknowledged or lost
/// descriptors are reported in one call (`conn_rec_step` takes one record per call), at most `MAX_REC_FRAMES` of them
/// at `c_ack_part()` each, so the call's constant is above `c_conn_call()`: the pump's `x_rec(2)`, the stream
/// delivery and teardown (`B_PUMP + c_dsome()`), the descriptors' work and their removals (`c_ack()`). A per-call
/// constant, as every bound here (rule 7); `conn::lemma_bstep_fits` proves the work is within it.
pub closed spec fn x_bstep() -> nat {
    0x14_0000
}

/// The memory a connection holds at most: its fixed buffers, created at full size at `accept`, and its trees' nodes
/// under their caps (§6.6, T7). A share of the shell's per-slot reservation (`shell::theorem::mem_conn`), which also
/// holds the slot's TLS and h3 state (`quictls::compose::lemma_qs_mem_parts` proves the sum). Raised by Task 23 under the coordinator's rulings (b)/(c) of 2026-12-03 (RCA C23): the
/// parts `lemma_conn_mem_parts` names (CRYPTO send queues, the send buffers, the receive rings at their windows,
/// recovery) are 16 MiB. Lowered by CONF-WIN (2026-12-07) from 0x123_4000 (18.2 MiB) to 7 MiB: `local_tp_ok`
/// pins `initial_max_data` to at most `LOCAL_MAX_DATA` (1 MiB), which bounds the receive rings' pages.
/// Raised by F-QREC (ruling R5, 2026-12-03) by recovery's growth to its derived `rec_mem_cap`.
pub closed spec fn conn_mem_cap() -> nat {
    0x70_0000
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

/// Per call: the slot search over `MAX_PATHS`, the per-space counters, an RTT update, a NewReno step, a PTO period's
/// `MAX_PTO_SHIFT` doublings (`new` has its own, `x_rec_new`). Tightened from `0x1_0000` (QC-6a2, rulings QC6A-R2 and
/// QC6A2-R6: a strengthening of every RecoveryApi cost), so that `on_timeout`'s recovery calls fit `x_conn(0)`
/// (`spaces::lemma_timeout_room`) and an ACK frame's fit `c_unit()`.
pub closed spec fn c_rec_call() -> nat {
    0x100
}

/// `RecoveryApi::new`'s bound: its FIFO, `2 · FIFO_CAP + 2` units, the one recovery call above `c_rec_call` (QC-6a2,
/// ruling QC6A2-R6: a per-range ACK charge `c_st_range() + x_rec(0)` over the 65 ranges `on_ack` reads then fits one
/// frame's `c_unit()`).
pub closed spec fn x_rec_new() -> nat {
    0x1000
}

/// A recovery call of `k` tree operations on a store of at most `N` records: `k · c · (h + 1)` with `h + 1 <= 22`
/// (wt-6 D14, controller ruling 2026-11-14: the height the 1024 cap allows), plus the call's constant.
pub open spec fn x_rec(k: nat) -> nat {
    c_rec_level() * 22 * k + c_rec_call()
}

/// The recovery state's memory (F-QREC, coordinator ruling R5, 2026-12-03, derived): at most `3 · N` held records
/// (the live ones `records_total` counts, plus the two discarded spaces' stores and stale batches, R3), each a
/// 104-byte node and at most `MAX_REC_FRAMES` 32-byte descriptors, and the FIFO's `N` 24-byte slots:
/// 3 · 1024 · (104 + 16 · 32) + 1024 · 24 = 1,916,928 bytes. Within the connection's `conn_mem_cap`.
pub closed spec fn rec_mem_cap() -> nat {
    0x1D_4000
}

/// `rec_mem_cap`'s value, for `Recovery::lemma_wf_r`.
pub proof fn lemma_rec_mem_value()
    ensures
        rec_mem_cap() == 0x1D_4000,
        0x1D_4000nat == 3nat * 1024 * (104 + 16 * 32) + 1024 * 24,
{
    assert(0x1D_4000nat == 3nat * 1024 * (104 + 16 * 32) + 1024 * 24) by (compute);
}

/// The constants' values, for the layers that compose them (Task 23's cost and memory sums).
pub proof fn lemma_conn_cost_values()
    ensures
        c_conn_byte() == 0x4_0000,
        c_conn_call() == 0x4_0000,
        x_bstep() == 0x14_0000,
        conn_mem_cap() == 0x70_0000,
        c_route_level() == 0x400,
        c_route_call() == 0x1_0000,
        route_mem_cap() == 0x10_0000,
        rec_mem_cap() == 0x1D_4000,
{
}

/// `RecoveryApi`'s cost constants, for its implementation's ticks (fill QREC).
pub proof fn lemma_rec_cost_values()
    ensures
        c_rec_level() == 0x1000,
        c_rec_call() == 0x100,
        x_rec(0) == 0x100,
        x_rec(2) == 0x1000 * 44 + 0x100,
        x_rec_new() == 0x1000,
{
}

/// The bytes one `StreamEvent` takes in the event queue's buffer (rustc checks it at compile time, below).
pub const STREAM_EVENT_BYTES: usize = 40;

/// The bytes one `CidUpdate` takes in the CID update queue's buffer (checked likewise).
pub const CID_UPDATE_BYTES: usize = 32;

/// The connection's fixed buffers and capped stores within its cap (T7, bottom-up; the QC fills prove each part):
/// - the three CRYPTO send queues at `CRYPTO_SEND_CAP`, mirrored (`2 · cap` each);
/// - the stream send buffers, whose reservations `Streams::wf` bounds by `MAX_SEND_BUFFER`;
/// - the receive rings: at most `MAX_LOCAL_STREAMS` peer streams of each type, each ring's slot vector of `NP_MAX`
///   slots, and its pages together with the bytes queued in `Data` events, which hold their credit until polled
///   (ruling H34F-R15): at most the connection window `LOCAL_MAX_DATA` (`local_tp_ok`) plus two pages per stream
///   (`Streams::lemma_wf`: `rx_buffered_phys + rx_unpolled <= limit + 2 * PAGE * live_streams`);
/// - the stream event queue: reserved once at `EV_CAP` events of `STREAM_EVENT_BYTES` (`wf_ev`, `lemma_ev_bound`),
///   and an allocation header for each queued `Data` payload, at most one per entry (`recv_queued`: a stream's
///   queued events are a `Data` and at most its `Reset`);
/// - the CID update queue: reserved once at `CID_UPDATES_CAP` updates of `CID_UPDATE_BYTES`, each with a payload
///   allocation of at most 32 bytes (a CID of at most `MAX_CID_LEN` = 20; `Connection::lemma_cid_upd_len`);
/// - the CRYPTO receive streams (`MAX_CRYPTO_BUFFER` plus a datagram's worth each), recovery's records
///   (`rec_mem_cap`), and 1 MiB for the CID, path, ACK and stream tables.
pub proof fn lemma_conn_mem_parts()
    ensures
        3 * 2 * (crate::send_stream::CRYPTO_SEND_CAP as nat) + (crate::streams::MAX_SEND_BUFFER as nat) + 2 * (
        crate::streams::MAX_LOCAL_STREAMS as nat) * ((crate::ring::NP_MAX as nat) * 8) + ((crate::ring::LOCAL_MAX_DATA
            as nat) + 2 * (crate::ring::PAGE as nat) * 2 * (crate::streams::MAX_LOCAL_STREAMS as nat)) + (
        crate::streams::EV_CAP as nat) * (STREAM_EVENT_BYTES as nat) + crate::streams::max_entries() * 32 + (
        crate::conn::CID_UPDATES_CAP as nat) * ((CID_UPDATE_BYTES as nat) + 32) + 3
            * 0x1_0000 + rec_mem_cap() + 0x10_0000 <= conn_mem_cap(),
{
    assert(crate::send_stream::CRYPTO_SEND_CAP == 0x2_0000);
    assert(crate::streams::MAX_SEND_BUFFER == 0x10_0000) by (compute);
    assert(crate::streams::MAX_LOCAL_STREAMS == 100);
    assert(crate::ring::NP_MAX == 258 && crate::ring::PAGE == 256);
    assert(crate::ring::LOCAL_MAX_DATA == 0x10_0000);
    assert(crate::streams::EV_CAP == 612);
    assert(STREAM_EVENT_BYTES == 40);
    assert(crate::conn::CID_UPDATES_CAP == 34) by (compute);
    assert(CID_UPDATE_BYTES == 32);
    assert(crate::streams::max_entries() == 203) by (compute);
    assert(3 * 2 * 0x2_0000nat + 0x10_0000nat + 2 * 100nat * (258nat * 8) + 0x10_0000nat + 2 * 256nat * 2 * 100
        + 612nat * 40 + 203nat * 32 + 34nat * 64 + 3 * 0x1_0000nat + 0x1D_4000nat + 0x10_0000nat <= 0x70_0000nat) by (compute);
}

/// The shell can rely on the per-connection memory bound covering recovery's (T7's bottom-up sum).
pub proof fn lemma_rec_mem_within_conn()
    ensures
        rec_mem_cap() <= conn_mem_cap(),
{
}

} // verus!

// H34F-R15 (T7): the event queue's element size, as `lemma_conn_mem_parts` counts it (a compile-time check).
const _: () = assert!(core::mem::size_of::<crate::recv_stream::StreamEvent>() <= STREAM_EVENT_BYTES);
const _: () = assert!(core::mem::size_of::<crate::route::CidUpdate>() <= CID_UPDATE_BYTES);

