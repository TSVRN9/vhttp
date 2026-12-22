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

/// Per unit a call copies in or out (a CRYPTO or STREAM byte, an event, an update): `crypto_read`'s 18 is the largest
/// proved. A received datagram's load and a datagram made have their own (`x_conn_rx`, `x_conn_tx`; finding MC-7: one
/// constant for all three charged every copied byte what a received one may cost).
pub closed spec fn c_conn_byte() -> nat {
    0x20
}

/// Per call: the work that does not scale with the call's bytes. Every table a connection holds is capped (records
/// `N` = 1024 with `h <= 21`, CIDs, paths, streams within the flow-control limits), so its trees' height terms are
/// constants folded in here. The largest proved is `stream_write`'s: the send queue's allocation and the stream map's
/// updates (`2 * STREAM_SEND_CAP + 1 + c_wmap()` = 46,303).
pub closed spec fn c_conn_call() -> nat {
    0x1_0000
}

/// A `ConnApi` call of `d` units.
pub open spec fn x_conn(d: nat) -> nat {
    c_conn_byte() * d + c_conn_call()
}

/// Per unit of a received datagram's load: the receive pipeline is proved per frame kind (`conn::c_dgram`), at most
/// `c_unit() + 4` = 18,004.
pub closed spec fn c_rx_byte() -> nat {
    0x4700
}

/// The largest fixed parts: the streams a datagram may open, twice (`2 * c_open()` = 193,800), and a CRYPTO send queue's
/// allocation (`2 * CRYPTO_SEND_CAP`).
pub closed spec fn c_rx_call() -> nat {
    0x4_0000
}

/// `ConnApi::on_datagram` on packets of load `d`.
pub open spec fn x_conn_rx(d: nat) -> nat {
    c_rx_byte() * d + c_rx_call()
}

/// Per event polled: its stream found, its entry taken and put back, and the stream collected when that was the last
/// thing it waited for (`streams::c_polled` = 8,326), and the event's moves.
pub closed spec fn c_ev_polled() -> nat {
    0x2100
}

/// `ConnApi::poll_stream_events` of `n` events.
pub open spec fn x_conn_poll(n: nat) -> nat {
    c_ev_polled() * n + c_conn_call()
}

/// `ConnApi::crypto_write` of `d` bytes.
pub open spec fn x_conn_crypto(d: nat) -> nat {
    c_conn_byte() * d + c_rx_call()
}

/// `ConnApi::poll_transmit`: one datagram of at most `MAX_DATAGRAM` bytes (`conn::lemma_tx_fits`). A STREAM poll round is
/// paid per record slot (`streams::c_poll`), not per byte of room, so the send trees' walks do not multiply by the room.
pub closed spec fn x_conn_tx() -> nat {
    0x48_0000
}

/// An `AdmissionApi` call on `d` bytes of token and address: a MAC over them, and a Retry's integrity tag (fixed work:
/// `retry` ticks 0x8_0000).
pub open spec fn x_admit(d: nat) -> nat {
    0x10 * d + 0x9_0000
}

/// `ConnApi::backlog_step`'s bound (ruling QC6CUT2-R1, coordinator 2026-12-07): one record's acknowledged or lost
/// descriptors are reported in one call (`conn_rec_step` takes one record per call), at most `MAX_REC_FRAMES` of them
/// at `c_ack_part()` each, so the call's constant is above `c_conn_call()`: the pump's `x_rec(2)`, the stream
/// delivery and teardown (`B_PUMP + c_dsome()`), the descriptors' work and their removals (`c_pump_rec`). A per-call
/// constant, as every bound here (rule 7); `conn::lemma_bstep_fits` proves the work is within it. ruling POLLC-R1:
/// each descriptor's swaps keep the three pending-stream sets exact; a sending part's trees are at most 41 high
/// (`send_stream::part_ht1`), which is what lets it be 0xC_4000 (was 0x15_0000).
pub closed spec fn x_bstep() -> nat {
    0xC_4000
}

/// The memory a connection holds at most: its fixed buffers, created at full size at `accept`, and its trees' nodes
/// under their caps (§6.6, T7). A share of the shell's per-slot reservation (`shell::theorem::mem_conn`), which also
/// holds the slot's TLS and h3 state (`quictls::compose::lemma_qs_mem_parts` proves the sum). Raised by Task 23 under the coordinator's rulings (b)/(c) of 2026-12-03 (RCA C23): the
/// parts `lemma_conn_mem_parts` names (CRYPTO send queues, the send buffers, the receive rings at their windows,
/// recovery) are 16 MiB. Lowered by CONF-WIN (2026-12-07) from 0x123_4000 (18.2 MiB) to 7 MiB: `local_tp_ok`
/// pins `initial_max_data` to at most `LOCAL_MAX_DATA` (1 MiB), which bounds the receive rings' pages.
/// Raised by F-QREC (ruling R5, 2026-12-03) by recovery's growth to its derived `rec_mem_cap`. CONN-MEM (2026-12-09,
/// CMEM-R1): `Connection::lemma_mem` proves `mem_len() <= conn_mem_cap()` from `wf`, every field's bytes summed
/// (`conn::mem::conn_mem_sum`, 5,973,477 bytes since FLOOR-R2 raised `CRX_STORE_BYTES`), in place of the hand-typed sum of `lemma_conn_mem_parts`.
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
/// (`c_rs_timeout`, conn/timers.rs; the bound is conn/api_lemmas.rs's) and an ACK frame's fit `c_unit()`.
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
        c_conn_byte() == 0x20,
        c_conn_call() == 0x1_0000,
        c_ev_polled() == 0x2100,
        c_rx_byte() == 0x4700,
        c_rx_call() == 0x4_0000,
        x_conn_tx() == 0x48_0000,
        x_bstep() == 0xC_4000,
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

/// The shell can rely on the per-connection memory bound covering recovery's (T7's bottom-up sum).
pub proof fn lemma_rec_mem_within_conn()
    ensures
        rec_mem_cap() <= conn_mem_cap(),
{
}

} // verus!

// H34F-R15 (T7): the event queue's element size, as `Connection::mem_len` counts it (a compile-time check).
const _: () = assert!(core::mem::size_of::<crate::recv_stream::StreamEvent>() <= STREAM_EVENT_BYTES);
const _: () = assert!(core::mem::size_of::<crate::route::CidUpdate>() <= CID_UPDATE_BYTES);

