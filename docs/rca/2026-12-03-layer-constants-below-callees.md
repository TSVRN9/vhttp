# Every layer's cost and memory constants sat below what they call or contain (phase sc, Tasks 20-21; found by Task 23)

Status: fixed on phase-sc-t23. Class C23, second batch (the first is
`docs/rca/2026-12-03-turn-cost-below-callee-costs.md`, the turn's constants). The class is now caught by proof
obligations at every layer.

- **Defect.** The same shape as the turn's, one and two layers down. Each trait's constants (Tasks 20 and 21, §7.5
  "set with headroom") were checked against nothing below:
  - Cost, per unit of input: `QuicServerApi`'s `c_qs_byte` was 0x400 and `H3ServerApi`'s `c_h3s_byte` 0x200, both
    under `ConnApi`'s `c_conn_byte` (0x4_0000), which every glue call that reaches the connection pays.
  - Cost, per call: `c_qs_unit` (0x8_0000) covered two `ConnApi` calls at `c_conn_call` (0x4_0000), and `H3ServerApi::pump`
    charges a glue call per held event (`x_h3s_pump`), which `x_qs_bytes` did not count.
  - Memory: `mem_tls` (256 KiB) under TLS's two `HsReader`s on mirrored queues (2 · 2 · `HS_READER_CAP`, 512 KiB,
    BQF); `mem_h3` (1 MiB) under h3's request-stream buffers made at creation (100 streams · 2 · `REQ_BUF_CAP`,
    12.5 MiB); `conn_mem_cap` (1.5 MiB) under the connection's CRYPTO send queues, send buffers, receive rings at their
    windows and recovery records (16.6 MiB); `mem_h3s` (1.75 MiB) under `conn_mem_cap + mem_h3`; `mem_qs` equal to
    `mem_h3s + mem_tls` with no room for the glue.
  - The turn's ruling-(b) values (2^20 per byte, 2^24 per unit) were themselves below the nested costs: a transmit
    poll charges `x_qs_bytes(MAX_DATAGRAM)`, a backlog step `x_qs_pump` (its `MAX_UDP_PAYLOAD` refeed), an accept its
    reservation `mem_qs`.
  - Fix (phase-sc-t23): each outer constant raised to cover its inner ones at a stated call envelope; the per-slot cap
    derived (`shell::theorem::mem_conn() == quictls::api::mem_qs()`). Values in the T23 report.
- **Escape.** RCA C23's catch was scheduled for Task 23's `lemma_turn_cost` and `lemma_mem_sum` at the top only. The
  inner layers had no summing lemma, and `x_*` bounds over closed constants hide their values from every other module,
  so no proof outside the owning module could compare them by accident.
- **Class.** C23 CONTRACT CONSTANT DOES NOT COMPOSE.
- **Catch (proof obligations, README order 1).**
  - Cost, one lemma per layer: `quic::h3_server_compose::lemma_h3s_cost_covers` (glue ≥ connection + h3 at
    `H3S_CALLS`/`H3S_BYTES`), `quictls::compose::lemma_qs_cost_covers` (`QuicServerApi` ≥ glue + TLS at
    `QS_CALLS`/`QS_BYTES`, the per-event pump charge included), `shell::units_g::costs::lemma_unit_covers` (each unit's share ≥ the
    `QuicServerApi` and route calls of its envelope).
  - Memory: `quic::api::cost::lemma_conn_mem_parts`, `tls::api::lemma_mem_tls_readers`,
    `quic::h3_server_compose::lemma_h3s_mem_parts`, `quictls::compose::lemma_qs_mem_parts`, `shell::cost::lemma_mem_sum`.
  - Each owner crate exports its closed constants' values (`lemma_*_cost_values`), so the summing layer reads the
    numbers its lemma compares; a constant lowered or raised without the sums fails Verus at the summing lemma.
- **Evidence.** With `c_h3s_byte` restored to 0x200 (its pre-T23 value, value lemma adjusted to match),
  `scripts/quick.sh quic/h3_server_compose` fails: `postcondition not satisfied` at `lemma_h3s_cost_covers`'s first
  ensures (`2 · (0x4_0000 + 0x100) <= 0x200`). The memory lemmas compare constants the same way
  (`lemma_qs_mem_parts` would read `0x1C_0000 + 0x4_0000 + 0x10_0000 <= 0x20_0000`, false; `lemma_mem_tls_readers`
  `4 · 0x2_0004 + 0x7_0000 <= 0x4_0000`, false).
- **What the lemmas do not carry.** Each envelope (calls per call, bytes per call) is the bound the fills
  (`H3ServerG`, `QuicServerG`, the `Units` implementation) must stay within; their bodies' proofs establish it. The
  events a connection holds for h3 (`qs_events`) are charged per call and are not bounded by `qs_inv` yet: the turn's
  envelope assumes at most a datagram's worth (named in the T23 report as a QT fill).
