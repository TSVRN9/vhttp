# cl-closedwake: a Closed connection is droppable within the pumps `moves` allows

Branch `phase-cl-closedwake`, on `phase-cl-credit`. Row `closed-wake`.

## What a Closed connection can hold, worst case (from the proved caps)

`conn_droppable` and `h3_droppable` want all of these gone. "A pump" is the Pump unit of the slot.

| held | cap | where proved | freed today | pumps today |
|---|---|---|---|---|
| h3 tracked streams | `H3_MAX_PEER_STREAMS` 100 + `H3_MAX_PEER_UNI` 8 = 108 | `h3::conn::drain::lemma_load_ok` | `drain_h3`, one a pump | 108 |
| CRYPTO receive teardown, 3 levels | `crx_td_max()` 12032 nodes a level (each chunk node takes 64 of `CRX_STORE_BYTES`' share), so 36096 | `quic::crypto_stream` (`retire`: `td_nodes <= old td_nodes + held`) | `free_some_b`, proved at least one node a call | 36096 |
| CRYPTO send teardown, 2 contexts | `ranges_held + td_nodes <= 536` each | `conn::mem::lemma_ctx_mem` | one step a call | 1072 |
| closed streams (`DeadStreams`) | 111 entries (`max_entries`), `2*ranges_held + td_nodes <= 2058` each, so at most 111 * 2059 = 228549 steps | `streams::dead` (`dead_ok`) | `reap_b`, one entry's root a call | 228549 |
| recovery records | `MAX_RECORDS` 1024, weight at most 2048 | `api::recovery` | counted by the turn's drain unit (up to `2*MAX_RECORDS`), 1-RTT moved by `backlog_step` | at most 2 |
| events, CID updates, reset tokens, 1-RTT ranges | fixed | `retire`, the tail's polls | the tail of the same pump | 1 |

`backlog_step` did one teardown step a call and a pump did one `backlog_step`, so the proved bound was hundreds of
thousands of pumps (measured: 64 streams took 66, docs/areas/cl-credit.md). `moves` allows `Wake` `stall_turns()` = 1024
turns and a queued slot is pumped within 204: about four pumps.

## What was done

1. h3: `H3Api::drain_all` drops every tracked stream (at most 108, a constant cost `x_h3_drain`) in place of the one-stream step.
2. quic: `ConnApi::free_closed` on a Closed connection runs the teardown until nothing is pending. `conn::mem::lemma_td_units`
   bounds its steps (`td_units_max()`), so it costs `x_free_closed()`, a constant; `QuicServerG::retire` calls it, so it runs in
   the tail of the same pump. `x_turn` and `x_qs_call` are unchanged.
3. quic/quictls/shell: a pump keeps the slot only if it retired the connection and moved its 1-RTT records
   (`dropped::pump_quick`), and the pump after the records are drained drops it (`quictls::ended::lemma_pumped_out`).
4. shell `moves`: `keeps` takes `Wake` of a Closed queued slot; `lemma_shut`: from the first clock read at which the slot is
   Closed, two waits of the ring at most, so `MAX_CONNS + 1 + 2 * round()` = 511 turns with a good draw in all (1024 allowed).

Cost: at most `td_units_max()` steps of `B_PUMP` each, within `c_qs_unit`. No bound of the shell's changes.

Row `closed-wake`: the `Wake` half is closed. What is left of `lives_asleep_rest` is in its other rows.

## Checks at the handover

- `scripts/quick.sh` on the changed modules and their users in h3, quic, quictls and shell: all pass. `quic::api_spec::conn_step` and
  `conn_record` have nothing to verify. Seeds 0-4 (`scripts/dev.sh`, same modules): no failure.
- Margin: `shell::server::first_sent` reaches 98.4% of the rlimit on seed 1 and `shell::server::work_rest` 98.1% on seed 2 (82-90% on
  the base); 86.8% and 68.7% on seed 0.
- `cargo test`, `sc_conn_view.py --check` and the cheap gates pass, except `rfc-quantity`: the digest of
  `quic::recv_stream::recv_allowed_err`, red on the base `phase-cl-credit` too.
- No crate was run whole, and `verify.sh` was not run.

## New `requires`

`ConnApi::free_closed` and `H3ServerApi::free_closed` (Closed and retired; `ConnApi` also not Open), `H3Api::drain_all` (budget),
`rx_gone::end_gated_b` and `shut_gated_b` (the state they start from is Open), `quictls::api::sat_qs_retire` (a Closed connection
has no teardown pending). `Connection::lemma_rec_step_w` (no 1-RTT record left outside the teardown). The rest are on new fns.
