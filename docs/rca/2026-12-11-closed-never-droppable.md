# A Closed connection with 1-RTT traffic never became droppable (found 2026-12-11 by NEEDS, UNITS-C N8)

- **Defect**: `conn_droppable` (quic `api/conn.rs`, `drop_empty`'s requires) asks for a Closed, retired connection
  with no teardown left and its other collections empty: the unpolled stream events, the CID updates, the registered
  reset tokens, the 1-RTT sent records and the 1-RTT receive ranges. Nothing emptied three of them once the connection
  closed. `retire` (`Connection::discard_closed`) discarded the Initial and Handshake spaces only, and the backlog step
  freed only the teardown slots. A connection that had received 1-RTT packets kept its 1-RTT receive ranges forever,
  any events h3 never took stayed queued, and `poll_cid_updates` kept the peer's reset tokens registered with the
  shell after Closed. So `is_droppable` never turned true: the shell could not drop the connection, and its slot, its
  memory and its routing entries were held for good. RFC 9000 §10.2 says an endpoint SHOULD discard all connection
  state once the closing or draining period ends; quinn and quiche drop the whole connection at that point.
- **Escape**: `conn_droppable` was written as `drop_empty`'s precondition (T24C-R3) without a proof that the shell
  can ever meet it. `is_droppable` (N3) decides the precondition exactly, so every proof stayed green. The interface
  stated safety (a drop frees little) but not liveness (a retired, drained connection drops). The consumer's teardown
  proof (UNITS-C) needed that liveness as N8, and found it unprovable.
- **Class**: new, C33: a teardown precondition with no proof that it is reached. A bounded-free precondition
  (`conn_droppable`, `h3_droppable`, `slot_droppable`) is only half of rule 7's teardown. The other half is that the
  retire and drain steps the shell runs reach it.
- **Fix** (NEEDS-2, rulings N8-R1..R4):
  - `retire` on a Closed connection also runs `Connection::retire_one_rtt`. It resets the 1-RTT receive ranges
    (`RecvPns::restart`, one buffer of at most `MAX_ACK_RANGES` pairs, the received history kept) and clears the
    undelivered events (a free per `Data` payload, at most `EV_CAP`, the reservation kept). It is charged
    `c_one_rtt_retire() = EV_CAP + 1` in `retire`'s budget. `closed_retired` now includes both.
  - `poll_cid_updates` syncs the registered tokens to none once Closed (`sync_tokens`), so the first poll after the
    close sends a `RemoveToken` for each, and `tokens_in_sync` says so.
  - The 1-RTT sent list on the budgeted chain is the recovery's mirror and keeps no record (`wf_pn`, QC6-CUT5).
    `conn_inv` now states it, and `QuicServerApi::lemma_wf` exposes `conn_inv`.
  - h3's glue keeps its invariants across the cleared events (`h3s_pend::lemma_g_clear`): with the streams gone
    nothing is owed, and with no event held every stream is drained.
- **Catch** (a proof obligation, rule 9's first choice): `quictls::api::lemma_drained_droppable` proves the liveness
  half for the shell. If the connection is Closed, retired, has no backlog and its CID updates have been polled since
  the close, then it is `conn_droppable`. A collection added to `conn_droppable` that retire and the backlog step do
  not empty fails this lemma, and so does a retire that stops emptying one. The consumer's teardown proof
  (`shell::units_g::pump_view::lemma_pump_unit`) calls the lemma, so its premises are the ones the shell really
  establishes.
- **Open, same class** (reported to the coordinator): the recovery's 1-RTT store (`rs`, `RecSpaces::st_1`) still
  holds its in-flight records at Closed. `conn_droppable` does not name it, so `drop_empty` frees at most `N` = 1024
  records whose cost no budget charges. The fix is a 1-RTT discard in `RecSpaces` (today `discard_b` requires
  `!(k is OneRtt)`), moving the store to the recovery's teardown, plus a `conn_droppable` conjunct.
- **Closed (NEEDS-3)**: the rs gap is closed. `Recovery` has a third teardown slot (`td2`), so `on_discard` and
  `RecSpaces::discard_b` take the 1-RTT space too (their `!(k is OneRtt)` premise existed only for want of the slot).
  At Closed, 1-RTT records left in `rs` count as recovery backlog (`rec_one_rtt_left`, part of `v_rec_backlog`), and
  `backlog_step` discards the store in O(1) (`Connection::retire_rs_one_rtt_b`, charged `x_rec(0)` there), whose
  nodes the following steps free one at a time. `conn_droppable` gains `!v_rec_backlog`. A discarded space records
  nothing more: `rec_inv` states that it counts no record and owes no probe, `on_sent` requires a live space, and the
  PTO relation owes no probe in a discarded space.
- **Evidence**: before the fix, `lemma_drained_droppable`'s proof fails at `conn_droppable`'s
  `v_recv(OneRtt).range_count() == 0`, its `v_events_spec().len() == 0` and its `v_registered().len() == 0`
  conjuncts. The earlier pass (NEEDS) recorded this as unprovable.
