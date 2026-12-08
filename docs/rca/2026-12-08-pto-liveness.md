# The budgeted chain could leave the PTO timer disarmed with records in flight (found 2026-12-07, QC6-CUT2/QC6-CUT4)

- **Defect**:
  - On the budgeted chain (`accept_b` connections, the one the quictls e2e and the future shell run), the records in
    flight are moving into the new recovery `rs` (QC-6 cutover). The timer terms `next_timeout` and `on_timeout_b` act
    on (`Connection::pto_term`, `timers_cover`, `timers_later`) read only the legacy `sent_*` records and the legacy
    placeholder `Recovery`.
  - A cutover that moved the records (L3, L4) but left the terms on `sent_*` verified: every term would read an empty
    `sent_*` and return None, so `next_timeout` returns no PTO deadline while `rs` holds ack-eliciting records. Loss
    recovery then never runs. RFC 9002 §6.2.1: "When an ack-eliciting packet is transmitted, the sender schedules a
    timer for the PTO period"; A.8 `SetLossDetectionTimer` arms it while ack-eliciting packets are in flight.
  - Found by the coordinator's review of QC6-CUT2 (progress.md, 2026-12-07) before any such cutover landed; no release
    carried it.
- **Escape**:
  - `next_timeout`'s contract (`timers_cover`, `next_timeout_ok`) is a soundness clause only: the result is no later than
    every term the connection itself names. Nothing related the terms to the records in flight, so dropping a term (or
    reading the wrong store) weakened the contract silently.
  - The relation is generated from `Connection`'s own spec fns (tools/sc_conn_view.py), so the ConnApi relation moved
    with the implementation: a term the implementation forgot was absent from the interface too.
  - Class C7: the completeness direction (records in flight ⇒ timer armed) of a MUST was never stated.
- **Class**: C7 (required action missing, completeness direction absent).
- **Catch** (a proof obligation, preference 1):
  - `Connection::rec_armed(r)` (conn/timers.rs) states the premise directly over `rs`'s view, independent of the terms:
    Open, the space live (§6.4, §6.2.1 1-RTT only once confirmed), a record of the space in its store
    (`space_count > bl_count`), not blocked by §8.1 (§6.2.2.1), and no probe already owed. Its conclusion is
    `r is Some && r->0 <= rec_deadline(k)` (the loss time, else the PTO period after `last_sent`, A.8).
  - `Connection::next_timeout` ensures it, and ConnApi's `next_timeout_ok` carries it as `v_rec_armed` (transcribed by
    the generator from the same text, so interface and implementation cannot drift apart).
  - `timers_later` names the same `rs` terms, so `on_timeout_b` must leave each of them later than `now` (it runs the
    loss pass and fires the PTO on `rs`, `rs_timeout_b`): a timer left expired fails `on_timeout_ensures`.
  - The non-vacuity witness `lemma_rec_armed_nonvacuous` (api_spec/conn_vocab/sat.rs) builds a view with a 1-RTT record
    in flight and no owed probe, on which `rec_armed(None)` is false.
- **Evidence**: with `rec_armed` added to `next_timeout`'s ensures and the terms still reading `sent_*` only
  (QC6-CUT4's first step, before `rs_term` joined `timers_cover`), Verus fails:

  ```
  error: postcondition not satisfied
     --> crates/quic/src/conn/timers.rs:793:13
      |
  793 |             self.rec_armed(r),
      |             ^^^^^^^^^^^^^^^^^ failed this postcondition
  ...
  850 |         m7
      |         -- at the end of the function body
  ```

  (`quick.sh quic/conn::timers`, `Connection::open_timeout`.)
- **Open part**: the `probes_owed > 0` exception rests on the next `poll_transmit` sending the owed probe; that progress
  obligation (probe owed ∧ `probe_ok` ⇒ `poll_transmit` returns Some with a probe of that space) is carryover
  `sc-qc6-probe-progress`.
- **Open part closed** (QC6-CUT6, ruling QC6CUT5-R1): `poll_transmit`'s ensures and ConnApi's `conn_step_poll_transmit`
  now carry `r is None ==> new.probes_out()`: Open, every space whose owed probe fits the next datagram (`probe_fits`:
  live, a packet number left, MTU not failed, a byte of frames within the active path's §8.1 budget, an Initial
  paddable to 1200) owes none. `free_room_b` keeps a record slot for it (QC6CUT5-R4), and `frames_b` places a PING
  for it ahead of the other frames. `lemma_probes_out_nonvacuous` (api_spec/conn_vocab/sat.rs) shows an Open view
  owing a 1-RTT probe that fits, from which `None` fails the relation.
