# Shell statement and provider gaps found by the Units consumer proof (2026-12-11, UNITS-2)

- **Defect**: writing `impl Units for UnitsG` against the frozen statement found clauses no correct server could meet,
  or that left a unit's cost or path unbounded:
  - `sends_chain` (T2, `sent_ok`) had one chain state per send and none for the `transmit` call that finds nothing to
    send. That call may still move the connection (`qs_ensures_transmit`: its ACK timers, `v_acks_later`), so a
    transmit unit that polls until the connection is idle could not meet `sent_ok`. Fixed as SE-5: the chain ends
    with that call's `transmit_step(.., None, ..)` (or nothing, after `MAX_POLLS` sends); `compose`'s split gives it
    its own run step, where `conn_moved` holds by `transmit_step`.
  - `conn_step_poll_cid_updates` bounds the updates a poll returns only from below (`new_out.len() >= ...`), so the
    route operations a poll causes had no bound (rule 7). Wanted of the provider: N5b, `lemma_poll_cap`.
  - N7 covered `transmit_step` with a path only; a transmit that sends nothing could add a path. Wanted: N7b.
  - `accepted_ok(.., None, ..)` is unconstrained (`accept_datagram_step`'s `None` case says nothing, and
    `accept_mid`'s key slot 0 is not pinned to `rfc_initial_keys(dcid)`), so the connection may refuse any Initial
    (rule 5). Wanted: N10, `accept` returns `None` only under an acceptance clause (lift `conn_step_accept`'s `None`
    condition, plus "no packet opens under the Initial keys").
  - The CIDs a connection issues were random draws the table could refuse (row sc-cf-rng-prob: a fresh CID equal to
    another connection's makes `apply(Add)` return false, silently). No interface said which bytes become CIDs or
    which CIDs the table holds for a connection, so the consumer could neither check a draw nor prove an `Add`
    succeeds. Fixed as SCT-R10 (quinn's `new_cid` loop): the shell redraws colliding ranges from spares (`draw`),
    defers the unit (`Unit::Deferred`, `Unit::Dropped`) only when more than `DRAW_K` candidates are bad, and proves
    every CID update succeeds (`route_chain`). Wanted: N9 `lemma_issues` (a call's `Add`s come from its random
    input's CID ranges, `accept`'s also from the client's DCID) and N11 `cid_routed`/`lemma_routed` (a poll returns
    its log and leaves no `Add`, removes only routed CIDs once, before any add).
- **Escape**: UNITS-C proved the backlog unit at the view level only; the transmit unit, the datagram unit's
  branches and the tail's route operations had no consumer until their exec bodies were written.
- **Class**: C32 INTERFACE NOT COMPOSED AT FREEZE (docs/rca/2026-12-09-interface-gaps-at-fill.md).
- **Fix**: SE-5 in `theorem::sends_chain` and `compose`'s transmit split; N5b, N7b, N9, N10, N11 batched for task NEEDS; SCT-R10 in
  `theorem::route_chain` (every CID update succeeds), `units_g::draw` and `units_g::routes` (`routes_ok` in `inv`).
- **Catch**: C32's: the consumer proof (`units_g`, every unit's exec body verified against the providers' traits
  only) runs before the interface is frozen; a missing clause fails that proof.
