# `server_ok` admitted no `Io` observation, so `turn`'s statement could not be met (phase sc, Task 19)

Status: fixed on phase-sc-t22 (the commit that adds this file). The fix adds `Unit::Observe` and `observe_ok` in
`crates/shell/src/theorem.rs`. The class instance is caught by a proof obligation, `lemma_turn_satisfiable`. C9.

- **Defect**:
  - The theorem's statement (design §5.3) defines `server_ok(h, cfg)` in SC-3 (dd3d9fb) as follows: some run of
    `SpecServer` views explains `h`, and each step of the run is one unit (`unit_ok`).
  - SC-3 had four units: datagram, timer, pump and transmit. Each one fixes the history it leaves:
    - `dispatch_ok` appends a `Recv`, and at most one `Sent`.
    - The timer and pump units leave the history unchanged.
    - `sent_ok` appends only `Sent` events.
  - So no history that satisfies `server_ok` contains a `Clock`, `Rand` or `DfRequested` event.
  - §5.3 requires every `Io` call to append what it saw. `turn_events_ok(h0, h1, _)` requires `h1`'s first new event to
    be a `Clock`. `turn`'s ensures conjoins `server_ok(self.hist(), ..)` with `turn_events_ok(old.hist(), self.hist(),
    ..)`.
  - No turn could therefore meet its statement, and `boot` could not record the DF request's result (§5.5 item 4) and
    still meet `server_ok`.
  - Task 23 would have found this only when its proof of `turn` failed. A weaker repair there, such as dropping
    `turn_events_ok` or the event recording, would have lost the clauses that make the history mean anything.
- **Escape**:
  - `lemma_server_ok_boot` proved `server_ok([Start { cfg }], cfg)`: it is satisfiable alone, at boot.
  - The non-vacuity rule (§7.3, Review Focus 1) was applied per relation, never to `turn`'s whole statement. Nothing
    asked for a history with two consecutive `server_ok` states and `turn_events_ok` between them.
  - Each piece had a witness; their conjunction had none.
- **Class**: C9 COMPOSITION GAP. Each contract is satisfiable, but the sequence the shell runs is not covered: here,
  the `Io` calls `turn` makes between units.
- **Catch**:
  - `theorem::lemma_turn_satisfiable` proves three things together:
    - `server_ok` of boot's history;
    - `server_ok` of that history followed by a clock read;
    - `turn_events_ok` between the two.
  - It is a proof obligation (README order 1). Any later change that makes a turn's statement unsatisfiable again
    fails Verus on this lemma.
  - Task 23's `turn` must satisfy the same conjunction, so its proof is the general catch. This lemma catches the class
    before `turn` exists.
- **Evidence**: with `Unit::Observe`'s arm of `unit_step` replaced by `false`, `scripts/quick.sh shell/theorem` fails:
  - `error: assertion failed` at `lemma_run_observe`'s `assert(unit_ok(last, Unit::Observe { e }, new))`;
  - so `lemma_server_ok_boot_observe` and `lemma_turn_satisfiable`, which rest on it, fail too.

  With the arm restored, shell verifies.
- **Fix**:
  - `Unit::Observe { e }` is a unit whose step is `observe_ok`. It applies to a `Clock` read, a `Rand` pool or the
    `DfRequested` result, and nothing else moves:
    - the history gains `e`;
    - a clock read moves `last_now` to its `now`, which must be `max(last_now, read)`.
  - `lemma_run_observe` shows that the unit keeps T1-T6 of a run.
  - `Units::record` is its exec counterpart, and `Server::boot` uses it to record the DF result. `boot` now ensures
    `server_ok` of `[Start, DfRequested]`.
- **Why the change is RFC-correct and not a weakening**:
  - The histories `server_ok` newly admits differ from the old ones only by `Io` observations.
  - An observation changes no connection, route, timer or slot; `units_frame` and slot equality hold.
  - So every T1-T6 clause about connections reads exactly as before.
  - Before the fix, the statement was false of every real run, so the theorem was vacuous for the program it
    describes.
