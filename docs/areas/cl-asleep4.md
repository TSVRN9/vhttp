# cl-asleep4: `lives_asleep_rest`

Takes over from cl-asleep2 (`docs/areas/cl-asleep2.md`, whose last section says what each item needs).

## Done

- A path the client comes back to, short of its 1200-byte probe, gets it when the move challenges it
  (`docs/rca/2026-12-28-probe-owed-on-a-path-come-back-to.md`).
- An open connection owes no `Close` at any clock read (`shell::uses_close::lemma_open_no_close`), and
  `uses_rest::lives_asleep_rest` no longer asks for it.

## Open

- The timer's fall-back to a path short of its probe.
- The `owes_wide` invariant over the run.
- `Close` of a connection that is no longer open.
- The packet counts (`spent_count` and `master::spent`).
- The queued connection's duties that rest on other work.
- `shut_silent::unshown`.
