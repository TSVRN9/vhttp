# cl-asleep4: `lives_asleep_rest`

Takes over from cl-asleep2 (`docs/areas/cl-asleep2.md`, whose last section says what each item needs).

## Done

- A path the client comes back to, or the timer falls back to, short of its 1200-byte probe, gets it
  (`docs/rca/2026-12-28-probe-owed-on-a-path-come-back-to.md`). For the timer's case `conn_step_on_timeout`'s "the
  timer starts no challenge" had to become "at most one, on the path fallen back to" (`conn_paths_timer`).
- An open connection owes no `Close` at any clock read (`shell::uses_close::lemma_open_no_close`), and
  `uses_rest::lives_asleep_rest` no longer asks for it.
- An open connection with nothing in recovery's queue, of a client that had not moved, owes none of
  `uses_rest::again_owed`: what was sent once, and that every packet decided is counted (cl-close-asleep's
  `queued.patch`).
- `master::spent`: unacknowledged 1-RTT numbers run out at 2^32, not 2^31 (RFC 9000 §17.1; RFC's side);
  `unshown`'s packet counts leave out what is spent (`docs/rca/2026-12-28-unacked-numbers-excuse.md`).

- An open connection of a client that had not moved owes no `Challenge`, the second one of 1200 bytes included: it
  follows an answered one, and such a client sent no PATH_RESPONSE (`uses_rest::lemma_no_wide`). No invariant over
  the run was needed for it.

## Open

- `owes_wide` of a client that moved.
- `Close` of a connection that is no longer open.
- RFC 9000 §10.2.3: before the handshake completes the server sends no 1-RTT CONNECTION_CLOSE (SHOULD). The master
  statement does not owe one there (`k is OneRtt ==> hs_complete`), so no premise rests on it. A tried fix
  (`c6c041f8c` on `phase-cl-asleep4-close1`, quic only) does not reach the wire: quictls forgets the 1-RTT keys of a
  connection neither complete nor open, and its entry points ensure it (`v_one_rtt_forgotten`, RFC 8446 §6).
- That a connection quic ended for running out of numbers is `master::spent`; `master::gone::end_told` still has the
  loose count.
- The queued connection's duties that rest on records waiting in recovery's queue, and on the work left.
- `shut_silent::unshown`.

## Checked

Seed 0: the whole `shell` crate (before the `Challenge` step: its module and direct users); `quic` and `quictls` by changed module and direct users only. Tests of quic, quictls
and shell; textgate, proof-callers, duvet, check-quotes. Not run: five seeds, `verify.sh`, mutants.
