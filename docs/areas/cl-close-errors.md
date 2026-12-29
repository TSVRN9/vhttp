# cl-close-errors: removing `assembly::errors_answered` (option R)

quic: the walk stops at the first packet in error; `on_datagram` judges that pass, and one further pass runs for each packet behind it
(`api_spec::passes`, RFC 9000 §12.2; cl-errors2). cl-errors3 takes quictls and the shell (E5 to E8).

## Interface agreed / asked of quic

- `conn_step_pass(.., first)`, `pipe_mid(pass_cx(..), c0, rx, kp, f, m, c1, c2, kp1, f1)`, `accept_mid(.., c0, c, f)`, `accept_counted`.
- Asked (not yet built): the passes read as one list judged in turn. (1) `all_from(w, off, kp, f)`: `open_next_kp` iterated to the datagram's end,
  whatever the connection, each entry (packet or header, in error, offset). (2) From `c0` through the first pass and `passes` to `n`: there is `took`
  (false for every error) with `n.rx_log == c0.rx_log + marked_pkts(..)`, `v_dgram_in` / `v_dgram_took` / `conn_took_logged` over that list, and,
  `n` open, `dropped_for(c0, n, .., i)` for each `i` not taken. With it quictls' `turn_lost` and the shell's excuses keep their shape.

## Statements after the change (done)

- quictls and the shell read the first walk and the passes behind it as one list (`passes_flat::{all_from, listed}`). Each entry is processed, dropped
  with a reason (`dropped_for`), or is a packet in error that ends the connection.
- quictls `qs_where::why_unmet` has no arm for a later packet in error: a packet in error is judged at its turn. `errs_at`, `judged_after` and
  `first_behind` are gone.
- shell `excused`, `first_reason`, `packet_corner` and `first_corner` lose the excuse "a later packet of the datagram is in error"
  (`whys::before_error`, `first_behind`; row gate-walk-errors). `critic::met::lemma_behind_an_error_rejects` now holds of a packet in error too.
- `quictls::api_spec::qs_met::past_limit` counts the failures of every pass.

## What `errors_answered` still asks

The corners that `packets_opened` has too: a 1-RTT generation left behind (`left_behind`, row e4-gen-tried) and a packet turned away out of its order
(`turned_oddly`, `full_oddly`, row gate-log-offsets). The premise goes when those rows close; it is not removed here.

## Rulings (the RFC's side)

- A packet in error is judged at its turn, and one in front of another in error too (RFC 9000 §12.2: each processed individually).
- A packet behind one that ends the connection is not processed (RFC 9000 §10.2).

## Left open

- `receive_error_ok` and `accept_error_ok` speak of the errors the first walk finds. That an error of a later pass ends the connection with its code is
  attributed by `closing_why`, not asked by those two clauses.
