# cl-close-errors: removing `assembly::errors_answered` (option R)

quic: the walk stops at the first packet in error; `on_datagram` judges that pass, and one further pass runs for each packet behind it
(`api_spec::passes`, RFC 9000 §12.2; cl-errors2). cl-errors3 takes quictls and the shell (E5 to E8).

## Interface agreed / asked of quic

- `conn_step_pass(.., first)`, `pipe_mid(pass_cx(..), c0, rx, kp, f, m, c1, c2, kp1, f1)`, `accept_mid(.., c0, c, f)`, `accept_counted`.
- Asked (not yet built): the passes read as one list judged in turn. (1) `all_from(w, off, kp, f)`: `open_next_kp` iterated to the datagram's end,
  whatever the connection, each entry (packet or header, in error, offset). (2) From `c0` through the first pass and `passes` to `n`: there is `took`
  (false for every error) with `n.rx_log == c0.rx_log + marked_pkts(..)`, `v_dgram_in` / `v_dgram_took` / `conn_took_logged` over that list, and,
  `n` open, `dropped_for(c0, n, .., i)` for each `i` not taken. With it quictls' `turn_lost` and the shell's excuses keep their shape.

## Statements after the change

- quictls `qs_where::why_unmet`: the arm `bad && exists y > off: errs_at(y)` goes; `judged_after(d, off, bad)` becomes `off` (a packet in error is
  judged at its turn).
- shell `whys::before_error`, `first_met`/`first_out::first_behind` go; then `errors_answered` with `lemma_errors_all`.
- E8 (behaviour): [bad Initial][good Initial] starts the connection and closes it (RFC 9000 §12.2, each packet processed; the error is a
  connection error whatever follows it).

## State

WIP: quictls does not type-check yet (port of each fact from the one step to the passes).
