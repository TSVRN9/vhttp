# cl-asleep9: the `Close` arms of a connection that is no longer open

Follows cl-asleep5 (its note has the cases). Branch `phase-cl-asleep9`, from `phase-srv-int` with `phase-cl-asleep5` and
`phase-cl-goneline` merged.

## The merge (handed over first)

cl-asleep5 (f380a1ec5), phase-srv-int (79e8efa70) and the goneline work (b5a43fed5). What was more than a textual choice:

- `exact::reset_now` is the union: closing or open drains; the arms "quiet" and "nothing processed" stay for an open
  one, a closing one needs `reset_told` (its `rx_log` never moves, so "nothing processed" would claim every drain).
- `uses_held::close_held` keeps asleep5's form (`hs_taken`) and takes goneline's `!v_pn_dry()` (row close-dry-held).
- `uses_held::lemma_unanswered` is restated over `master::answered_in` (the statement changed under it).
- `quictls` `on_send` unfolds `v_tls_out` (the `keys_shown` clause of `conn_why_kept`).
- `gone_reset` stays removed; `gone_tls` is goneline's.

Checked: `quic`, `quictls`, `shell` whole on seed 0 (largest 7.85M, `quic` `poll_transmit_b`); the modules resolved
by hand on seeds 0-4; `cargo test`; the cheap gates but `carryovers`, which fails on e8b4df42b's subject (cl-asleep5's
own history, a merge naming phase-cl-asleep4-spent).

## Done

**TLS answered its flight and the connection closed before any of it was written.** No server bug: the premise was only assuming it.
`lives_asleep_rest` no longer asks that TLS answered no flight (`uses_held::no_flight` is gone) when it excludes `Close(Handshake)`
after a close; `uses_held::lemma_closed_unoffered` proves that nothing is owed. The chain:

- `quic` `conn_inv`: TLS's Handshake bytes are what the CRYPTO stream of that level was given (`tls_out.h == ctx_h.all_written()`).
- `quictls` `qs_ate::flight_shown`: a `transmit` whose datagram may carry the ServerHello, once TLS has answered with its flight,
  leaves the connection's Handshake keys shown.
- `shell` `closes::shown_kept` (in `closes_ok`): keys that showed stay shown. `flown::lemma_flown`, over the run: a connection that sent
  an Initial CRYPTO frame after TLS wrote its flight has shown its keys. So one whose keys never showed offered the client none.

## Open

- **A reset where the closing packet also retires the ID** (cl-asleep5's note). The premise is false for such a run: the connection drains
  by the token, `exact::reset_now` records nothing (`rfc_resets::reset_told` counts every received frame), and `Close` is still asked.
  The server is within RFC 9000 (a frame behind the error retired nothing), but the statement's `we_retired` counts it, and widening
  `reset_ok` would loosen a statement. The fix that loosens none is in `quic`: a connection that a packet ended takes the IDs that any
  frame of that packet asked to retire for retired, in the reset check (RFC 9000 §10.3.1 lets it: the client asked). `quinn` and
  `ngtcp2` stop at the frame in error and so keep the token.
  Tried (reverted): a `Connection` field `asked`, the largest Retire Prior To of any frame of a packet taken
  (`scan_frames_b` can give it), and a reset check over the entries with those below it unmarked. The check and its specs are
  small; the cost is the contracts above: a field written in `on_packet_b` is not carried by its ensures (`records_only`,
  `rw_kept` and the rest), nor by those of the datagram loop, and `tokens_given` then needs the clause "each
  NEW_CONNECTION_ID in `rx_log` asked for no more than `max(largest_rpt, asked)`" kept by every operation. A round of its own.
- **Every drain of a closing connection shows its reset token**: `quictls` now promises `token_held` (`resets::drained_by`), which with
  the item above closed gives `reset_told`. What is left of it is that same case.

## Checked

`quic`, `quictls` and `shell` whole on seed 0; the changed modules (`quic` `api::conn`, `conn::api_impl`,
`api_spec::conn_vocab::sat`; `quictls` `api`, `compose`, `qsg::ops`, `api_spec::qs_ate`, `api_spec::qs_step`; `shell`
`closes`, `cut_run`, `flown`, `uses_held`, `uses_rest`) on seeds 1-4; `cargo test`; the cheap gates but `carryovers` (as above).
