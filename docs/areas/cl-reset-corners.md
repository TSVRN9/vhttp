# cl-reset-corners (1) and (5): premise `acts_allowed` / `resets_answered`, the corner of the token's own connection

Base: `phase-cl-errors5` merged with `phase-cl-close-resets`. No statement changed.

## Ruling

RFC 9000 §10.3.1: a datagram of which no packet can be processed is checked for a token, and a match drains. So where a packet in error has
the server close and no packet was taken, the token after it still counts as a Stateless Reset: `exact::reset_now` holds of an open
connection that drains with `rx_log` unchanged, close kept or not.

## Proof

- quic: `on_reset_candidate` drains a closing connection for a matching token; an error close leaves `peer_cids` alone (`conn/frame_stop.rs`).
- quictls `resets_idle::lemma_receive_idle`: a `receive` that took nothing drains iff the datagram ends in a token looked for before it.
- shell `own_reset::own_named`, `reset_drain`: `reset_corner` asks only that the datagram names no other life and fits a UDP payload.

The server's behaviour did not change.

## Left

A packet of the datagram is taken (in `rx_log`) and has the server close, and the datagram ends in the client's token (row
mm-quits-settled, case 1). `reset_told` is then asked of logs that hold the datagram's own packets; `rfc_resets::lemma_reset_told` needs
`q_tied`, kept only of an open connection. A route, not tried: from `reset_told` before the datagram, with (a) no entry becomes used by
`receive`, (b) `told_prior` of the logged frames stays at or below `peer_cids`' largest Retire Prior To after it, in any phase.
