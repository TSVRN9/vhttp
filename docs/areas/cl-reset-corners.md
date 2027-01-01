# cl-reset-corners (1) and (5): premise `acts_allowed` / `resets_answered`, the corner of the token's own connection

Base: `phase-cl-errors5` merged with `phase-cl-close-resets`. No statement changed.

## Ruling

RFC 9000 §10.3.1: a datagram of which no packet can be processed is checked for a token, and a match drains. So where a packet in error has
the server close and no packet was taken, the token after it still counts as a Stateless Reset: `exact::reset_now` holds of an open
connection that drains with `rx_log` unchanged, close kept or not.

## Proof

- quic: `on_reset_candidate` drains a closing connection for a matching token; an error close leaves `peer_cids` alone (`conn/frame_stop.rs`).
- quictls `resets_idle::lemma_receive_idle`: a `receive` that took nothing drains iff the datagram ends in a token looked for before it.
- shell `own_reset::names_no_other`, `reset_drain`: `reset_corner` asks only that the datagram names no other life (no unit takes one longer than a
  UDP payload).

The server's behaviour did not change.

## A packet of the datagram is taken and has the server close (row mm-quits-settled, case 1)

`exact::reset_now` now also holds where the logs after the datagram, its own packets among them, still give the token at its end as one to
take (`rfc_resets::reset_told`); `said_acts` is handed the datagram for that. So the life has its `Reset` there. No premise of this base
changes by it: the excuse it is for, `shut_ticks::token_ended`, is on `phase-cl-resent2`.

## Left

1. After the merge with `phase-cl-resent2`: narrow `token_ended` to the datagrams whose end is no `reset_told`. It needs, in quictls, that an
   open connection that drains by a datagram, the client having sent no CONNECTION_CLOSE, looks for the token at its end.
   `rfc_tokens::lemma_held_given` then gives all of `reset_told` but what the last packet logged asked to be retired.
2. Where that last packet (the one in error) asked for the token's ID to be retired: `master::reset_ok` counts that frame as retiring it
   (`we_retired`), the server did not act on it and takes the token. No `Reset` act can be there, so the excuse stays for that case.

## After close-resets' path rule (cl-errors5 merge)

A token drains only from a path its ID was sent on, also a closing connection (`conn_reset_at`); `resets_idle::lemma_receive_idle` says it of
`v_reset_matches_on`. Left of `reset_corner`, both with close-resets (the token-first route and the table, row reset-token-addr):

- the datagram's first ID names another connection;
- `given_elsewhere` without `given_to_another`: done (docs/areas/cl-toldcorner.md).
