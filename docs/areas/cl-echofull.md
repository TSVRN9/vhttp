# cl-echofull: a PATH_RESPONSE or HANDSHAKE_DONE owed with every record in flight (row echo-held-records)

| Step | What | State |
|---|---|---|
| 1 | The close for a PATH_RESPONSE; `Duty::Echo` without `tracked < MAX_RECORDS` | done |
| 2 | The same for HANDSHAKE_DONE and `Duty::Done` | open: see below |

## Rulings

- **Where the close is** (coordinator: close; the rest is ours). The glue closes before a poll: at `transmit`, if the connection is
  open, every record is in flight and a PATH_RESPONSE is owed on some path (`conn_table_stuck`), it closes with INTERNAL_ERROR and then
  polls (`qs_poll_close`). A poll that sends nothing fills no table, so after it no open connection is stuck: that is what
  `settled::owes_none` says at a wait, and why `Duty::Echo` needs no condition on the records.
- **The ground** (`master::errors::full_table`): at some act `n` the table holds `MAX_RECORDS` or more packets by the acts
  (`tracked`), an echo is owed, and every datagram sent from `n` on holds only closes. It is `may_close`'s, of INTERNAL_ERROR only.
  `tracked` counts by the acts, which have no fewer packets outstanding than loss recovery has records (`table_at`).
  Witness `critic::table_close::lemma_brim_close_witness`; rejects `lemma_room_close_rejects`.
- **quictls's reason for a close** takes a witness pair (`why_known`: the AEAD limit, the table), so that a close of INTERNAL_ERROR with
  no reason in the connection's record stands over a full table (`shell::tabled`, `tabled_chain`).

## HANDSHAKE_DONE: ruled, not built (cl-goneshut-done, 2026-12-29)

Ruling, relayed by the reviewing session as approved by the owner: a HANDSHAKE_DONE owed (as a PATH_RESPONSE) with all `MAX_RECORDS`
(1,024) records in use closes with INTERNAL_ERROR; allow that ground and no wider. No code or statement was changed for it.

- **What stops it.** The ground would read `owes_done` at the act with the full table. `owes_done` is loss-aware: a packet with
  HANDSHAKE_DONE that was declared lost still counts if an ACK frame names it later (`master::missing`). Our quic drops the record when it
  takes the loss report (`done_report`), so it cannot tell that case from one where the frame is owed: `hs_done` is `Pending` in both.
  `echoes_due`, the PATH_RESPONSE half's notion, counts what was sent and has no such case.
- **What is free.** The other direction needs nothing new: at a rest, `!Pending` gives `!owes_done` (`home_held::lemma_done_kept`), so
  `Duty::Done` at any `tracked` would follow from the close by `Pending`.
- **Not added to the statement alone**: with no server that uses it, the ground would only let a worse server pass, and `lifted`
  could not move.
- The ways on are in row echo-held-records.

## Keeping the last record does not work (cl-goneshut-done, 2026-12-30)

The idea, with no close: while `hs_done` is `Pending`, no packet without HANDSHAKE_DONE takes the last free record. Read off the code and the
statement; no code was changed, and no run or proof shows that the server reaches the first state.

1. 1,023 records are in use. The HANDSHAKE_DONE was declared lost, and the window of the current path, to address A, is full.
2. A packet of probing frames alone brings a PATH_CHALLENGE from address B (the current path stays A). B has a window of its own
   (`cc[path_slot]`), so `may_reach` holds.
   - A server that keeps the record sleeps with the echo owed: refused (`critic::held_bytes::lemma_echo_waits_for_table_rejects`). The table
     is not full, so no ground to close.
3. So it sends the PATH_RESPONSE, in the last record. Then a packet from B that migrates the connection, with no ACK frame (a PING). The new
   current path has an open window, and `migrate` keeps every record (`rs_kept`): 1,024 in use, HANDSHAKE_DONE owed, `may_fly`.
   - No record is free and no echo is owed, so no ground to close: refused (`lemma_done_waits_for_table_rejects`).

Keeping the record only while the HANDSHAKE_DONE could go at once gives the same history. More records kept only move it down.

**What else takes the last record**: probes of 1-RTT carry an owed HANDSHAKE_DONE, so they do no harm; data stops at `N_DATA`; a
CONNECTION_CLOSE is not recorded. Path datagrams are the one taker that does not carry it.

**Not tried**: put an owed HANDSHAKE_DONE in every path datagram too. Step 2 then sends both in the one record, nothing is kept and nothing
is closed. It sends a frame that is not a probing one (RFC 9000 §9.1) to an address the connection is not on, which needs a ruling; and it
needs, in quic, that a record is free when `hs_done` turns `Pending`.

## Where it is proved

- Every close of INTERNAL_ERROR in a datagram of every life is known from the acts: `tabled::lemma_tabled` (induction over the run;
  `tabled_chain` is one transmit's chain of states). A closing connection with no close sent: `over_why::lemma_table_why`.
- No full table with an echo owed at a wait: `settled::owes_none`, `rest_echo::lemma_echo_records`.

## The two gaps, closed (cl-echofull2, 2026-12-29)

The table-full ground is the only ground of `close_known` that loss recovery's acts change: a plain life (no `Acked`, `Lost`) counts every
packet sent as outstanding, so its table may read as full where the whole life's is not.

- **The reason does not carry from a plain life to the whole one** (ruled: read it off the run). `moved_over`: `over_moved(h, cfg, l, z, e, t)`
  is `was_over` of the plain life `l` with a reason that holds of the whole one `z` too (`end_moves`); `reason_moves` is the same for one close.
  The predicates the story proof keeps of plain lives (`excused_run`, `heard_out`, `second_out`, ...) ask it in place of `was_over` and take the
  whole life beside the plain one.
- **What a token ends** (`ends_in_given`) does not carry either. `blind_recv::recv_moved` is what the run says of each datagram received, with
  the token's end read by the whole lives (`answers::lemma_answered_moved`, `begun::lemma_begun_moved`); `answered_ok` and `begun_ok` of the
  whole lives come from it.
- **A transmit cut by the table close** left out its recovery steps: `woven::whole_one` records them since phase-cl-quits (merged at 22ac46df9;
  that branch's tip after it does not build under Verus: quic `path::expired` took a second argument and `quictls/ends.rs` passes three). The
  merge was not enough by itself: `tabled` read an ending transmit's whole life as `put_all`. `tabled_end::lemma_ending_shape` now gives it as
  a list `g`, recovery's acts woven for the datagrams sent while open, then the unit's last `xs.subrange(lo, ..)` as they are;
  `tabled_chain::based` is what the chain of states asks of such a `(g, lo)`.

## The close's code in `closes_ok`

`closes::closing_sent` let a send close the connection for the AEAD's limits only, so `lemma_sends_close` failed once the glue closed for a
full table. It now also takes INTERNAL_ERROR, only from a state with `conn_table_stuck` (RFC 9000 §20.1;
`closes::lemma_closing_sent_narrow_rejects`).
