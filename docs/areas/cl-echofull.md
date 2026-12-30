# cl-echofull: a PATH_RESPONSE or HANDSHAKE_DONE owed with every record in flight (row echo-held-records)

| Step | What | State |
|---|---|---|
| 1 | The close for a PATH_RESPONSE; `Duty::Echo` without `tracked < MAX_RECORDS` | done |
| 2 | The same for HANDSHAKE_DONE and `Duty::Done` | done (2026-12-30): the ground, its critics, the server's close |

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

## The HANDSHAKE_DONE ground (cl-goneshut-done, 2026-12-30)

Second ruling, relayed by the coordinator from the reviewing session as approved by the owner: close, not path datagrams (RFC 9000 §9.1);
the late ACK is settled in the ground, not the server.

- `full_at` has a second arm, `master::errors::done_dropped`: the handshake is complete and every packet sent with a HANDSHAKE_DONE,
  if any, was declared lost.
- **Never sent is read as owed** (coordinator, 2026-12-30), from the reviewing session's first sentence: HANDSHAKE_DONE owed and all
  1,024 records in use. It differs from that session's wording for the arm ("a HANDSHAKE_DONE among the acts was declared lost, none
  was sent since"). Without it the history under "Keeping the last record does not work", with the frame never sent in step 1, has no
  ground.
- Critics in `critic::table_close`: `lemma_done_close_witness` (had, never sent and dropped); `lemma_room_close_rejects` (a free record
  refuses, either arm); `lemma_flying_done_close_rejects` (one sent and not declared lost refuses); `lemma_early_done_close_rejects`
  (before the handshake is complete).

### What the server's close, and `lifted` for Duty::Done at any `tracked`, needed (all built since: "Way A, narrowed")

The server can close when `hs_done` is `Pending`, the handshake is complete and the table is full (`conn_table_stuck`), with no memory
of losses. What that needed:

1. **quic**: `Pending` means that no record carries HANDSHAKE_DONE and none was acknowledged. `ld_held::told_held` has only the
   other direction (`Sent` means that one is carried). A report of a loss sets `Pending`, so this needs that at most one record ever
   carries the frame: an invariant over `fl[2]` and the backlog, through sending, acknowledging, detecting and pumping.
2. **shell**: such a state's acts give `done_dropped`: each HANDSHAKE_DONE packet that no record carries or had acknowledged is
   `is_lost`.
3. **shell, the reason carried between a run's two lists of acts**: `tabled` and `tabled_chain` hold that the plain list (no `Lost`) and
   the whole one both give the reason (`both_full`). The plain one gives the new arm only for a frame never sent. `echo_table` is the
   PATH_RESPONSE arm alone; the new arm needs the plain side to take the whole one's reason, as `moved_over` does for an end.
4. Then `master::lifted` and `rest_held`: no rest with the frame `Pending` over a full table (as `settled::owes_none` for a response).

### The quic invariant (cl-goneshut-done2, 2026-12-30): done

`told_held` holds `ld_once::lone_done`: among the 1-RTT records in flight and those waiting for their report, at most one carries
HANDSHAKE_DONE; none does, and none that carried it was acknowledged, while `hs_done` is `Pending` (`lemma_pending_bare`, refused near
case `lemma_pending_carried_rejects`). `held` also has `done_late`: `Sent` or `Acked` only once the handshake is complete. That is item 1
above.

### The plain lives: why the close needed a ruling

`story::accounted_by`, which every turn of the server ensures, has `accounts_proved` of the plain lives (no act of loss recovery) as well
as of the whole ones, and both have `closes_known`. `done_dropped` asks that each HANDSHAKE_DONE sent is `is_lost`, and a plain list has
no `Lost`. So after the frame was sent, lost and the table filled, the close has no ground on the plain life (read off the definitions).
The PATH_RESPONSE arm has no such case: a plain list has no fewer packets outstanding than a whole one. Neither a weaker conjunct of
`accounted_by` nor a wider ground was allowed without a ruling: the next section is it.

Not tried: the plain lives carry the `Lost` acts of the packets with HANDSHAKE_DONE. `accounted_by` would read the same, over other lives
(`led_of`). Such a `Lost` also makes the packet's other frames owed again there and lowers `tracked`, and `strip` and `plain_acts` split
plain from whole by those acts; no clause over plain lives was checked against it.

### Way A, narrowed (cl-goneshut-done3; approved by the owner 2026-12-30)

The reviewing session ruled that `closes_known` on the plain lives may be met by the whole life's acts at the same point only for the
`done_dropped` ground. `shell::beside` states it (`closes_beside`, `accounts_beside`); `story::accounted_by` now has `accounts_beside`
of the plain lives in place of `accounts_proved`. `accounts_proved` of the whole lives, `master::accounts` and `done_dropped` are as
they were. It weakens one conjunct of what every turn ensures, for that ground alone: the owner approved exactly this on 2026-12-30, and nothing
wider.
`critic::table_close` refuses a close over a HANDSHAKE_DONE still in flight and any other close that the plain acts do not know.

Built:

- The server closes: `quic` poll sends the close where the path takes it and a packet number is left; `quictls::lemma_stuck_closes`. Both
  are conditions of `conn::done_owed`. The budget's adds no excuse on a home connection (`road::lemma_road_free`: no amplification limit
  there). An open connection out of numbers is not closed for HANDSHAKE_DONE: the poll closes it without a word (RFC 9000 §12.3), so
  none is open after a poll (`conn_step_poll_transmit`), and `settled::owes_none` says so of a wait.
- A stuck state has the whole acts' ground: `shell::done_stuck`, `stuck_acts`, `tabled_chain`.
- `tabled::internal_beside` says of each INTERNAL_ERROR close of a plain list that the list knows it, or that the whole life's acts
  to the same point had the HANDSHAKE_DONE dropped. `reasons::lemma_lift_reasons` ensures `closes_beside`.
- A close that has been sent is in the connection's log, so the reasons a connection is gone read the log (`over_why::lemma_logs_end`
  and its like). `over_why::lemma_closing_end`, about a close not yet sent, now requires `v_closes() == 0`, and there the ground is
  still the plain one (`tabled_chain::slot_why`).
- `master::lifted` has `Duty::Done` at any `tracked` (`home_owed::lemma_home_done`: a HANDSHAKE_DONE owed with every record in use
  is `conn_table_stuck` while a packet number is left, which no open connection is at a wait). As the other duties there, of a client that stayed at one address.

## HANDSHAKE_DONE: the first ruling (cl-goneshut-done, 2026-12-29)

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
