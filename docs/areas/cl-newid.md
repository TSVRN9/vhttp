# cl-newid

Row owes-lift, items (3) NewId and (7) Retire.

## Done: Retire (7)

`master::lifted` takes `Duty::Retire` as it is; `retires_said` is gone. No change of the server.

- quic holds that each RETIRE_CONNECTION_ID that waits for its acknowledgement is in a 1-RTT packet in flight, or in one detected whose report waits
  (`ld_set::waits_held`, in `conn_held::held`).
- `master::retires_out`, the excuse of `owes_retire`, counts the IDs with such a frame on its way, neither acknowledged nor lost (`flies_with`), so what the
  server holds waiting excuses the next one. An ID sent again after an older packet was acknowledged counts (RFC 9000 §5.1.2: "allow for sending and
  tracking"). `critic::drops::lemma_retirement_unsent_rejects`: with every earlier packet acknowledged or lost, the next one is owed.

## Open: NewId (3)

Read off the code, not shown by a run. `id_draw_repeated` excuses the server while a draw since the client was last heard from repeated an ID or a
token. `issue_cids` runs when the handshake completes, on each RETIRE_CONNECTION_ID and on a timer, so a datagram after a refused draw draws nothing:
the excuse ends and the ID is still owed.

Tried: `issue_cids` at the end of `on_datagram_body_b` (`cl-newid-issue-on-datagram.patch`, not applied; it does not verify). The budget fits
(`c_dgfix`), and 11 of the body's clauses hold of the state after it (`lemma_issued_after`). Seven do not as written: `conn_frames_judged` and `took_all`
say the state after the datagram is the state after its packets (`rxq_of(new) == rxq_of(v)`, `rx_same`), which issuing an ID ends; `streams_rx`,
`rs_left`, `rx_steps`, `crypto_came`, `error_ends` were not looked into. So the change rewords public ensures of `ConnApi::on_datagram` and what reads
them in h3s, quictls and shell.

## The server's change (2026-12-28)

A datagram now draws: `Connection.redraw_at` is armed at the end of `on_datagram` while IDs are short (RCA
docs/rca/2026-12-28-owed-id-waits-after-a-refused-draw.md), and the shell serves the slot's due timer after the datagram, in the same turn
(`server::serve_again`, `Units::spare`). `NewId` is not in `master::lifted` yet.

Rulings:

- The redraw is a timer of the connection: it is one of `timers_later` and `next_timeout`'s terms (RFC 9000 §5.1.1, "SHOULD ensure"). The text of
  `next_timeout`'s and `on_timeout`'s ensures is as it was; `on_datagram`'s gained one clause, every other op's frame keeps `redraw_at`.
- `fair::work_end` no longer asks that a timer was due at the turn's start before the work's connection's timer runs again: the work arms one.
- `x_two` and `x_half_max` have `x_spare`, four table lookups, and the second half's timer also in a turn with none due. `x_turn` is as it was.
- `conn_sat_open`'s "leave the view as it is" ops are shown at `zu` with no redraw armed.

## To lift NewId

- quic: every ID issued is waiting, in flight or acknowledged (as `ld_set::waits_held` has of RETIRE_CONNECTION_ID).
- The server: a slot short of IDs has its redraw armed, or a draw since the client was last heard from repeated one. `serve_again` leaves a due timer
  unserved only where its part of the pool is not four new IDs (`part_fresh`), which is such a repeat; a stopping server's step takes no datagram.

Checked at 8ea373394: quick.sh (seed 0) on the changed modules and their direct users, cargo test, the gates, ct-check. Not run: seeds, whole crates.

## Two places where the statement refuses a lawful server (open)

`84c86fd30` loosened the statement for both; it is reverted, since a looser statement needs the owner's approval (asked for).

1. **The lifetime cap.** `owes_id` asks `seqs_issued(kept_out) < ISSUE_CAP_LIFETIME`, and quic does not send a lost NEW_CONNECTION_ID again
   once the client retired its ID. The server can meet this: RFC 9000 §13.3 has the frame "retransmitted if the packet containing them is
   lost". To do: keep such a number pending, and send it while fewer IDs than the client's limit are in use (`frame_ok` counts it with them).
2. **A repeat within one draw.** `issue_cids` refuses a candidate whose reset token one of the same draw has; `id_draw_repeated` counts only
   draws before this turn's clock read. A later turn does not help: the ID is owed at the clock read between, and every retry can repeat
   again. No proof excludes it without assuming the MAC injective. This one needs the statement.

## Where the lift stands

Done in quic:

- A connection left short was refused a repeated draw (`conn_paths::v_short_refused`, on `on_timeout` and the completing
  `on_handshake_complete`; `on_datagram` arms the redraw instead).
- A number the client retired is not in use (`rfc_conn::ids_gone`, both ways; `cid::ids_stay` says no ID went out of use or came back).
- Each number below `ever.len()` that waits for no frame was sent: already in `LocalCids::wf` (`local_steps_ok`).

Left, all in shell:

- Every ID in a slot's `LocalCids::ever` was drawn, so a refusal is `id_draw_repeated`.
- Over the run: a slot open and short has its redraw armed, or a draw was refused since the client was last heard from.
- At a clock read, as `home_retires` does for RETIRE_CONNECTION_ID: `set_held` puts each active ID with no frame waiting in a packet not
  lost. Then `NewId` goes into `master::lifted`, with the critic for the near case.

## The lift from here (2026-12-28, 22:30)

Done in `quic`: `LocalCids::lemma_all_sent` and `rfc_conn::lemma_ids_said` (with no frame waiting, every number issued was sent and none
retired is in use), beside the refusal facts above.

`NewId` can be lifted but for the two open cases without any change to the statement, which narrows the premise:

- **Corner**, said of the acts: `seqs_issued(frames_out) >= ISSUE_CAP_LIFETIME` (all numbers went out), or some ID the draw would give repeats
  one of the same draw.
- **Where it can be lifted:** a connection not in the backlog with `redraw_at == u64::MAX` (an armed redraw at a clock read means the turn's
  spare pool part was not fresh), and every wait.
- **The invariant still missing:** of each open slot, `v_wants_id` implies the redraw is armed, or `draw_refused` of the rand of the last
  issuing call, a pool part drawn at or after the turn of `last_heard`. Only `on_datagram`, `on_timeout` and `on_handshake_complete` change
  `redraw_at`; `quic`'s step relations frame it elsewhere. A ghost in `Connection` for that rand keeps the induction to a frame fact.
- Then: the clock-read lemma on the pattern of `home_retires`, `NewId` in `lives_asleep_rest` under those guards, and a critic.

### Looked at, 22:35

No ghost is needed: the invariant can name a draw of the history. What has to travel is a relation per call, of `quic` and up:

    ask_kept(o, n): v_wants_id(n) && n.redraw_at == MAX ==> v_wants_id(o) && o.redraw_at == MAX
                    && the same ever_spec and active_spec

It holds of every call that frames `redraw_at` and of `on_datagram`; `on_timeout` and `on_handshake_complete` instead give
`v_short_refused(n, rand)`. `conn_why_kept` travels far but covers those two calls, so it cannot take the conjunct as it is, and
`cid_log::cids_same` says nothing of `active_spec`. So the thread is: `quic` step relations, the `quictls` calls on the datagram and timer
paths (which must hand `rand` on), the `shell` units, then the run induction. None of it is written.
