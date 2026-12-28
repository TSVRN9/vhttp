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

## Two rulings on the statement (2026-12-28)

Both were places where `owes(.., NewId(n))` held of a server that does all it may (read off the statement and `LocalCids`, not shown by a run).

1. **The lifetime cap counts every ID sent.** `owes_id` asked `seqs_issued(kept_out) < ISSUE_CAP_LIFETIME`: an ID that the client retired,
   whose only NEW_CONNECTION_ID was then declared lost, was in no kept packet, so after sixteen the server owed one it may not issue. It now reads
   `frames_out`. RFC 9000 §5.1.1: "An endpoint MAY limit the total number of connection IDs issued for each connection". With fewer than sixteen
   sent the ID is owed as before (`critic::debt::lemma_no_spare_id_rejects`).
2. **A repeat within one draw counts.** `id_draw_repeated` knew IDs drawn before this turn's clock read; `issue_cids` also refuses a candidate
   whose reset token another of the same draw has (the shell's picks differ as IDs; tokens are a MAC and no injectivity is assumed). RFC 9000
   §10.3.2: "The same stateless reset token MUST NOT be used for multiple connection IDs." With no draw since the client was last heard from,
   nothing is excused (`critic::silences::lemma_no_draw_no_id_rejects`).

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
