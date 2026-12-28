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

## The patch taken further (cl-lift2-ids; not committed, no code changed)

Applied it, issuing only when the datagram had packets, with `packets_from` admitting `local_adds` in place of `rxq_of(new) == rxq_of(v)`.
`scripts/dev.sh`: 81 verified, 6 failed (the nearest users of `packets_from` only). `open_ask` is also short by the 32 bytes `issue_cids` asks.

The rxq equality is not the only clause. Read off the code:

- `packets_from` and `packet_stops` also say `gate_kept(v, new)`: `new` takes exactly the packets `v` does. The gate reads the active IDs
  (`local_has_cid`), so an issued ID makes it take a packet `v` refused. The clause has to admit that for a packet addressed to a newly issued ID.
- `refusals::lemma_error_shut` reads `gate_kept` to say why the packet in error was dropped. With no packet of the datagram processed, its
  destination may be the new ID, so either `dropped_for` admits that too or no ID is issued then.

Both loosen public ensures of `ConnApi::on_datagram`. Issuing before the packets moves the same exception to `conn_counted` and does not remove it.
A separate `ConnApi` op called after `on_datagram` moves it to the step clauses of h3s or of the shell's unit.

## After the server draws again, the lift still needs

- quic: short of the client's limit after `issue_cids`, a slice of `rand_cids` repeats an ID or token (four slices, at most three to fill).
- quic: a delivery invariant for NEW_CONNECTION_ID. `conn_held::held` has `waits_held` for RETIRE_CONNECTION_ID only; nothing says that an
  active ID not pending is in a packet in flight, in one whose report waits, or was acknowledged.
- Not looked into: `ISSUE_CAP_LIFETIME`, where `owes_id` counts the IDs in packets not lost and quic counts the ones issued.

## The coordinator's ruling, and every other place to draw

Neither: no `on_datagram` clause is loosened and `id_draw_repeated` is not widened; draw somewhere else. The draw has to happen in the turn of the
datagram: the wait after it already owes the ID. Read off the public statements; no site was tried in code:

| Where | What it hits |
|---|---|
| `ConnApi::poll_transmit` (and `poll_cid_updates`) | takes no random bytes; `frame_poll_transmit` says `issued_g`, `ever_spec` and `cid_updates` are unchanged, `frame_poll_cid_updates` that `local_cids` and `issued_g` are |
| `accept`, `on_handshake_complete` | take random bytes, but are not called after each datagram |
| every other `ConnApi` op | takes no random bytes |
| `ConnApi::on_timeout` after the datagram | the op itself fits (it draws on any open, complete connection, and says nothing of packets accepted), but nothing calls it then. A call in h3s breaks `h3s_on_datagram_mid` (the pump runs from the datagram's step); one in quictls or the shell's unit breaks `theorem::delivered` (the slot's state is `receive_step`'s), part of `Units::on_datagram`'s `dispatch_ok` |
| a retry deadline in `next_timeout` | `next_timeout` answers later than `now` when `v_timers_later(now)`, so the deadline changes that definition; and a wait that ends at once still owes the ID |

So the row stays open. One narrower question is left for the coordinator: whether `delivered` may say "`receive_step`, then `timeout_step`". Each
step's clauses would hold as they do now; the unit's relation would record one step more, and the master proofs that read it would follow.
