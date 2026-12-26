# cl-recv: `received_ok` over the server's own lives

Brief R4 (docs/areas/cl-mplan.md). `received_ok` says of each datagram that came: a connection there took it, or it was answered. Its parts are proved one at a time, each as a clause
of its own in `accounts_proved`; `received_ok` still includes them.

| Piece | State |
|---|---|
| 1. The reset tokens in the route table are ones the slots' connections were given (row e4-token-table) | proved (shell `token_table.rs`, `tokens_here.rs`; quic `tokens_held`) |
| 2. The IDs in the table are ones the slots' connections have | proved (shell `id_table.rs`, quictls `ids_on`) |
| 3. `answered_ok`: Version Negotiation and Stateless Reset | proved (`answers.rs`) |
| 4. `begun_ok`: a client's first Initial gets a connection or a Retry, or there is a reason not to | proved (`begun.rs`, `unlucky.rs`) |
| 5. `all_opened`, `errors_seen` | said of the lives, packets in error too, by `heard_out.rs`, `first_out.rs`, `second_out.rs` (docs/areas/cl-received.md) |
| 5b. `reset_seen` | open; quic and quictls done, the route table missing |
| 6. gate-walk-ends: what the walk over a datagram's packets leaves out | said over the run (`whole_by`, `error_dropped`), proved; the fix of the walk itself is open |

## How it goes to the lives

- A slot's life is `alive` for the master when the datagram comes (`answers::lemma_slot_alive`): it began before, and what ends it is a later event.
- The table leads an ID or a token only to a slot that has it, and what the slot's connection has is in its life's acts: the tokens in the frames it received, the IDs in `l.ids`.
- The slots taken, and the handshakes in progress, go one to one into the lives there (`begun::lemma_into`). A handshake the server counts is one whose client was sent no HANDSHAKE_DONE:
  quic's invariant has `log_done` for it (no HANDSHAKE_DONE in any datagram sent before the handshake was complete, RFC 9001 §4.1.2).
- A datagram dropped because the turn's draw held too few fresh IDs (`Unit::Dropped`) counts as a unit that draws, so an ID in the table was drawn in an earlier turn, or from the first pool of this one,
  and the master calls the draw `unlucky` for the same reason.

## The excuse `ends_in_given`

`received_ok` lets a server leave a datagram that ends in the reset token of a connection there, if something was sent to the ID that the token is for and that ID is not retired (`ends_in_token`, RFC 9000 §10.3.1).
`answered_ok` and `begun_ok` excuse that, and one thing more: the token of a connection that was over (`master::was_over`: from then on it takes in nothing and sends nothing but its close, and there is a reason for it). Row e4-token-table, closed. How:

- The route table gets a slot's tokens from the poll of its updates, when they are the ones looked for (`v_tokens_in_sync`). `quic::rfc_resets::tokens_held` says that each of an open connection is one to take by its two logs. The poll gives it
  (`lemma_polled_held`); a call that receives nothing keeps it, since what was sent stays sent and we retire only what the client told us to (`lemma_held_on`; `quictls::held` for `transmit` and the shell's answers).
- It is in the units' invariant (`slot_base`) and in `slot_sound`, which `unit_turn` has when a datagram comes.
- The acts are the life's at that view: `had_by(l, at, m)` cuts them there. `acts_before` would add packets that were kept for their keys and processed later.
- Why a connection that is over keeps the excuse: a packet in error may bring a Retire Prior To behind the frame in error, which its log has and its IDs have not seen, and its table entries stay until the next poll. Nothing answers for such a
  connection anyway (§10.2). Two of the reasons are wide: row e4-end-wide.

## What `reset_seen` still needs

`reset_seen`: a datagram that ends in the reset token of an ID we sent to, and that nothing else took, ends that connection.

1. quic: done. `cid_went::log_marked`, a conjunct of `rfc_conn::q_tied` (so of `conn_inv`): an ID with a token, not told to retire and given under one number, that a datagram of `out_log` went under, is marked as
   sent with. Beside it `log_given`: every datagram went under an ID that the client gave. `rfc_resets::lemma_told_matches` reads it off the logs: an open connection looks for each token of `told_alone`. Left out are the IDs, numbers and
   tokens that the client gave twice (`rfc_cids::contradicts`, against §19.15).
2. quictls: done for `on_reset_candidate` (`resets::lemma_reset_drained`): an open connection given such a tail is not open afterwards. Not said of `receive`, which looks at the tail only when the first packet did not open.
3. shell. The routing gives the datagram to that connection: by its token, or by the ID it seems to name. If its first bytes name another life, that one gets it and compares its own tokens only (row cl-reset-corners).
   Missing is the converse of `token_table::tokens_tied`: each token that a connection registered is in the table under its name. As it stands that is false when two clients give one token: `CidTable::apply` keeps the first, and when
   that connection ends the second one's token is in no table. So the clause needs "no other connection was given it", said of the lives.

## What `all_opened` and `errors_seen` needed

`taken::drops_known` has, of each datagram for a connection there: every packet that opens is processed or dropped for a reason (`dropped_for`), one in error closes or is dropped for a reason, and what the walk
did not come to lies behind a packet in error or past the integrity limit. To the lives:

1. The keys: `opens_at` is of the keys the connection holds, `all_opened` of `keys_of` with `tries_gen` over the acts. `heard` has one direction (a key used is `keys_of`'s); missing: a key of
   `keys_of` that is not `discarded` is held, for 1-RTT the generations of `tries_gen`.
2. The reasons, over the acts: `not_ours` to `misplaced` or `addressed`; `no_room` to `takes_from`; `ended_before` to `ending`; the challenges to `echoes_due`; `refused_for` to `full_record` and `forgotten`.
   Each at an `n` between the datagram and the turn's end (`in_order_at`): acts only grow by the packets of this datagram there, in order.
3. Past the integrity limit the connection closes in that `receive` (`ending`).
4. False of the server until the walk goes on behind a packet in error that the gate drops (row gate-walk-ends).
5. The second pass over the datagram that completed the handshake, the stash, and the first datagram of a connection have no `drops_known`.

## Findings

| | | |
|---|---|---|
| MM-138 | too strict: a connection whose client's Finished came with bytes that end it at once (RFC 9001 §4.1.3) is closed with TLS complete and its handshake not. The server counts it as a handshake in progress, `received_ok` did not, so a server with 64 of those that refuses the next client was unlawful | `unfinished`: a connection counts until its client was sent HANDSHAKE_DONE. An open one that holds it back owes it (`Duty::Done`) |
| MM-139 | too weak: `first_view` did not say that the server was not asked to stop. A run whose first view is stopped, with no `Stop` in its history, met `run_ok` and refused every client | `!s.stop` in `first_view` |
