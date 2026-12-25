# cl-recv: `received_ok` over the server's own lives

Brief R4 (docs/areas/cl-mplan.md). `received_ok` says of each datagram that came: a connection there took it, or it was answered. Its parts are proved one at a time, each as a clause
of its own in `accounts_proved`; `received_ok` still includes them.

| Piece | State |
|---|---|
| 1. The reset tokens in the route table are ones the slots' connections were given (row e4-token-table) | proved (shell `token_table.rs`, quictls `token_given`) |
| 2. The IDs in the table are ones the slots' connections have | proved (shell `id_table.rs`, quictls `ids_on`) |
| 3. `answered_ok`: Version Negotiation and Stateless Reset | proved (`answers.rs`) |
| 4. `begun_ok`: a client's first Initial gets a connection or a Retry, or there is a reason not to | proved (`begun.rs`, `unlucky.rs`) |
| 5. `all_opened`, `errors_seen`, `reset_seen` | open |
| 6. gate-walk-ends: what the walk over a datagram's packets leaves out | said over the run (`whole_by`, `error_dropped`), proved; the fix of the walk itself is open |

## How it goes to the lives

- A slot's life is `alive` for the master when the datagram comes (`answers::lemma_slot_alive`): it began before, and what ends it is a later event.
- The table leads an ID or a token only to a slot that has it, and what the slot's connection has is in its life's acts: the tokens in the frames it received, the IDs in `l.ids`.
- The slots taken, and the handshakes in progress, go one to one into the lives there (`begun::lemma_into`). A handshake the server counts is one whose client was sent no HANDSHAKE_DONE:
  quic's invariant has `log_done` for it (no HANDSHAKE_DONE in any datagram sent before the handshake was complete, RFC 9001 §4.1.2).
- A datagram dropped because the turn's draw held too few fresh IDs (`Unit::Dropped`) counts as a unit that draws, so an ID in the table was drawn in an earlier turn, or from the first pool of this one,
  and the master calls the draw `unlucky` for the same reason.

## The excuse `ends_in_given`

`received_ok` lets a server leave a datagram that ends in a reset token of a connection there, if something was sent to the ID that the token is for (`ends_in_token`, RFC 9000 §10.3.1). `answered_ok` and `begun_ok` excuse one that ends in
any token given (`ends_in_given`; `critic::answers::lemma_token_is_given`). Since cl-r9 the table takes a token only once its ID was sent with (docs/rca/2026-12-25-token-before-use.md), so the code no longer needs the difference for an open
connection. To say so (row e4-token-table):

1. The slots' tokens are in sync (`v_tokens_in_sync`) whenever a datagram comes: in the units' `wf` beside `inv` (between `transmit_sends` and `poll_slot` it is not so), through `dropped::slots_sound`, which `unit_turn` has of a datagram.
2. The answer of a tail may end the connection after the tail's poll: its tokens stay in the table until the next tail. And a packet in error may bring a Retire Prior To behind the frame in error, which its log has and its IDs have not
   seen. So for a connection no longer open the clause needs the excuse still, and must name it: a connection whose acts show that it ended or closes.
3. Of an open one, `quic::rfc_resets::lemma_reset_told` and `client_reset::lemma_token_acts` give `is_reset_to`; the acts before the datagram are the life's at that view.

## What `all_opened` and `errors_seen` still need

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
