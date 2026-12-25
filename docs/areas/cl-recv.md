# cl-recv: `received_ok` over the server's own lives

Brief R4 (docs/areas/cl-mplan.md). `received_ok` says of each datagram that came: a connection there took it, or it was answered. Its parts are proved one at a time, each as a clause
of its own in `accounts_proved`; `received_ok` still includes them.

| Piece | State |
|---|---|
| 1. The reset tokens in the route table are ones the slots' connections were given (row e4-token-table) | proved (shell `token_table.rs`, quictls `token_given`) |
| 2. The IDs in the table are ones the slots' connections have | proved (shell `id_table.rs`, quictls `ids_on`) |
| 3. `answered_ok`: Version Negotiation and Stateless Reset | proved (`answers.rs`) |
| 4. `begun_ok`: a client's first Initial gets a connection or a Retry, or there is a reason not to | see the table's rows below (`begun.rs`, `unlucky.rs`) |
| 5. `all_opened`, `errors_seen`, `reset_seen` | open |
| 6. gate-walk-ends: the walk over a datagram's packets stops at the packet in error | open |

## How it goes to the lives

- A slot's life is `alive` for the master when the datagram comes (`answers::lemma_slot_alive`): it began before, and what ends it is a later event.
- The table leads an ID or a token only to a slot that has it, and what the slot's connection has is in its life's acts: the tokens in the frames it received, the IDs in `l.ids`.
- The slots taken, and the handshakes in progress, go one to one into the lives there (`begun::lemma_into`). A handshake the server counts is one whose client was sent no HANDSHAKE_DONE:
  quic's invariant has `log_done` for it (no HANDSHAKE_DONE in any datagram sent before the handshake was complete, RFC 9001 §4.1.2).
- A datagram dropped because the turn's draw held too few fresh IDs (`Unit::Dropped`) counts as a unit that draws, so an ID in the table was drawn in an earlier turn, or from the first pool of this one,
  and the master calls the draw `unlucky` for the same reason.

## The excuse `ends_in_given`

`received_ok` lets a server leave a datagram that ends in a reset token of a connection there, if something was sent to the ID that the token is for (`ends_in_token`, RFC 9000 §10.3.1). The table holds the token from the
moment the NEW_CONNECTION_ID frame came, so the server also leaves one whose ID was never used. `answered_ok` and `begun_ok` excuse that much more (`ends_in_given`; `critic::answers::lemma_token_is_given`). It goes when the
table takes a token only once its ID is used (row mm-client-reset, brief R9; a change in `on_reset_candidate` alone does not do it: the table still routes the datagram to the connection, and nothing answers it).

## Findings

| | | |
|---|---|---|
| MM-134 | too strict: a connection whose client's Finished came with bytes that end it at once (RFC 9001 §4.1.3) is closed with TLS complete and its handshake not. The server counts it as a handshake in progress, `received_ok` did not, so a server with 64 of those that refuses the next client was unlawful | `unfinished`: a connection counts until its client was sent HANDSHAKE_DONE. An open one that holds it back owes it (`Duty::Done`) |
| MM-135 | too weak: `first_view` did not say that the server was not asked to stop. A run whose first view is stopped, with no `Stop` in its history, met `run_ok` and refused every client | `!s.stop` in `first_view` |
