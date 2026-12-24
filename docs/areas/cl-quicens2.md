# cl-quicens2: what quic ensures, for the master theorem's open conjuncts

Each clause of `master::accounts` that waited for an ensures of quic: proved there, carried on to the server's own lives, and moved into `accounts_proved`.

| Piece | State |
|---|---|
| 1. `retry_first`, `ids_apart`: the client's first ID is routed to its connection until a Handshake packet is processed | proved |
| 2. D3: nothing polled from an Open connection has a CONNECTION_CLOSE; over the lives, after a close only that close (`close_last`, in `accounts_proved`) | proved |
| 3. `received_ok` (E4), rows `mm-rec-acts`, `gate-acks-full`, `gate-walk-ends` | open, below |
| 4. E5 (`gone_ok`): the idle and the closing deadline as functions of the logs | open |
| `tokens_ok`'s second half (two IDs, two tokens) goes (ruling); "no ID is given twice" (RFC 9000 §5.1) stands in its place | done |

## Piece 1

- quic: `cid_log::first_used`, no Handshake packet in the record of packet numbers, which outlives the keys. While it holds, `reset_inv` has the first ID among the routed ones.
- quictls: `taken_same` ties the record of an ended connection to its log one way: a number recorded is in the log. So `drawn::first_held`, read from the log alone, gives `first_used`.
- shell: `theorem::holds_id` is every ID a connection has, the first included, and `unissued` says that no connection has it. `ids_own` (no two have one) comes of the route table
  (`units_g::routes::lemma_ids_own`), and `firsts.rs` puts every ID that `in_use` or `names_first` counts among them.

## Decisions

- **The first ID goes when a Handshake packet is processed, not when the Initial keys do.** They were dropped together, by a close too: docs/rca/2026-12-24-first-id-given-up-early.md. quinn (0.11.9, `endpoint.rs`,
  `connection_ids_initial`) keeps it until the connection's state goes; quiche leaves routing to the application. Ours goes at the first Handshake packet, as the client then no longer uses it
  (RFC 9001 §4.9.1: it discards its Initial keys when it first sends one).
- **The full record of ranges** (`gate-acks-full`, not done): quinn (`MAX_ACK_BLOCKS` 64, `pop_min`) and quiche (`MAX_ACK_RANGES` 68, `pop_first`) forget the lowest range and take the packet; numbers left of a window of 128 or so are
  taken for duplicates. Neither refuses a fresh number to keep an unreported range, as ours does. Theirs is what §13.2.3 describes ("Maintaining a minimum packet number that increases as ranges are discarded is one way"), so ours is to change.
- ngtcp2's source was not at hand.
