# cl-quicens2: what quic ensures, for the master theorem's open conjuncts

Each clause of `master::accounts` that waited for an ensures of quic: proved there, carried on to the server's own lives, and moved into `accounts_proved`.

| Piece | State |
|---|---|
| 1. `retry_first`, `ids_apart`: the client's first ID is routed to its connection until a Handshake packet is processed | proved |
| 2. D3: nothing polled from an Open connection has a CONNECTION_CLOSE; over the lives, after a close only that close (`close_last`, in `accounts_proved`) | proved |
| 3a. Row `gate-acks-full`: why a full record refuses a number, in quic (`grew_by`, `lemma_held_why`) and in the statement (`passed_over`) | done; a number that joins runs is taken (cl-quicens3.md) |
| 3b. The rest of `received_ok` (E4), rows `mm-rec-acts`, `gate-walk-ends` | open, below |
| 4. E5 (`gone_ok`): the idle and the closing deadline as functions of the logs | open |
| `tokens_ok`'s second half (two IDs, two tokens) goes (ruling); "no ID is given twice" (RFC 9000 §5.1) stands in its place | done |

## Piece 1

- quic: `cid_log::first_used`, no Handshake packet in the record of packet numbers, which outlives the keys. While it holds, `reset_inv` has the first ID among the routed ones.
- quictls: `taken_same` ties the record of an ended connection to its log one way: a number recorded is in the log. So `drawn::first_held`, read from the log alone, gives `first_used`.
- shell: `theorem::holds_id` is every ID a connection has, the first included, and `unissued` says that no connection has it. `ids_own` (no two have one) comes of the route table
  (`units_g::routes::lemma_ids_own`), and `firsts.rs` puts every ID that `in_use` or `names_first` counts among them.
- cl-witness gave `retry_first` a second half, `retry_apart`: the ID a Retry gives names no connection. `retry_sent` says now that no connection has it (it is looked up in the table, `lemma_unrouted`), and
  `lifted::lemma_lift_apart_id` carries that to the lives. The packet's bytes give one ID (`lemma_retry_one`), given that an ID has at most 20 bytes (RFC 9000 §17.2), which `retry_apart` says now.

## Decisions

- **The first ID goes when a Handshake packet is processed, not when the Initial keys do.** They were dropped together, by a close too: docs/rca/2026-12-24-first-id-given-up-early.md. quinn (0.11.9, `endpoint.rs`,
  `connection_ids_initial`) keeps it until the connection's state goes; quiche leaves routing to the application. Ours goes at the first Handshake packet, as the client then no longer uses it
  (RFC 9001 §4.9.1: it discards its Initial keys when it first sends one).
- **The full record of ranges keeps its hold** (`ack_blocked`). quinn (0.11.9, `MAX_ACK_BLOCKS` 64, `pop_min`) and quiche (0.22, `MAX_ACK_RANGES` 68) drop the lowest range and take the packet, also when no ACK
  has told of that range yet: a packet processed is then never acknowledged, against §13.2.1 ("ack-eliciting packets MUST be acknowledged at least once"). Ours drops the packets that come until the ACK
  leaves, which is due at once (`ack_deadline`): each is as if lost on the way, and the client sends its content again. Either way the client retransmits; ours breaks no MUST. Once the ACK is out, the lowest
  range goes and the minimum rises, as §12.3 and §13.2.3 have it. An earlier note here had it that ours was to change; the MUST decided it.
- **The drop is said by its reason, not as a loss**: `full_record` names 32 runs opened, and the ack-eliciting packet of the lowest that no ACK frame sent has. It is read after the packets that came before in the
  same datagram too, as they can fill the record; only the record as it was when the packet's turn came counts (`in_order_at`, `lemma_filled_behind_drops_rejects`,
  `lemma_room_again_drops_rejects`), and the packet that waits is one whose ACK is still owed (not `forgotten`). `critic/acks.rs::lemma_acked_record_drops_rejects`
  refuses the drop once everything is acknowledged.
- ngtcp2's source was not at hand.

## Left

- **Row `gate-acks-full`, reopened by the review, closed by cl-quicens3**: the hold also dropped a number that would only lengthen a run or join two, and to take that one forgets nothing, so §13.2.1 is no reason for it.
- **3b, of the statement.** `forgotten` counts the runs of now, and our minimum does not fall again when runs above it join: a number below it that never came is then dropped, and `received_ok` refuses it, though §12.3 allows it.
  And `held_by` must say that no more runs lie above the number that waits, as `ack_awaited` does. Both done (cl-quicens3.md).
- **3b.** `grew_by` gives the reason of each refused number in terms of `seen`, `min_kept` and `unreported`, over one packet. To carry it on: `poll_transmit` must ensure what it leaves of the three (it does for
  `received_pns` alone, `v_pns_same`), and `all_heard` that `unreported` is what no ACK frame sent holds; then a log entry, or a clause beside `conn_took_logged`, for a packet that opened and was dropped, with the
  conjunct of `v_gate_spec` it failed. The other clauses of `received_ok` (a reset answered, a new connection, Version Negotiation) are proved over the run (taken.rs) and not lifted.
- **4.** `v_idle_term` and the closing deadline are closed specs of the connection. They must be folds of the two logs (`idle_at`, `end_at`) before `ends_ok`'s passed deadline is the acts'.

## Where it stopped (2026-12-24)

`scripts/prepush.sh -k quic quictls shell` on 7b0a7a728 is green but for the two digests of `scripts/rfc-quantity.sh`, which the merge updates; five seeds of each crate, highest 6,909,351 (`quictls` `tls_step`).
`scripts/verify.sh` and mutants were not run. Next: 3b.
