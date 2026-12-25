# cl-processed: when a packet of a datagram is processed

quic said what holds of the packets it takes, never that it takes one. Now it says exactly which it takes, and the server's account begins every
life with a packet its connection took or closed for. All of it is ghost: no proof found a packet wrongly dropped or taken.

| Piece | State | Where |
|---|---|---|
| 1. Of each packet of a datagram, up to one that ends the connection: it is taken, or the connection closed for it, exactly when the gate (`v_gate_spec`) passes it in the state the packets before it left. The same run of marks gives the log its entries: `conn_took_logged`, an ensures of `conn_step_on_datagram` | proved | `quic/conn/frame_stop.rs` (`gate_moves`, `packet_runs`, `conn_marked`), `took.rs`, `rx.rs`, `rfc_conn.rs` |
| 2. A new connection's gate passes the packet it was accepted for (`lemma_first_passes`), so its log begins with that packet (`first_entry`, in `born_logged` and `born_by`); every life is told whole, and its first act's packet names `l.odcid` (`begins`). `unheard`, `unheard_in` and `first_of` are gone | proved | `quic/api_spec/conn_paths.rs`, `pipe_step.rs`; `quictls/qsg/logrx.rs`; `shell/came.rs`, `exact.rs`, `outs.rs` |
| 3. Row `mm-rec-acts`: an `Ack` event only of a packet that `took` marks, and the steps of a life's recovery history matched with the ACK frames of its `Opened` acts | open | below |
| 4. A reason for each packet that opens and is dropped (the rest of `taken_rest` is proved, cl-parts.md) | open | below |

## Decisions

- **The gate is judged in the state between packets**, which no caller sees. `gate_moves` says how each thing the gate reads moves over one packet
  (packet numbers received, IDs of ours added and retired, keys discarded, path and responses owed), and `packet_runs` carries it, so the verdict is a fact
  of the run that `on_datagram` ensures, not of the code's variables. `gate_follows` (cl-closejoin's landing) stays beside it: what the gate says of the next packet of a
  long-header datagram, where `gate_moves` gives the state it is read from, for every kind.
- **One `took` for the marks, what they did and the log** (`conn_took_logged` stands inside the same `exists|took|`): with an `exists` of its own, the log could be of
  other packets than those that moved the connection. The states between packets are bound at both ends: `conn_counted` leaves the old connection's record of numbers, path table and gate verdicts, `packet_runs`
  moves them, and an open connection keeps what the last packet left (`gate_kept`). A path not known may be turned away only when the table has no room for it (`no_room`).
  The last three came with the landing (docs/rca/2026-12-23-free-witness-closes.md, 4 to 6; `lemma_datagram_no_room_rejects`, `lemma_datagram_moves_record_rejects`).
- **What the gate may drop, and the sentence that allows it** (`v_gate_spec`):

  | Conjunct | RFC |
  |---|---|
  | an Initial's datagram has 1200 bytes | 9000 §14.1 "MUST discard an Initial packet" |
  | the space's keys are not discarded | 9001 §4.9.1, §4.9.2 |
  | Initial and Handshake: from the handshake's address | 9000 §21.2 "endpoints can discard packets that are received on a different network path" |
  | an Initial has the client's first Source Connection ID | 9000 §7.2 "MUST be discarded" |
  | its Destination Connection ID is an active one of ours, or for an Initial the original one | 9000 §5.2 "inconsistent with the state of that connection", §5.1.1 |
  | 1-RTT: the handshake is complete | 9001 §5.7 |
  | its number was not received, nor lies below what the record keeps | 9000 §12.3 "MUST discard a newly unprotected packet unless it is certain" |
  | there is room to answer its PATH_CHALLENGEs | 9000 §21.9 "or by dropping packets" |
  | the ID is that of the datagram's first packet | 9000 §12.2 "SHOULD ignore any subsequent packets" |
  | the record is not full of ranges with its lowest unacknowledged | 9000 §13.2.1 "ack-eliciting packets MUST be acknowledged at least once" (cl-quicens2.md, Decisions) |
- **Marks in both directions.** A packet the gate passes and the log leaves out is refused, and so is one it drops and the log has
  (`lemma_datagram_hides_packet_rejects`, `lemma_datagram_hides_second_rejects`, `lemma_datagram_invents_packet_rejects`).
- **The first entry carries its kind and ID, not its offset**: that it is a packet of the datagram, and opens there, `acts_ok` has of every entry.
- **What quiche, quinn and ngtcp2 do was not looked up**: nothing here changes what the server does.

## Left

- **Piece 3.** quic: `rx_ev_recorded` lets an `Ack(i, j)` event come from any packet `i`; it must be one that `took` marks, inside the same `exists`. quictls: compose
  `all_heard` over the log's `Got` entries, as `recs_on` does. shell: with `recovered` and `conns_told`, match each `Named`, `Acked` and `Sample` step with an `Opened` act's ACK frame, both ways.
- **Piece 4.** The three clauses of `taken_rest` are proved (cl-parts.md). The reason of a drop is now in reach: a packet that `took` does not mark, before one that ends
  the connection, is one the gate refused, so a clause of the account can name which conjunct of `gate_spec` it failed (RFC 9000 §5.2, §12.2, §13.1).
  Until then a packet dropped as a duplicate (`is_duplicate_spec`) is in no log, and nothing over the run says that it was one (rows E4 and D2 of docs/master-theorem.md):
  the clause must read the space's record at the drop, and say of an entry left out that its number was received before, or lies below what the record still holds.
- **Row `gate-walk-ends`** (docs/carryovers.tsv): what the walk over a datagram's packets leaves unsaid.
- **Between datagrams the record of received numbers is free**: `conn_step_poll_transmit` says nothing of it, so over the run the duplicate conjunct reads a record that
  is not yet tied to the packets received (piece 4).
- Not done here because each is about as much work again as pieces 1 and 2: three crates' contracts for 3, and a new entry kind in the log for 4.
