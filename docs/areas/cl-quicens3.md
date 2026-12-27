# cl-quicens3: why a packet was dropped, and what is left of E4 and E5

| Piece | State |
|---|---|
| 1. quic: a packet number is refused only for what the two logs say (`refusals.rs`, `refused_for`), in the invariant (`rec_tied` in `conn_tied`) | proved |
| 2. quic, quictls, shell: every packet of a datagram that opened and was dropped has its reason, over the run | proved (`lemma_receive_drops`, `taken::drops_known`) |
| 3. `received_ok` against the RFC: four findings, MM-134 to MM-137 | fixed (docs/rca/2026-12-24-lawful-drops-refused.md) |
| 3b. Row gate-acks-full: a held record takes a number that lengthens a run or joins two; the number that waits lies below no 32 runs (`held_by`, `ack_runs::lemma_few_above`) | proved, closed |
| 4. `received_ok` over the lives, in `accounts_proved` | open: rows cl-quicens2, e4-end-wide and e4-gen-tried (docs/areas/cl-received.md) |
| 5. E5: the idle and the closing deadline as folds | open: row e5-deadlines |

## Piece 2

- `dropped_for` (quic) lists the reasons: the packet is not the connection's (`not_ours`: ID, address, keys, size); its path has no room; the connection ended before it; more PATH_CHALLENGEs than are kept; or its number
  was refused (`refused_for`): it was processed before, it is below a minimum that rose over 32 runs, or a full record's lowest run waits for its ACK and the number would begin a run. All of it is read off the connection as the datagram
  found it, its two logs, and the packets before it in the datagram.
- quictls `drops_by`: the packets that open are the walk's own list (`opened_by`, a function of the state and the datagram, so none can be left out), and those processed are the next in the final log.
- shell: `taken::took` has it of every datagram for an existing connection, and so has `datagrams_ok`, which `host::served_by` states of the program.
- Not said: the second pass over the datagram that completed the handshake (1-RTT packets, `refeed_kp`), the stash's, and the datagram a connection begins with (`accepted_ok`).

## What is left of `received_ok`

- **`all_opened`, `errors_seen`.** An address slot is now taken only with a path of quic's (cl-slotfix); that a packet opened from it, over a run, is row cl-path-opened. After that, from `drops_known`: `not_ours` to `passed_over`
  and `addressed`, `refused_for` to `full_record` and `forgotten` (both are over the packets processed and the ACKs sent, which the lives have: `acts_heard`), `no_room` to `takes_from`, the connection's path of the
  handshake to `current_path`; and that `opened_by` is every packet that opens, which it was not while the walk ended early (mended, cl-recvfix).
- **Version Negotiation, Stateless Reset, a new connection.** `took` has them by the table's route. The step to the lives fails at one fact: a datagram routed to `Reset(c)` ends in a token that the client gave with an ID we
  have used (`ends_in_token`). Row e4-token-table, closed since.
- With cl-witness2 merged, `addressed` has part of `misplaced` (another ID than the datagram's first; an ID not in use). Both stand: `misplaced` also has the keys that went.

## E5

`v_idle_term` is `idle.last` and the larger of the idle timeout and three PTOs. `idle.last` could be a fold; three things are missing, and they are not small, so the piece was left whole:

- `SpecOutDatagram` has no time, so no fold of `out_log` says when an ack-eliciting packet left. The run has it (`Unit::Transmit { now }`), so either the log gets the time or the fold is made over the units.
- `idle_at` and `end_at` take three PTOs of the acts' own round-trip samples (`kept_for`). That these are the connection's is row mm-rec-acts.
- timers.rs and tx_commit.rs, where the clock moves, are phase-cl-owes2b's until it lands.

## To look at

- Not confirmed: `in_order_at`, which `full_record` asks for in `passed_over`, has no packet in front opened after the drop. The second pass over the datagram that completed the handshake opens a 1-RTT packet that may stand
  in front of one the first pass dropped. If a full record can meet that, the clause refuses a lawful drop. Settled: it cannot, a 1-RTT packet is the last of its datagram (row mm-second-pass, `shell::second_pass`).
