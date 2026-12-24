# cl-recov: recovery, paths and credit, of the server's own lives

Rows B6 to B10, D4 and D5 of [the master theorem](../master-theorem.md). quic proves each of them over a connection's own logs
(`credit_ok`, `path_life`, `recovery_life`, `conn_acks_told`); here they are said of the acts of a life. All of it is ghost.

## State

| Row | Clause | State |
|---|---|---|
| B9 | `credit_kept` | proved of the lives (`credit.rs`) |
| B10 | `causes_kept`: ACK, RETIRE_CONNECTION_ID | proved of the lives (`causes.rs`), but for a 1-RTT ACK's delay |
| B10 | `ids_numbered`: NEW_CONNECTION_ID's numbers | proved of the lives (`id_nums.rs`) |
| B10 | the other arms of `frame_ok` | open |
| B6 | `bytes_from`, `bytes_to`, `validated` | open, below |
| B7, B8 | the `Acked`, `Counted`, `Lost`, `Persist` acts | open: no life has them |
| D4, D5 | `spent`; the client's Stateless Reset | open |

## How a clause is lifted

- quic says it of a connection's own logs; quictls says it over its log (`TlsCall::Got`) and ensures it in `transmit_step`, after every transmit. The packets of
  `rx_log` are those of the log's `Got` entries, in order, open or not (`taken_same`).
- The shell carries it over the run as `numbers.rs` carries B3: a life received what the log took (`told_by`) and sent what the connection logged (`logs_ok`).
  Only a transmit sends, and it receives nothing, so what holds of all the acts after it holds of the acts before each of its datagrams (`credit::lemma_sends_tail`).
- `credit::step_of` is what the run says of one unit, for any such induction; `causes::lemma_transmit_acts` what a transmit does to the lives.
- The clause is taken out of `frame_ok` by name; `life_ok` still has it (`critic/credit.rs`, `causes.rs`, `id_nums.rs` show it), and refuses the entry left out.

## What the open ones need

- **A 1-RTT ACK's delay.** quictls's log does not say when a packet was processed. quic's `rx_log` does (`RxPkt::now`), and `delay_from` rests on it. Needs `rx_log[j].now` to be
  `time_of` at the act that opened packet `j`: a clause of `receive_step` (new entries carry the call's clamped clock) and of `told_by`.
- **B6.** A path's history (`AmpEv`) is moved by `paths_heard` and `paths_sent` alone, both in quic's steps. Needs an invariant of the shell: for each address, the `Recv` and `Sent` sums of the
  paths with that address are at most `bytes_from` and exactly `bytes_to` of its life. No path is ever evicted today (`Paths::evict_for_new` has no caller), so no life has a `Dropped` act, and rightly.
  To settle first: quic validates the handshake's path when a Handshake packet is processed; `validated` asks that the packet came from that same address. Show that no other path can bring one.
- **B7, B8.** The acts are the steps of the recovery history (`ld.steps`, `acts_rec` in recs.rs). `raw` drops acts that no log has, so new kinds of act cost `heard.rs` one arm each.
- **D4.** `pn_inv` bounds each number and `hs_sealed_ok` each key; `spent` counts packets and needs `gens`, which a `Sent` act has not (B2).

## Needs of other areas

- `gens` of a `Sent` act (B2, tlsens2), for D4.
