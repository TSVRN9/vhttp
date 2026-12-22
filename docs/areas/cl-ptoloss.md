# Transport: loss, congestion, timers, paths, admission (cl-ptoloss)

Scope: RFC 9002 and RFC 9000's rules on loss, congestion, timers, paths and admission, in `crates/quic` and up through
`quictls` and the shell. Rows are ids of docs/carryovers.tsv.

Rule for every item: what the RFC states over all packet number spaces, all paths or a whole connection is stated here over
the same thing, not per space or per step (docs/rca/2026-12-22-pto-beside-loss-time.md, class C20).

| # | Rows | What closes it | State |
|---|---|---|---|
| 1 | dq-pto-over-loss | One timer per connection (RFC 9002 A.8, A.9), stated from the RFC in `api/ld_timer.rs` | offered, 8034dedb |
| 2 | dq-handshake-done | `owed_clear`, `done_sent`, `done_kept` in the API's step relations | offered, c56e1e52 |
| 3 | dq-crypto-level | A ghost of the bytes TLS wrote per level, and an invariant over every datagram sent: each CRYPTO frame is its own level's bytes at its offset; the first Handshake packet ends Initial; quictls' call log orders new data by level | reviewed, merging into batch 15 |
| 4 | dq-aead-limit-hs | Below 1-RTT the packet number is the count of packets sealed: those spaces end at 2^23, by the path that ends a space at 2^62 | reviewed, merging into batch 15 |
| 2b | dq-handshake-done, review | The state after a report is `done_report` of the record reported; Acked only with an acknowledged record that carried the frame (`acked_done`); a datagram or a timeout keeps it | done |
| 4b | dq-pto-no-room (from cl-duvetquic) | §6.2.2.1 per space: no PTO of a space whose smallest probe does not fit the unvalidated path's budget | done |
| 5 | ptol-pc-spaces | Persistent congestion (§7.6.2) over all spaces: `pc_floor` | done |
| 6 | owed-app-limited | `poll_transmit` marks the active path when it stops with room (§7.8): `conn_limited`, both ways | done |
| 7 | sc-cf-path-evict, aud-s6 | Built on phase-cl-evictwire | waits for the merge |
| 8 | bind-retry, dq-retry-token | Built on phase-cl-retrywire, on top of 7 | waits for the merge |
| 9 | bind-maxconns, cat-C10 | Admission: tables grow only on a gated packet | |
| 10 | sc-cf-stateless-reset | A reset builder with §10.3.3's size and token ensures, on the no-connection path | |
| 11 | req-12 | Its transport rows (§5.1.1 routing, §14) | |

dq-df is closed on phase-cl-duvetquic.

## Choices

- 1: one timer, not three with a filter. A.8 picks one deadline over all spaces, so the state holds one and the spec reads
  like the appendix.
- 2: an owed frame can count as sent only when the datagram carries it. A clause on `poll_transmit`'s `None` alone would
  accept code that clears the flag and sends nothing.
- 3: the bytes written are a ghost only `crypto_write` moves, so every other op's frame keeps them, and the claim is an
  invariant over the log of all datagrams sent. New data's level is TLS's choice, so it is stated where TLS's
  events are (`theorem_new_data_level`) and over the glue's whole call log (`qsg_new_data_ok`). It is about the whole connection with no induction left to the reader.
- 4: no proof from the handshake deadline and the congestion window. ACK-only packets are outside the window and answer the
  peer's packets, and nothing bounds how many arrive in 10 s: 2^23 is under a million a second. No new counter either: a
  space numbers from 0 without a gap and Initial and Handshake have one key each, so the packet number is the count.
- 5: the floor is when the latest ACK of another space came, not when the packet it acknowledged was sent. An acknowledged
  ACK-only packet keeps no record here, so its sent time is not known, and the receipt time covers it. It is O(1) and can only
  leave persistent congestion undeclared: a run that began before that ACK came counts only from the ACK on.
- 6: the mark is set where a poll ends, not at an ACK: only the poll knows that nothing more goes out. The burst limit is this
  server's pacing, so a poll it stops is not limited by the application. A block by §8.1 or by flow control counts as
  underutilized, as §7.8 has it. A fresh path starts marked, since nothing is in flight on it.
