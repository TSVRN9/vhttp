# cl-recov: recovery, paths and credit, of the server's own lives

Rows B6 to B10, D4 and D5 of [the master theorem](../master-theorem.md). quic proves each of them over a connection's own logs
(`credit_ok`, `path_life`, `recovery_life`, `conn_acks_told`); here they are said of the acts of a life. All of it is ghost.

## Order

1. **B9, credit.** In work.
2. **B6**, `bytes_from`, `bytes_to`, `validated`.
3. **B10**, each frame's cause.
4. **B7, B8**, the `Acked`, `Counted`, `Lost` and `Persist` acts, which no life has yet.
5. **D4** (`spent`), **D5** (the client's Stateless Reset).

## B9: how

- quic's `credit_ok` is over `rx_log` and `out_log`; the shell sees quictls's log (`TlsCall::Got`). So the packets of `rx_log` are those of the log's
  `Got` entries, in order, open or not: an invariant of quictls beside `taken_same`.
- `transmit_step` ensures that all sent so far is within the credit of the packets the log took so far, under the client's transport parameters as TLS's run
  over the same log gives them. That is said after every transmit, so of every datagram when it was sent; no count of datagrams is needed.
- The shell carries it over the run as `numbers.rs` carries B3: a life's received frames are its log's, its sent frames its connection's.
- The clause is taken out of `frame_ok` by name, for each prefix of a life that ends in a `Sent` act, and joins `accounts_proved`; `life_ok` still has it.

## Needs of other areas

None yet.
