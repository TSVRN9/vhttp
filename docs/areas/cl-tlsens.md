# cl-tlsens: TLS, the keys and HTTP/3's state, of the server's own lives

What quictls ensures at each step, carried to the lives (`story::accounted_by`). Ghost code only.

| Clause | State | Where |
|---|---|---|
| **C2** TLS's run is RFC 8446's server on what the life read | proved | quictls `ran_ok` in `accepted_ok`, `receive_step`, `pump_step`; shell `ran.rs` (`tls_at`), in `conn_told` |
| **B2** a datagram sent is `wire` of its act under `keys_of` | open | |
| **B4** we update our keys only when `gen_ok` allows it | open | |
| **D1, D2** a close has its reason, a violation closes | open | |
| **E2** a request that is here is answered | open | |
| **E6** `moves` | open | |

## Decisions

- **C2 rides on the log's own equation.** `slot_told` has `ran_ok(q.log, q.tls)` beside `told_by`, and `tls_fold` reads nothing that `norm` drops, so `master::tls` of the acts is the
  connection's TLS (`lemma_tls_at`) with no new induction. The three steps that call TLS ensure it; every other step keeps `tls` and `log` whole (`rx_same`).
  It is in the steps and not in `lemma_wf`'s `qs_inv`: `qs_inv` holds of the slots of a view, and the run's induction reads the steps.
- **`tls_at` is said of the same acts as `told_by`** (one `n` in `conn_told`): the state at view `k` is that of the acts whose entries the log had at view `k`, not of some prefix.

## Left

- `life_ok` has no clause named C2: `master::tls` is what its other clauses read (`hs_complete`, `keys_of`, `tls_messages`, `broken`). They can now be read off the connection's own TLS.
