# Joining the transport's histories with the master theorem (cl-ptojoin)

One branch out of integration (e952bbfa: the master theorem's proof over the run, quic's split modules) and phase-cl-ptoloss2 (04548d8c:
RFC 9002 and path histories, Stateless Resets, the recovery part of the statement). docs/areas/cl-ptoloss2.md and cl-theorem.md hold.

| # | What | State |
|---|---|---|
| 1 | Both sides' clauses in integration's modules | done; what replaces a clause that is not there word for word is in the last commit's body |
| 2 | `mm-left-path` (RFC 9000 §9.3.3) | code fixed, owed and sent proved in quic; the duty over the shell's lives open (docs/carryovers.tsv) |
| 3 | The critic over the joined statement | done |
| 4 | The run theorems hold of every connection (`theorem_conn_life`) | done |
| 5 | The lives' `Acked`, `Counted`, `Lost`, `Persist` acts made from the recovery histories (ptoloss2's 7d), the paths' alike | not here; the next piece |

## Choices

- A reset token is the MAC of its connection ID under one static key (ptoloss2), so a draw is 8 bytes and `issued.rs` claims IDs, not
  tokens; integration's claim for tokens (`tokens.rs`) goes, since a token is a function of the ID and `lemma_keyed` says which.
- The challenge to the path left is made at the end of the datagram, not where a packet moves the path: one datagram can move it
  several times, and only the first and last active path matter. No debt over turns: a path's `owed` flag stays until a poll sends it. ngtcp2 and quinn
  challenge at the move; quinn not when the path left was itself unvalidated, which the RFC does not excuse.
- The theorems over a history (`ld_thm`, `ld_fold`, `ld_heard`, `path_run`) are applied once, to any view `conn_inv` holds of. That one is listed as a
  theorem for review; before, none was called and nothing said that they speak of the server's connections.
- `lemma_probes_out_nonvacuous`'s view is the end of a trace `ConnApi` allows (`conn_sat_open`), so the Open witness is held by a listed
  witness and not by an exec fn that does not ship.
