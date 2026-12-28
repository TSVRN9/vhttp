# cl-holerec (WIP, stopped at the usage limit): recovery and waiting clauses of the master statement

No item has passed quick.sh or five seeds on the joined branch. Nothing here is ready to merge.

On phase-cl-holerec: item 6 (probe allowance ends at an ACK, MM-198) with critic::probe_spent and its RCA. Its
`master::waiting` clashed with `server::waiting` and `quic::api_spec::ld_fold::waiting`; renamed `probes_waiting`,
not compiled since (dev.sh cuts modules and does not see such a clash).

Elsewhere, each as the worker left it (the snap branch has also what was uncommitted):

| items | branch | stands |
|---|---|---|
| 1, 2 persistent congestion at the Lost acts; "lost together" | wip/holerec-pc, wip/holerec-snap-pc | most of quic proved; quictls and shell left |
| 3, 5 `on_way` after a late ACK; `unfunded` | wip/holerec-onway, wip/holerec-snap-onway | written with rows MM-200, MM-201 and RCA; users not all verified, variants of a dear lemma were being compared |
| 4, 7 `due_at` of a failed validation; `given_up` | wip/holerec-due, wip/holerec-snap-due | written with critic::failing, RCA, rows; over-cap lemmas being split (`get::lost` `lemma_due` last) |
| 8 open rows (pacing and burst; 6.2.4 marking lost) | unknown: check the probes commits and snapshot | |

Next step: compile and verify shell on this branch (`quick.sh shell`), then join due, onway, pc in that order, verifying
each; merge origin/phase-cl-holesends (commit 51e99c2a7: `burst(h, cfg, l, a)` still reads `probes`); seeds 0-4 of the
modules changed; cheap gates and cargo test; `rfc-quantity` needs `main` fetched.
