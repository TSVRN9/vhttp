# cl-causes: every close has its RFC cause (D1, D2)

Branch `phase-cl-causes`. The clauses are `master::closes_known` and `master::errors_end`.

| Row | State | Where |
|---|---|---|
| mm-close-hsdone | done | quic `h3s_start_ok`: the start gate closes with 1-RTT live. quictls `qs_credit::app_done`, in the glue's invariant `qsg_done_ok`: an application close with 1-RTT live is of a connection whose TLS was complete; `few_told` says it of the log. shell `lemma_few_judged` |
