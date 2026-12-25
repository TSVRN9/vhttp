# cl-recacts: what an ACK acknowledges and what is lost, of the acts (brief R1, row mm-rec-acts)

Branch `phase-cl-recacts`, on `phase-cl-recov2`. RFC 9002 of the whole lives of a run (`woven::whole`).

| Step | State | Where |
|---|---|---|
| `rtt` of the acts is the connection's | proved, one address | shell `home_rtt.rs`, `lemma_home_rtt` |
| `pto_count` of the acts is the connection's; so are the spaces discarded | proved, every open connection | shell `tally.rs`, `home_tally.rs`, `lemma_home_tally` |
| `pto_at` of the acts is what recovery's state gives (`probe_at`), while no loss time is set | proved, one address, one ACK frame a packet | shell `home_pto.rs`, `lemma_home_pto` |
| no packet is overdue (`lost_at`) while no loss time is set | proved, the same | shell `home_wait.rs`, `lemma_none_lost` |
| the arms `Acked`, `Lost`, `Pto` of `act_ok` | open | next |
| `settled`, `flight_bytes`, `cc`, persistent congestion | open | next |

## For R7

- `lemma_home_rtt` and `lemma_home_pto` (at any view `k`, of the slot `c` that leads the life) give `kept_for` its round trip and the probe
  timeout. Both ask `stayed` (every datagram from one address, no PATH_RESPONSE opened); the second also `singles`.
- `lemma_home_tally` asks neither: the backoff count and `discarded` are recovery's of every open connection.
- With a loss time set, `lemma_home_pto` gives only that a packet is in flight: the code's timer is the loss time then, and
  `pto_at` may still have a value once the overdue packet was evicted.

## What does not agree

Rows `mm-loss-frames` and `mm-active-path` have histories that show a clause too strict, for cl-witness. Rows `mm-dropped-act`,
`mm-rec-paths` and `mm-loss-sat` say what is missing.
