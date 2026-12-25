# cl-recacts: what an ACK acknowledges and what is lost, of the acts (brief R1, row mm-rec-acts)

Branch `phase-cl-recacts`, on `phase-cl-recov2`. RFC 9002 of the whole lives of a run (`woven::whole`).

Every lemma below is at any view `k` of a run (`whole_of(run, units, k)`), of the slot `c` that leads the life, while the connection is
open. "One address" is `home_rtt::stayed`: every datagram of the life came from one address and none brought a PATH_RESPONSE.

| Of the acts | Proved for | Where (crates/shell/src) |
|---|---|---|
| `rtt` is the connection's round trip | one address | `home_rtt::lemma_home_rtt` |
| `pto_count` and `discarded` are the connection's | every open connection | `home_tally::lemma_home_tally` |
| `pto_at` is what recovery's state gives (`probe_at`), while no loss time is set | one address, one ACK frame a packet (`singles`) | `home_pto::lemma_home_pto` |
| no packet is overdue (`lost_at`) while no loss time is set | the same | `home_wait.rs` |
| `settled` now, and before every `Tick`, `Opened` and `Sent` (`all_settled`) | one address | `settling::lemma_home_settled` |
| the packet of each `Acked` and `Lost` left, counts and was outstanding; the last packet opened acknowledged it iff the act is `Acked` (`all_verdicts`) | one address | the same |
| `lost_ok` of each `Lost` | one address, until the first PTO of the life | the same |
| `flight_bytes` is the connection's bytes in flight | one address | `home_load::lemma_home_load` |
| `cc` is the connection's window: `cwnd`, `ssthresh`, recovery start, bytes acknowledged, epoch (`same_window`) | one address | `home_cc::lemma_home_cc` |

In `accounts`, over the whole lives at the end of a run (`master::recovery_proved`, `home_end::lemma_recovery_proved`), for a client that
stayed at one address:

| Act | What is proved of it | Where |
|---|---|---|
| `Acked`, `Lost` | `ruled_right`: the last packet opened acknowledges it, or does not (`fated`) | `settling.rs`, `home_end.rs` |
| `Counted` | `to_count`: acknowledged or lost, and not yet taken by the controller | `settling.rs` |
| `Pto` | `pto_due`: a probe time by the acts was past (one ACK frame a packet, clock below 2^62 us) | `home_fired.rs` |
| `Pto` | `probes_let`: §8.1 let something go to the client | `home_room.rs` |
| `Persist` | `lasts`: two packets show it (`persistent_loss`) | `home_lasting.rs`, quic `ld_persist.rs` |
| `Tick`, `Opened`, `Sent` | `settled` before it, unless the connection only closes from there | `home_end.rs` |

Open: `grow` only if the window was used (`window_used`); lives of several paths; what the step that closed a connection did to its
history; the rows below.

## For R7

- `lemma_home_rtt` and `lemma_home_pto` give `kept_for` its round trip and the probe timeout.
- `lemma_home_tally` asks for nothing of the addresses: the backoff count and `discarded` are recovery's of every open connection.
- With a loss time set, `lemma_home_pto` gives only that a packet is in flight: the code's timer is the loss time then, and
  `pto_at` may still have a value once the overdue packet was evicted.

## For R10 and R11

- `Settle`: `lemma_home_settled` gives `settled` at the view where the server waits. `Persist`: `lasts`; `!persisted` is row `mm-persist-once`.
- `Pto` arm: `pto_due` and `probes_let`; `!shut_in` as it stands is row `mm-pto-room`.
- `Acked` arm: `all_verdicts`. `Lost` arm: the same, and `lost_ok` before the first PTO; after one, row `mm-evict-probes`.
- `opaque`: `all_settled` and `all_verdicts` want a `reveal` to speak of one act.

## How

The induction is `woven.rs`'s: acts are laid down one entry at a time, and after each the acts agree with the state of recovery at the
step reached. The facts it keeps, one file each: `ruling.rs` (what the last packet decided is said by acts),
`live_rx.rs` (a packet opened is of a space in use), `late.rs` (a loss that no packet decided was due), and
`judged.rs::agrees` (what was decided and not counted waits in recovery's queue). Of quic: `api_spec/ld_aloft.rs` (the bytes in flight are
those of the packets sent that the controller has not taken) and `ld_cwnd.rs` (what each step does to a window).

## What does not agree

Rows `mm-loss-frames`, `mm-active-path`, `mm-evict-probes`, `mm-persist-once` and `mm-pto-room` have histories that show a clause too strict, for cl-witness. Rows
`mm-dropped-act`, `mm-rec-paths` and `mm-loss-sat` say what is missing.
