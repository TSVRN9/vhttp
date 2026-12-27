# cl-recacts: what an ACK acknowledges and what is lost, of the acts (brief R1, row mm-rec-acts)

Branch `phase-cl-recacts`, on `phase-cl-recov2`. RFC 9002 of the whole lives of a run (`woven::whole`).

Every lemma below is at any view `k` of a run (`whole_of(run, units, k)`), of the slot `c` that leads the life, while the connection is
open. "One address" is `home_rtt::stayed`: every datagram of the life came from one address and none brought a PATH_RESPONSE.

| Of the acts | Proved for | Where (crates/shell/src) |
|---|---|---|
| `rtt` is the connection's round trip | one address | `home_rtt::lemma_home_rtt` |
| `pto_count` and `discarded` are the connection's | every open connection | `home_tally::lemma_home_tally` |
| `pto_at` is what recovery's state gives (`probe_at`), while no loss time is set | one address | `home_pto::lemma_seen_all`, then `lemma_pto_is` |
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
| `Counted` with `grow` | `grows_met`: acknowledged, and since it left the window or the burst limit once had no room for a full datagram | `home_full.rs`, `home_used.rs`, `flushed.rs` |
| `Pto` | `pto_due`: a probe time by the acts was past (clock below 2^62 us) | `home_fired.rs` |
| `Pto` | `probes_let`: §8.1 let something go to the client | `home_room.rs` |
| `Persist` | `lasts`: two packets show it (`persistent_loss`) | `home_lasting.rs`, quic `ld_persist.rs` |
| `Tick`, `Opened`, `Sent` | `settled` before it, unless the connection only closes from there | `home_end.rs` |

Open: lives of several paths; what the step that closed a connection did to its history; and the rows below.

## For R7

- `lemma_home_rtt` gives `kept_for` its round trip, and `home_pto::lemma_seen_all` followed by `lemma_pto_is` the probe timeout. (`lemma_home_pto`, those two calls
  in one lemma, was left out by the merge: nothing called it yet.)
- `lemma_home_tally` asks for nothing of the addresses: the backoff count and `discarded` are recovery's of every open connection.
- With a loss time set, `lemma_pto_is` gives only that a packet is in flight: the code's timer is the loss time then, and
  `pto_at` may still have a value once the overdue packet was evicted.

## For R10 and R11

- `Settle`: `lemma_home_settled` gives `settled` at the view where the server waits. `Persist`: `lasts`; that none came for the two before is row `mm-persist-anew`.
- `Counted` arm: `to_count` and `grows_met`, as the clause asks.
- `Pto` arm: `pto_due` and `probes_let`, as the clause asks.
- `Acked` arm: `all_verdicts`. `Lost` arm: the same, and `lost_ok` before the first PTO; after one, row `mm-evict-owed`.
- `opaque`: `all_settled` and `all_verdicts` want a `reveal` to speak of one act.

## How

The induction is `woven.rs`'s: acts are laid down one entry at a time, and after each the acts agree with the state of recovery at the
step reached. The facts it keeps, one file each: `ruling.rs` (what the last packet decided is said by acts),
`live_rx.rs` (a packet opened is of a space in use), `late.rs` (a loss that no packet decided was due), and
`decided.rs::agrees` (what was decided and not counted waits in recovery's queue). Of quic: `api_spec/ld_aloft.rs` (the bytes in flight are
those of the packets sent that the controller has not taken) and `ld_cwnd.rs` (what each step does to a window).

`grows_met` goes another way: the connection's mark (`app_limited`) is set right only as a poll sends nothing. `flushed::polls_end` says
that a run leaves no poll off, `quictls went::lemma_went_spent` that such a poll sets the mark (`rec_limited`), quic `ld_marks.rs` that the
mark goes up at no other step. So a slot has, between units, a moment with the window full and nothing sent since (`home_full::just_met`),
and in the midst of a poll one before which all that is acknowledged left (`met`).

## Where the connection is (row mm-path-act)

Of every life, whatever its addresses: after each unit that left slot `c` open, a 1-RTT packet that moves a connection (`pathed::follows`: the
newest, with a frame that is no probing one; RFC 9000 §9.3) moved this one, or the path table says why not and `Act::Path` stands right after the packet.

| Layer | What it says | Where |
|---|---|---|
| quic | one packet: the active path is the datagram's, or that one does not `reaches` (`path_followed`); then of a datagram (`rx_followed`) | api_spec/conn_paths.rs, followed.rs |
| quic | of a datagram's packets only the last may be a 1-RTT one (§12.2, `short_ends`) | api_spec/walk_gen.rs |
| quictls | the same of `receive` and `pump_backlog`, over the refeed (`came_along`) | followed.rs |
| shell | the act in the whole lives | pathed.rs, woven.rs |
| shell | `roads_told`, in `story::accounted_by`; what it refuses in critic/roads.rs | roads.rs |

Not proved: `path_ok` of the act. The row lists what is missing, each by itself. One needs a ruling: for a client with an empty Source
CID `path_ok` is false of today's server (dq-migrate-zero-cid), and `cid_reuse_ok` was ruled not to be weakened.

## What does not agree

No row is left with a history that shows a clause too strict (docs/areas/cl-stmt.md put right `mm-evict-probes`, `mm-active-path`, `mm-loss-frames`, `mm-persist-once`, `mm-pto-room` and `mm-burst-used`). Rows
`mm-dropped-act` and `mm-rec-paths` say what is missing (`mm-loss-sat`: docs/areas/cl-recacts2.md).

## Handed over

At c31ee21ca: quic, quictls and shell on 5 seeds (6.70M, 6.89M and 6.93M at most), their tests, and ct-check. mm-rec-acts stays open for what its row says.

At 631fa4617 (`Act::Path`): quic, quictls and shell on 5 seeds (6.84M, 6.71M and 6.50M at most), their tests, ct-check and the gates. Rows mm-path-act and mm-rec-acts stay open for what they say.
That a history meets the premise of the two lemmas in `critic/roads.rs` (`moving`) is not shown there.
