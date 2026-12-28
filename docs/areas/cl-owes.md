# cl-owes: the server does what it owes (E1, E3 and E7 of the master theorem)

**What is proved**: at every view between two turns no connection holds output it may send, and every wait ends by every deadline of every connection. It is `settled::settled`
(crates/shell/src/settled.rs), a conjunct of `host::turns_of`, so of what `run_host` says of the whole life of the process (`served`). The views and the turns are those of the run that explains the history
(`woven`), not of some run.
**What is not**: the same over the lives (`master::asleep_ok`). Row `owes-lift` says what it needs.

## Kind by kind (E1, E7)

`owes_none(q)`: what a `poll_transmit` that returned no datagram leaves, at every view (`flushed`). "Fits" is each clause's own word for what may hold it back.

| Owed (`Duty`) | Clause of quic | What may hold it back |
|---|---|---|
| probe | `v_probes_out` | §8.1's budget, no packet number left, a path that failed its 1200 bytes, no 1200 for an Initial |
| STREAM bytes, lost ranges, a lone FIN | `v_streams_out`: `Streams::tx_clear` | `v_stream_fits`: as above, the window, the burst limit, a record slot; and for new bytes the client's credit and row `mm-stream-held` |
| RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS | the same | `v_stream_fits` |
| HANDSHAKE_DONE | `v_streams_out`: `v_owed_clear` | the same |
| NEW_CONNECTION_ID, RETIRE_CONNECTION_ID | `v_owed_clear`: `cids_clear`: none left in the queue. Each ID issued or retired is in the queue or in a datagram sent (`new_ids_owed`, `rets_tied`), and queued again when lost (`ids_report`); inside a poll too: an ID counted as sent is carried by a packet in flight or was acknowledged (`held`, in `conn_inv`; critic `lemma_unsent_rejects`) | the same, and the handshake not complete |
| CRYPTO | `v_crypto_out` | `v_crypto_fits` |
| PATH_CHALLENGE, PATH_RESPONSE | `v_paths_out` | `v_path_fits` |
| CONNECTION_CLOSE | `v_close_out`; one that has sent none owes one (`closes_ok`) | §8.1's budget; for a second one also the closing state's (`Lifecycle`) and `CLOSES_MAX` |
| ACK | by time: `v_acks_later`, `v_ack_term`, and `answers`: by when the packet came (`acks_tied`) | `v_ack_fits`: §8.1's budget, a failed path |

What a retirement names: a RETIRE_CONNECTION_ID is for no ID that is active, and its packet goes to one that is (RFC 9000 §19.16; `may_retire`, `retires_other`). It rests on a new fact of `PeerCids::wf` (`ev_past`): an ID
whose retirement waits is gone.

## Deadline by deadline (E3)

`wakes(q, a)`: the wait `a` ends by each, by itself: the idle timeout, the handshake's end, each space's acknowledgement and loss detection timer, the end of closing or draining, each path validation's end, the previous keys'. A
wait that could block began with no acknowledgement due at the server's clock (`v_acks_later`).

| `due_at` of the master statement | Covered by |
|---|---|
| `end_at` | `lc.deadline_spec` |
| `pto_at`, `lost_at` | `v_rs_term` (`ld_term`: a loss time first, RFC 9002 §6.2.1) |
| an acknowledgement within `max_ack_delay` | `v_ack_term`; counted from the packet's own time, `answers` |
| `idle_at` | `v_idle_term` |

## Found in `master.rs`

- **MM-100, fixed**: `due_at` asked for an acknowledgement though §8.1's limit leaves no room for it. `ack_room`: an ACK of the runs of numbers opened does not fit; docs/rca/2026-12-24-ack-past-amplification.md.
- **MM-101, fixed** (docs/areas/cl-owes3.md): `Duty::Stream` wanted every byte the credit lets go at once; ours holds new bytes back while four short pieces are unacknowledged.
- **MM-102, fixed** (docs/areas/cl-owes3.md): `may_go` did not know a full record table or a path that failed its 1200 bytes.

## Found in quic's spec

- Nothing said that a packet received makes the ACK debt (dq-ack-due, found by the review of cl-duvetjoin). The spec's own
  satisfiability witness, `sat_ConnApi_open`, took a STREAM frame as eliciting no ACK, and met every relation. Now
  `gate_moves` says it (`RecvPns::noted`), the witness owes its ACK, and its timer is that ACK's.
- `conn_step_poll_transmit` let a call that sends nothing forget the debt. It keeps the receive state now.
- The code did both right already: no `ensures` had to change below `on_datagram` and `poll_transmit` but to say it.

## Decisions

- **The statement goes into `turns_of`**, not beside it: `run_host`'s ensures then has it, with no `requires` anywhere and no exec code changed.
- **No time is named free.** `flushed` gives a poll at some earlier clock; "no ACK due then" would be about a time the reader cannot place. So `settled` says of ACKs only what holds at the wait: the deadline itself (`wakes`), and none due
  at the clock of the view the turn began from.
- **`cids_clear` is one opaque fact.** Two inline conjuncts in `owed_clear` put `add_spaces_b` at 150% of the cap; opaque, 40% (dev, seed 0).
- **The lift stops here**, looked at again in cl-owes2: each duty needs two or more of what row `owes-lift` lists, all of it work in progress of recov2, tlsens3 and quicens2. A clause over the lives with
  the missing parts as its premise would say less than its name, so none is in `accounts_proved`.

## cl-owes2: what is owed, tied to what was received and sent

- **ACKs** (quic `api_spec/owed.rs`): `acks_tied` over `rx_log` and `out_log`, an invariant.
- **Connection IDs** (quic `rfc_cids.rs`, `conn/stream_count.rs`, `rfc_conn.rs`): `rets_tied`, `new_ids_owed`, `ids_report`.
- **Closes**: a poll sends the close owed (`closes_ok`, `v_close_out`), and at most `CLOSES_MAX` go.
- **The log names only what was sent** (`tx_sealed`; shell: every datagram sent is its packets sealed): docs/rca/2026-12-24-logged-not-sent.md.

## Needs of others

- recov2: `flight_bytes`, `cc`, `rtt`, `pto_at` and `lost_at` of the acts are the connection's; `mm-held-records`.
- tlsens3: a connection not Open has its reason in the acts. quicens2: `idle_at` and `end_at` as `v_idle_term` and `lc.deadline_spec`.

## Next

- Row `owes-lift`, once those land: start with `Duty::Wake` of an acknowledgement, whose run half is `settled::answers`.
