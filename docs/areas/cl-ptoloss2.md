# Transport over the whole run: loss, congestion, timers, paths, admission (cl-ptoloss2)

Scope: RFC 9002 and RFC 9000's rules on loss, congestion, timers, paths and admission, in `crates/quic` and up through
`quictls` and the shell. It follows docs/areas/cl-ptoloss.md, whose choices stand. Rows are ids of docs/carryovers.tsv;
clauses are docs/master-theorem.md's.

Rule for every item: what the RFC states over all packet number spaces, all paths or a whole connection is a theorem over a
run here, not a fact about one step.

| # | Rows and clauses | What closes it | State |
|---|---|---|---|
| 1 | B7, B8 (base) | `RecSpaces` keeps every step loss recovery took (`api_spec/ld_run.rs`); each is one RFC 9002 allows from the state before | done |
| 2 | dq-pto-step | The run in the connection's view (`SpecConn::ld`, `conn_ld_ok` in `conn_inv`); `on_timeout` names the steps it may take (`conn_ld_timed`) | done |
| 3 | B7, B8, dq-cc-step, dq-loss-ties | Theorems over the run: a number is sent once and its fate detected once (`ld_thm.rs`); nothing beyond the window but a probe a PTO owes; the window, the RTT estimate and the backoff are the RFC's folds, and each packet detected counts once, in order (`ld_fold.rs`) | done |
| 3b | B7, B8 | The steps tied to the wire: a poll's datagram is its `Sent` steps (`ld_sent.rs`); a datagram's steps are its ACK frames', and those a frame obliges are taken (`ld_heard.rs`) | done |
| 4 | B6, B10's paths, E7's challenge | The same for the paths: every datagram sent within three times the bytes received until the address is validated; each challenge drawn, each response echoed (`path_run.rs`, `path_heard.rs`) | done in quic |
| 5 | E1's quic half, E7's probe | `poll_transmit` returned `None`: nothing the RFC obliges us to send can go | |
| 6 | C3 | `log_crypto` lifted to the shell's run | |
| 7a | B6 to B8 at the top | The histories, their validity and the clock (never past the call's time) through every call of `quictls` (`qsg/recs.rs`) | done |
| 7b | B6 to B8 at the top | For every life of the shell's run a recovery history whose sends are the life's packets in flight, in order, beside `wrote.rs` (`recs.rs`'s `acts_rec`, in `lives_told`); an open connection's own is its life's (`conn_told`). Its acknowledgments are not matched with the acts received (`mm-rec-acts`) | done |
| 7c | B6 to B8 at the top | The statement's changes (below) | done |
| 7d | B6 to B8 at the top | The recovery acts of each unit, made from its steps (7b), and `act_ok`'s claims for them; needs the lives' Opened acts | next |
| 8 | sc-cf-stateless-reset | The server answers a short header no connection owns with a Stateless Reset (`rfc_reset_answer`); the token is HMAC of the connection ID under one static key (§10.3.2) | done; open: sc-reset-restart, sc-reset-cid-reuse, sc-reset-foreign-id |
| 9 | bind-maxconns, cat-C10 | Tables grow only on a gated packet; the closes of §5.2.2 and §8.1.2 | |
| 10 | req-12 | Its transport rows (§5.1.1 routing, §14) | |

## Choices

- 1: the history is a ghost of the recovery, not a list built where the shell sees the calls. Every caller then has it with no
  proof of its own, and a new op that moves the recovery cannot leave it out: `wf` would not hold. It costs nothing at run time.
- 1: each step carries the RFC's guard in the step relation (`ld_step`), so a theorem over the run is one induction.
- 2: `on_timeout` says which steps the timer causes (`caused`), not only what the state is after. The state after a loss and
  after an acknowledgment can be equal; the step cannot.
- 2: loss is judged with the active path's time threshold for every packet of a space, as the code does (one RTT estimate
  per path, one `loss_time` per space). RFC 9002 §6.1.2 leaves the threshold to the sender above the granularity.
- 3: a packet is declared for the window when the pump takes it, not when it is detected. While a lost one waits nothing goes out
  but an owed probe (`cwnd_gate`): until it is declared the window it leaves is not known. The recovery period starts at the
  declaration.

- 8: tokens are a MAC of the connection ID, not draws, so a server that kept nothing of a connection can reset it. The master
  statement says so: `tokens_ok` and `fresh_ok` ask for the key's token, and `stateless_reset` is the third datagram a server
  sends without a connection. Only the connection IDs are draws.

## Choices in the master statement (7c)

- Detection and accounting are two acts. `Acked` and `Lost` are what a packet's ACK frames decide (`fate`: RFC 9002 A.7, frame by
  frame), or the timer; `Counted` is the controller taking the packet. A packet is in flight until it is counted, which holds the
  window back at least as long as B.2 does, and nothing but a probe goes out while a loss is not counted (`losses_counted`).
- `fate` leaves no choice to the witness: an ACK's effects are computed from the history, and `settled` has them done before
  the next packet, clock read or send.
- Only packets in flight are tracked (RFC 9002 A.1), so an ACK of an ACK-only packet does nothing.
- The time threshold is the estimate of the path the connection is on, for every packet of a space, as each ACK frame's own
  sample leaves it. The timer is the one set when an ACK was last news in the space (`loss_wait`).
- `Dropped`: a path never validated may be forgotten when the table is full. Its window, estimate and challenge start again.
- An ACK-only datagram acknowledges something new (mastercheck's MM-78), and the window counts the packets in flight, not the
  datagram.
- `lost_ok`'s third ground is RFC 9002 §6.2.4: a packet may be marked lost while a probe is owed (part of MM-69).
