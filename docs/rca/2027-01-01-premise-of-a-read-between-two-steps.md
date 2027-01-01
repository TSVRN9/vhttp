# The premise of E6 was false between two steps of a long response (cl-asleep29, 2027-01-01)

- **Defect**: `shell::moves::lives_asleep`, which `theorem_moves` takes as its premise, says of every clock read that a connection
  owes nothing its backlog or its timer does not serve (`keeps`), and `keeps` lets the backlog serve `uses` alone (TLS, reads, a
  request's response). `flush` hands at most `B_PUMP` = 8,192 bytes of the glue's queue to the connection a call, so after a longer
  response the connection is queued with `h3s_flush_due`, and the shell reads its clock before the next step. There bytes of the
  response are owed (`Duty::Stream`: the window and the client's credit have room, no clause of `held_up` holds). So the premise is
  false of every run with such a response, and `master::moves` was proved of none of them. The server is lawful (it sends the rest
  in the next steps, with no datagram from the client), and the master statement is not wrong: `moves` lets `Duty::Stream` wait
  1,024 turns with nothing sent.
- **Escape**: the premise was stated as the inductive shape of the proof (what the server keeps at every read), and proved toward
  duty by duty on the reads where a connection has no work left. No case of a read with work left was run against it: the proofs
  that a duty is not owed take `!work_due`, so the false runs never came up in one. The fix of 2026-12-25
  (docs/rca/2026-12-25-slept-on-queued-bytes.md) made the server count the glue's queue as work, and nothing asked which premise
  now had to allow that work.
- **Class**: C9, composition: a bounded step leaves work, and a statement about what holds between steps does not know it.
- **Sweep**: what can a connection still have to do at a clock read? Every packet owed is out and loss recovery's queue is empty
  (`settled::clocked_ok`), so the rest is `units::work_due`, whose parts are all there is:

  | part of `work_due` | the bounded step that leaves it | what is owed meanwhile | in `keeps` |
  |---|---|---|---|
  | `Closed` | teardown units | `Wake`, by time | yes |
  | `v_has_backlog_spec`: CRYPTO received | one level, `B_PUMP` bytes a pump | `Tls` | yes, `uses` |
  | `v_has_backlog_spec`: stream bytes received | `B_PUMP` bytes a `backlog_step` | `Read`, `Fin` | yes, `uses` |
  | `v_has_backlog_spec`: teardown, records | per unit | nothing (closed); records are none at a read | yes |
  | `h3s_req_due` | one response a turn | `Reply` | yes, `uses` |
  | `h3s_flush_due` | `flush`: `B_PUMP` bytes, `F_CALLS` writes | `Stream` | **no** |

- **Evidence**: `queued_bytes_owed_between_steps` (crates/quic/tests/h3_server_g.rs).
- **Open**: `keeps` is not changed yet. It may take `Stream` of a queued connection only with a proof that its steps there send
  them (docs/areas/cl-asleep29.md).
