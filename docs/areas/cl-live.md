# cl-live: the end-to-end theorem

What a user of the compiled server can read and rely on, stated once in `crates/shell` over any run against `Io`:
every request that arrives complete gets exactly its response, in order, on the wire, unless the connection closed for
a stated RFC reason; nothing is sent unsolicited; each turn ends and costs O(d + log n).

**The leading item is the master theorem**: `crates/shellmodel/src/master.rs`, with `docs/master-theorem.md` for the state of
each clause and who supplies it. The chain and the measures below are how its clauses A and E get proved.

Rows (docs/carryovers.tsv): req-11, aud-F8, units-live, aud-s5, req-12 (shell rows), cat-C18, cat-C9.

## What exists

- `theorem::server_ok`: some run of units explains the history (T1-T6), no answerable request is lost (`requests_ok`),
  handshakes end (`handshakes_ok`). `Server::turn` ensures it, the cost (`x_turn`) and the wake contract (`wake.rs`).
- Below it, per call and not joined: `one_response_f` (a response is one h3 write), `v_emitted`/`v_written` (the glue's
  write history), the stream layer's frames, `transmit_step` (a datagram is the protection of the logged one).

Gap found on 2026-12-22: `H3ServerG` carries the ghosts `written` and `dropped` but no body updates them and no clause
of `wf_at` ties them to `emitted`. The deleted `H3Server` had that tie (`history_ok`, until 56f10630). So nothing says
today that the bytes h3 emitted are the bytes given to the stream. S3 restores it.

`stall_turns` and `moves` (E6) are outsdrop's since 2026-12-22.

## Where it stopped (2026-12-23)

Proved and ensured by `Server::boot` and `turn`: F, G, T1, and `accounted` (outs.rs): every datagram sent is one life's, a Version
Negotiation or a Retry; what a life heard and wrote; its connection IDs, reset tokens and path challenges drawn before they are
sent, each challenge and token by a draw of its own (T2, but for what docs/master-theorem.md lists). `master` itself is
stated, not ensured: no theorem gives the lives' acts yet.

Not finished, kept as patches in commit 45831e801 (docs/areas/cl-live-wip/, its README says what passes):
- the merge of phase-cl-halfrtt (b3769a626). Joined with this branch it conflicts in quic's sat.rs, cid_log.rs, moved.rs, rx.rs and
  tx_build.rs: `n9_from` takes the whole `rand` here, and both sides split the same fns.
- the received side: each packet opened, by connection ID, key generation and packet number, tied to the log. Next after it:
  heard.rs's `opens` gives all of `taken_ok`, then the simulation from `SpecServer` to `Life`.

Open besides: A3, E3, H, the lift of E1 to E6 to `ls`, liveness (L2 to L5), and the rows above.

## The chain to join (safety)

| # | Link | From | To |
|---|------|------|----|
| S1 | request | bytes of 1-RTT packets that authenticated | the head held for the application (`held`) |
| S2 | answer | `held[id]`, taken by `shell_answered` | `emitted(id)` grows by exactly `one_response_f` |
| S3 | glue | `emitted(id)` | `written(id)`: a prefix, all of it once the queue is empty, unless the stream was reset |
| S4 | stream | `written(id)` | every STREAM frame of `out_log` on `id` carries `written(id)` at its offset |
| S5 | wire | `out_log` | the `Sent` events' bytes (`rfc_protect_datagram`) to the path's address |

"Nothing unsolicited" is S2 to S5 read backwards: a STREAM frame on a request stream has bytes only of an answer to a
held request, and a slot exists only for a client Initial (`dispatch_ok`).

## Liveness (units-live)

Liveness is stated as a measure, not with temporal operators: a unit on a slot with work left either lowers it or the
peer or the clock owes the next step. The assumptions on `Io` (a fair clock, datagrams delivered) stay hypotheses of
the lemma, never of an entry point.

- L1 a due timer is served and re-armed past now (`woke_ok`, done; the starved pool is its stated exception).
- L2 the backlog ring is fair: a queued slot is served within `backlog.len()` pump units.
- L3 a due request (`h3s_req_due`) keeps its slot queued, and each unit on the slot answers the least held one.
- L4 CID updates are polled before their CID can be used: none is pending in a transmit unit's first state.
- L5 teardown ends: Closing and Draining have a deadline, a Closed slot stays queued, its drain falls.

## Order

1. The master statement (done), then `Server`'s ghost account `ls` and the clauses as they are proved: F and G for every
   turn, the clock and the random draws (T), then D and B, then A, E, C, and H's histories.
2. S3 as an ensures of the glue, then S2 and S3 in the shell as an invariant over the run.
3. S4 and S5, then S1.
4. L4, L3, L2, L5.
5. The rest of req-11 (CRYPTO resend space, MTU re-validation, `chal_used`); aud-s5; req-12's shell rows; cat-C18; cat-C9.
