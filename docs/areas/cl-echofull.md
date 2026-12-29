# cl-echofull: a PATH_RESPONSE or HANDSHAKE_DONE owed with every record in flight (row echo-held-records)

| Step | What | State |
|---|---|---|
| 1 | The close for a PATH_RESPONSE; `Duty::Echo` without `tracked < MAX_RECORDS` | done |
| 2 | The same for HANDSHAKE_DONE and `Duty::Done` | open |

## Rulings

- **Where the close is** (coordinator: close; the rest is ours). The glue closes before a poll: at `transmit`, if the connection is
  open, every record is in flight and a PATH_RESPONSE is owed on some path (`conn_table_stuck`), it closes with INTERNAL_ERROR and then
  polls (`qs_poll_close`). A poll that sends nothing fills no table, so after it no open connection is stuck: that is what
  `settled::owes_none` says at a wait, and why `Duty::Echo` needs no condition on the records.
- **The ground** (`master::errors::full_table`): at some act `n` the table holds `MAX_RECORDS` or more packets by the acts
  (`tracked`), an echo is owed, and every datagram sent from `n` on holds only closes. It is `may_close`'s, of INTERNAL_ERROR only.
  `tracked` counts by the acts, which have no fewer packets outstanding than loss recovery has records (`table_at`).
  Witness `critic::table_close::lemma_brim_close_witness`; rejects `lemma_room_close_rejects`.
- **quictls's reason for a close** takes a witness pair (`why_known`: the AEAD limit, the table), so that a close of INTERNAL_ERROR with
  no reason in the connection's record stands over a full table (`shell::tabled`, `tabled_chain`).

## Where it is proved

- Every close of INTERNAL_ERROR in a datagram of every life is known from the acts: `tabled::lemma_tabled` (induction over the run;
  `tabled_chain` is one transmit's chain of states). A closing connection with no close sent: `over_why::lemma_table_why`.
- No full table with an echo owed at a wait: `settled::owes_none`, `rest_echo::lemma_echo_records`.

## The two gaps, closed (cl-echofull2, 2026-12-29)

The table-full ground is the only ground of `close_known` that loss recovery's acts change: a plain life (no `Acked`, `Lost`) counts every
packet sent as outstanding, so its table may read as full where the whole life's is not.

- **The reason does not carry from a plain life to the whole one** (ruled: read it off the run). `moved_over`: `over_moved(h, cfg, l, z, e, t)`
  is `was_over` of the plain life `l` with a reason that holds of the whole one `z` too (`end_moves`); `reason_moves` is the same for one close.
  The predicates the story proof keeps of plain lives (`excused_run`, `heard_out`, `second_out`, ...) ask it in place of `was_over` and take the
  whole life beside the plain one.
- **What a token ends** (`ends_in_given`) does not carry either. `blind_recv::recv_moved` is what the run says of each datagram received, with
  the token's end read by the whole lives (`answers::lemma_answered_moved`, `begun::lemma_begun_moved`); `answered_ok` and `begun_ok` of the
  whole lives come from it.
- **A transmit cut by the table close** left out its recovery steps: `woven::whole_one` records them since phase-cl-quits (merged at 22ac46df9;
  that branch's tip after it does not build under Verus: quic `path::expired` took a second argument and `quictls/ends.rs` passes three). The
  merge was not enough by itself: `tabled` read an ending transmit's whole life as `put_all`. `tabled_end::lemma_ending_shape` now gives it as
  a list `g`, recovery's acts woven for the datagrams sent while open, then the unit's last `xs.subrange(lo, ..)` as they are;
  `tabled_chain::based` is what the chain of states asks of such a `(g, lo)`.

## The close's code in `closes_ok`

`closes::closing_sent` let a send close the connection for the AEAD's limits only, so `lemma_sends_close` failed once the glue closed for a
full table. It now also takes INTERNAL_ERROR, only from a state with `conn_table_stuck` (RFC 9000 §20.1;
`closes::lemma_closing_sent_narrow_rejects`).

## Checked at cfe7b79c9 (cl-echofull2)

- `scripts/quick.sh` on the changed modules and their direct users (the whole shell check, run once on seed 0 before the last fixes, failed in
  three places: all three are mended and their modules pass).
- `SEED=0..4 scripts/dev.sh` on the modules changed for those fixes: all pass. `shut_ticks::lemma_no_tick` reads 92-94% on seeds 0 and 4.
- `cargo test -p shell -p quic -p quictls`, `scripts/ct-check.sh`, and the cheap gates but two:
  `proof-callers` (83 uncalled lines, `MAX_UNCALLED` 82: the witness `lemma_brim_close_witness`; left to the merge) and `citations closes`
  (`quictls::qsg::kp::QuicServerG::poll_close` has no row in tools/mutants.tsv: a cloud session adds no mutant).
- Not run: the crates whole after the last fixes, `rlimit-seeds`, `prepush.sh`, mutants. Not merged with phase-srv-int past the branch's base.
