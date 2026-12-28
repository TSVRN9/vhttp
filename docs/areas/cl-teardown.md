# cl-teardown (branch phase-cl-teardown): stopped at the usage limit, WIP

Two rule 7 breaches found by reading at 47b03bd89.

## Done (unfinished; not ready for merge)

Item 1, `H3ServerG::drop_empty` freed `pend` (<= 104 entries) and `held` (<= 100 request heads) in one call.

- `drain_h3` also pops one held head and one `pend` entry per call, once the connection is Closed and retired
  (`conn_dead`; exec test `ConnApi::is_ended_retired`). `h3_droppable` is false until both are empty;
  `drop_empty` requires `h3s_droppable` and charges only the ring.
- A connection that left Open queues nothing new.
- quic: the changed h3s modules passed scripts/quick.sh at ec13ba9ab; after the move to `conn_dead`,
  h3s_drain, conn::getters, conn::api_impl and h3_server_api passed again.
- Why `conn_dead` and not `conn_droppable`: a connection with unpolled CID updates is not droppable and reported
  no backlog, then a backlog appeared after the poll (`lemma_left_idle` failed).

## Left

- Re-run the other quic h3s_* modules and h3_server_compose.
- quictls does not verify: 4 errors (`ended::lemma_left_idle`; `qsg::pump` lemma_pump_unrefed,
  lemma_pump_refed_kept, and the `m_kept(v3, v4)` precondition of lemma_pump_measure's caller). They are from the
  run before commit; `h3_kept`'s conjuncts (held/pending bounds, `conn_dead` kept) are the likely missing facts.
- shell users of the quictls measure; whole crates, seeds 0-4, gates, cargo test, ct-check.
- RCA in docs/rca/ and carryover rows (none written).
- Item 2, `RecvStream::on_reset_b` (crates/quic/src/recv_stream.rs, `on_reset`) frees the whole receive ring in
  the call: not started. Plan: move the ring to a teardown slot in O(1), free it in `backlog_step`.

## Next step

`scripts/quick.sh quictls`, fix the four errors, then the RCA and rows for item 1 and push it before item 2.
