# The H3 glue's flush could pass over a queued entry for about two queue lengths (found 2026-12-08 by H3-WTGT; closed by rulings H34F-R18, H34F-R19)

- **Defect**:
  - `H3ServerG::flush` (crates/quic/src/h3s_pump.rs, H34F4) tried up to `F_CALLS = 16` entries per call. It started at a
    cursor into a contiguous array and removed a finished entry by moving the last entry into its slot.
  - That move puts the last entry, which was behind every other entry in the round, at the front. An entry near the
    front can see every entry behind it jump ahead of it, one per finished write.
  - Worst case: about `2n - 3` attempts pass before an entry's turn. That is 13 flushes at the queue's 101 entries,
    not the `ceil(n / F_CALLS) = 7` the round robin was meant to give. No entry starved forever, but the bound the
    pump's cost and latency rest on did not hold.
- **Escape**:
  - `flush`'s ensures stated only what it keeps (wf, h3's view, the cost). Nothing stated which entries it serves.
  - "Round robin" was a comment on the `cur` field, and the swap-remove was judged fair by reading.
- **Class**: C10 (a resource the peer drives through: here the order of service of queued writes).
- **Catch**:
  - `PendQ` is a FIFO ring (ruling H34F-R19, as in quinn and quiche): `flush` pops a finished front entry and rotates
    an unfinished one to the back. Removal by stream id still moves the back entry into the hole, which never moves
    an entry backwards.
  - `flush` returns the streams it wrote. Its ensures `pq_rr_flush` says the first `F_CALLS` entries were written
    and every later one moved `F_CALLS` places forward.
  - `apply_one`, `apply_outs`, `feed_event` and `feed_all` ensure a `pq_path` of order-keeping steps.
  - crates/quic/src/h3s_rr.rs proves the bound over any trace of those steps. `lemma_rr_live` says an unwritten
    entry `r` places from the front has seen at most `r / F_CALLS` flushes. `lemma_rr_bound` says that after 7
    flushes every entry of a queue the glue can hold was written or left the queue.
- **Evidence**: the old order, worked by hand. With entries `e0, x, e2 .. e(n-1)` and the cursor past `x`, the lap
  ends after `n - 2` unfinished attempts. In the next lap `e0` finishes, `e(n-1)` moves into slot 0 and finishes,
  and so on down to `e2`: another `n - 1` attempts before `x`.
