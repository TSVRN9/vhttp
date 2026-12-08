# The H3 glue's pending queue could be filled by the peer and closed the connection (found 2026-12-08 by H3-WTGT; closed by rulings H34F-R16, H34F-R17)

- **Defect**:
  - `H3ServerG::apply_one` (crates/quic/src/h3s_pump.rs, H34F4 a028f899) queued each StreamWrite h3 emits. The queue
    holds one entry per stream in `H3S_PENDING_CAP = MAX_LOCAL_STREAMS + 4` slots. A write that found its stream
    already queued, or no free slot or bytes, closed the connection with INTERNAL_ERROR. The close was meant to be
    defensive (row sc-h3s-r16-unreach), but nothing proved it dead, and the peer could reach it:
    1. The peer opens up to 100 request streams with a CONNECT (or a non-http scheme) and FIN, and advertises no send
       credit on them. h3 answers each one itself (501 or 421), and the answers stay queued.
    2. h3 forgets each stream at its FIN, and `feed_all` released it at once (H34-R1).
    3. A later STOP_SENDING ends the send part. The transport then removes the stream (released, both parts
       terminal) and returns its credit with the next MAX_STREAMS.
    4. `flush` drops at most `F_CALLS = 16` dead entries per pump. The next 100 answers therefore find a full queue,
       and the connection closes with a code RFC 9114 does not require.
  - The h3 contract was also too weak for any proof that the close is dead:
    - `H3Api` bounded each write's length (`h3_writes_le`), but not which stream it names.
    - It did not say when h3 may stop tracking a stream. A stream forgotten before its end would have been answered
      again as a new one.
  - Fix:
    - h3 states its write targets: `h3_writes_new`, `h3_writes_only`, `h3_kept` and `h3_fed_kept` in
      crates/h3/src/api.rs, proved in api_spec/h3_wtgt.rs. Their basis is one head per request stream
      (`lemma_rfc_req_heads`).
    - The glue defers a stream's release while it has a queued entry (H34F-R17). `feed_all` releases only a stream
      with no entry. `flush` releases a stream when its entry leaves the queue, whether written whole or refused as
      dead, provided h3 no longer tracks it.
    - The close branch is deleted.
- **Escape**:
  - H34F4 sized the queue by stream count ("one entry per bidirectional stream the peer may open, plus the control
    stream"). Release did not wait for the queue, so a stream's slot was credited back while its entry stayed, and the
    count the capacity rested on did not hold.
  - The sizing argument was prose in the `H3S_PENDING_CAP` comment, not a `wf` clause. The runtime branch let the
    proof pass without it.
  - h3's contract had no write-target clause, so neither the double-write nor the overflow half could be stated, let
    alone proved.
- **Class**: C10 (peer-driven resource exhaustion that leads to a failure the RFC does not require: state grows on
  peer input beyond what the proof bounds).
- **Catch**:
  - A proof obligation (rule 1). The glue's `wf` carries `h3s_pend_ok` (crates/quic/src/h3s_pend.rs):
    - every entry is our control stream's after its preamble, or a request stream's that is unreleased, under the
      peer limit, and that h3 will not write again (`h3_quiet_open`) or whose receiving part ended with none of its
      events held (`h3s_drained`);
    - each entry is at most `h3_answer_write_max` bytes.
  - `lemma_pend_fits` proves from this that a new entry has a free slot (at most `MAX_LOCAL_STREAMS + 1` entries) and
    room in bytes.
  - `apply_one` pushes unconditionally. A release that ignored the queue, an h3 that wrote a stream twice, or one that
    wrote a stream it handed to the application now fails verification, because `apply_one`'s `push_new`
    precondition cannot be met.
- **Evidence**:
  - Remove `feed_all`'s `!queued` release guard (crates/quic/src/h3s_pump.rs) and `quick.sh quic/h3s_pump` fails: the
    release cannot keep `h3s_pend_ok`, because `lemma_pend_release` requires `!pq_has(p, id)`.
  - `apply_one`'s write branch has no runtime check left. Its `push_new` precondition (a free slot and room in bytes)
    holds only through `lemma_write_push`, which needs `h3s_write_ok`. That fact in turn comes only from h3's
    `h3_writes_new`, `h3_writes_only`, `h3_kept` and `h3_fed_kept` (`lemma_feed_data`, `lemma_feed_reset`,
    `lemma_feed_stop`).
- **Not covered**:
  - The bound is per call. Each `flush` makes at most `F_CALLS` write attempts. An attempted entry that the
    transport refuses, or that is written whole, leaves the queue, and in the same call its stream is released if h3
    no longer tracks it (`release_done`, within `x_flush`).
  - That every entry is attempted within a bounded number of pumps follows from the round-robin cursor. With at
    most 101 entries and 16 attempts per flush, each entry is reached within 7 flushes, but no lemma states this.
  - A stream that h3 forgets at the peer's STOP_SENDING is not released (docs/rca/2026-12-08-h3s-stop-release.md, row `sc-h3s-stop-release`). That gap
    predates this RCA and is a liveness gap, not a close.
