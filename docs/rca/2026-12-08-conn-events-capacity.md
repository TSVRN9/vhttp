# The connection's stream event queue had no capacity, and T7's memory theorem did not count it (found 2026-12-08, CONN-EVCAP)

- **Defect**:
  - `Connection.events` (`Vec<StreamEvent>`, crates/quic/src/conn/mod.rs) took every `Data`, `Reset` and `StopSending`
    event the streams pushed and was emptied only by `poll_stream_events`. No `wf` conjunct bounded its length. A peer
    could fill it with data the application had not yet polled: the streams returned flow-control credit at delivery,
    not at poll, so a slow reader let a fast sender keep queueing. The `Vec` also grew by doubling (amortized, rule 7).
  - The payload `Vec<u8>` inside each queued `Data` event was outside every bound as well.
  - T7's memory theorem (`MEM_TOTAL`, `quic::api::cost::lemma_conn_mem_parts`) was therefore incomplete. It is a
    hand-assembled numeric sum of per-part bounds. Neither the events spine nor the `Data` payloads had a term in it,
    so the connection's proved memory cap did not cover memory the connection really holds.
- **Escape**:
  - `lemma_conn_mem_parts` states a sum of constants, not a bound on a function of the connection's state. Nothing
    links its terms to the struct's fields, so a field that owns heap memory but has no term is not seen.
  - `wf` is assembled by hand from parts. A `Vec` field with no length conjunct verifies, and so does every op that
    pushes to it.
  - The receive model returned credit at delivery (QS-4), which was fine for the ring alone. Nobody reread it once
    delivery started copying bytes into a second, unbounded store.
- **Class**: C10 (resource exhaustion driven by peer input), and a T7 gap: a memory theorem that does not range over
  every heap-owning field.
- **Fix** (CONN-EVCAP, CONN-EVCAP2, ruling H34F-R15):
  - Credit returns at poll (`Streams::on_polled_all`, `poll_steps`). Delivery is gated while a stream has an event
    queued, so each stream holds at most a `Data` and its `Reset`.
  - `wf_ev` (in `Connection::wf`) states the queue matches the streams' pending events (`ev_match`), and
    `lemma_ev_bound` proves the length is at most `EV_CAP` = 3·`max_entries()`+3 = 612. `conn_inv` carries the
    bound for `ConnApi`.
  - The `Vec` is reserved once at `EV_CAP` (`accept`), and `poll_stream_events` moves it out with `append`, which keeps
    the capacity.
  - `lemma_conn_mem_parts` now has a term for the queue (`EV_CAP` · `STREAM_EVENT_BYTES`, with a compile-time
    `size_of` check) and one allocation header per entry. The unpolled payload bytes are counted with the ring pages:
    `Streams::lemma_wf` proves `rx_buffered_phys + rx_unpolled <= limit + 2·PAGE·live_streams`, because those bytes
    still hold their credit.
- **Catch**:
  - What Verus enforces: `wf_ev` is in `wf`, and every op that touches the streams or the queue proves it again
    (crates/quic/src/conn/ev.rs). A push past `EV_CAP` fails the proof.
  - For the class (a heap-owning field with no capacity or no memory term), tools/heap_fields.py is wired in quick.sh
    and verify.sh, with demos in scripts/gate-demos.sh. Every field of `Connection` and `Streams` must be a row of
    tools/heap-fields.tsv. A heap-owning row names the identifier its `wf` bounds it by and its phrase in
    `lemma_conn_mem_parts`' doc comment, or else an open carryover row.
  - Its limits: it is syntactic. It reads top-level fields only. Whether a field owns heap memory is the row's word.
    A capacity or term is checked to occur, not to be what `wf` proves or what the sum counts.
  - Carryover `sc-mem-parts-fields` replaces the script with a Verus obligation: a `heap_bytes(c)` summed over every
    heap-owning field from its own `wf` capacity, with `conn_inv` proving `heap_bytes(c) <= conn_mem_cap()`.
  - Closed by CONN-MEM (2026-12-09): `Connection::mem_len` (crates/quic/src/conn/mem.rs) destructures every field,
    so a new field fails to compile until it has a term, and `Connection::lemma_mem` proves the sum within
    `conn_mem_cap()` from `wf` (ruling CMEM-R1). tools/heap_fields.py and its table are retired.
- **Found by the catch on its first run**:
  - Second instance: `Connection.cid_updates` (`Vec<CidUpdate>`) had no capacity in `wf` and no memory term.
    - It grew by an `Add` per CID we issue and a `Remove` per CID the peer retires (RFC 9000 §5.1.1, §19.16) until
      the next `poll_cid_updates`, and `poll_cid_updates` swapped in a fresh `Vec`, so every refill allocated and
      doubled.
    - Closed in CONN-EVCAP2 (carryover `sc-cid-updates-cap`). `wf_parts` now bounds the length by `cid_upd_room`: the
      original DCID's `Add` and `Remove`, an `Add` per sequence number issued, and a `Remove` per one retired.
      `LocalCids` caps issuance at `ISSUE_CAP_LIFETIME` = 16 over the connection's life, so the queue holds at most
      `CID_UPDATES_CAP` = 34 entries.
    - `wf_parts` also bounds every payload at `MAX_CID_LEN`.
    - `accept` reserves the queue once, and the poll moves it out with `append`, keeping the buffer.
    - `lemma_conn_mem_parts` counts 34 × (32 + 32) bytes for it.
    - Practice: quinn queues the same updates in an uncapped `VecDeque<EndpointEventInner>` and caps only the CIDs
      active at once (`issue_cids_limit` = min(`active_connection_id_limit`, `LOC_CID_COUNT` = 8)). ngtcp2 calls back
      synchronously and keeps no queue. A lifetime cap is what lets a static capacity be proved here.
  - `Connection.dead` has its `max_entries()` bound but no term of its own (in carryover `sc-mem-parts-fields`).
