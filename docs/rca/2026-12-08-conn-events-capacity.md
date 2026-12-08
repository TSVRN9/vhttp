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
- **Found by the catch on its first run**:
  - `Connection.cid_updates` has no capacity in `wf` and no memory term. It is now carryover `sc-cid-updates-cap`.
  - `Connection.dead` has its `max_entries()` bound but no term of its own (in carryover `sc-mem-parts-fields`).
