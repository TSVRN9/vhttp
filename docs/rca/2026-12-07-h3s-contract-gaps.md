# H3ServerApi's contract does not compose with ConnApi and H3Api (phase sc, H3-4)

Status: open. Found 2026-12-07 by fill H3-4 while it planned `H3ServerG<C: ConnApi>` over `H3Conn` (`H3Api`). No impl
was written: each defect below makes a method of the frozen trait unprovable, and the Wave 6 rule allows no partial
impl. The fixes belong to other owners or need a ruling, so each one is a carryover row (`sc-h3s-g1`,
`sc-h3s-resp-mem`, `sc-h3s-api`).

## 1. A peer's STOP_SENDING that arrives before a request stream's first data breaks G1 (C9)

- **Defect**:
  - `H3Api::on_stream_data` requires G1: a request stream that h3 does not track yet arrives while
    `v_req_count() < H3_MAX_PEER_STREAMS` (crates/h3/src/api.rs). The glue has to discharge it from the transport's
    stream limit. QS-4b's premise is that h3 keeps a request only until the request's sending part ends, and that
    h3 sees every cause of that end as an event: its own FIN or reset, or a `StopSending` event
    (conn/stream_count.rs, `lemma_request_stream_in_room`).
  - That premise is false when the peer's STOP_SENDING opens the stream. RFC 9000 §3.2 lets a STOP_SENDING open a
    peer bidirectional stream. The transport resets our sending part and appends `StopSending { id }` (§3.5,
    streams/mod.rs). h3 does not know the stream yet. `h3_step_on_stop_sending` keeps it unknown
    (`new.v_req_known(id) ==> old.v_req_known(id)`), and the call outputs nothing. The request's first `Data`
    then creates the entry from `fresh_state()`, which has `send_open: true`.
  - The sequence that breaks it:
    1. The peer sends STOP_SENDING, then HEADERS with FIN.
    2. h3 delivers the request, which is respondable.
    3. Our RESET_STREAM is acknowledged and the FIN is delivered. Both parts are terminal, so the transport removes
       the stream and raises MAX_STREAMS.
    4. h3 keeps the request until the application answers it.

    With an application slower than the peer, h3 tracks more requests than the room the transport admits. Its table
    then passes `H3_MAX_PEER_STREAMS`, and `mem_len <= mem_h3()` no longer holds.
  - Connected gap: `H3Api` does not state two facts `H3Conn` keeps.
    - (a) Every request key is `% 4 == 0` and every uni key is `% 4 == 2`. Without that, the spec lets
      `on_stream_data(id % 4 == 2)` or `on_stream_reset` change `v_req_state(id)`.
    - (b) A request with `fin_seen && !send_open` is forgotten (stream_data.rs keeps an entry only while
      `!(fin_seen && !send_open)`). The spec says only "a FIN may forget it".
    - Without (a), G1 fails even with the defect above fixed. Without (b), G1 fails under the current
      transport-gated stream credit.
- **Escape**:
  - The G1 split (ruling L-H3S-R3) assigned the conn half to QS-4 and QS-4b and the glue half to H3-4. Each half was
    stated against the other's informal premise, and no proof joined the two before H3-4.
  - QS-4b's lemma takes `!v_send_ended(old, x)` as a requires, which assumes the premise and leaves the
    STOP_SENDING-first stream out.
- **Class**: C9 (composition gap): each component's contract holds alone, but the composition does not, because the
  transport frees a stream's credit on a cause h3 never applied.
- **Catch**:
  - The proof obligation already in place. `H3Api::on_stream_data`'s G1 requires has to be discharged in
    `H3ServerG::pump`'s proof, with no runtime count check (ruling L-H3S-1). So no glue can verify until the cause is
    fixed.
  - The fix ruled in H3-4-report.md (H34-R1) removes the premise altogether. The transport keeps a peer stream's
    slot until the glue releases it, which it does only once h3 no longer tracks the stream, its receiving part
    has ended and no write of ours is queued for it. h3's table is then a subset of the transport's room at every
    call. This is how quinn and ngtcp2 return stream credit: on the application's release.
- **Evidence**: the sequence above, clause by clause:
  - `rfc_stream_frame_check` accepts a STOP_SENDING for a client-bidi stream under the limit, which opens it (streams/mod.rs:
    the table at its head, §3.2);
  - `send_step` records the reset with `stop_in(n, x)`;
  - `h3_step_on_stop_sending` gives `new.v_req_known(id) ==> old.v_req_known(id)`;
  - `v_req_fed` takes `v_state_before`, which is `fresh_state()` for an unknown stream;
  - `peer_rx` allows removal once both parts are terminal.

  - The exec path does the transport's half: `Streams::stream_frame_b` opens the peer streams up to the id once the
    check passes (streams/recv.rs:1222, `open_to_b`), and `deliver_at_b` resets the fresh sending part and pushes
    `StopSending` (recv.rs:1114-1123).

  No machine-checked counterexample is committed. The catch fires once H3-4's impl is written.

## 2. Eight `H3ServerApi` methods cannot be implemented over `ConnApi` (C25)

- **Defect**:
  - The seven getters `phase`, `is_live`, `crypto_unread`, `crypto_end`, `client_scid_len`, `has_stream_backlog`
    and `teardown_pending` take no `Budget`, while every `ConnApi` getter requires one (`x_conn(0)`). A generic
    `H3ServerG` cannot mint a budget (byteq::budget), so it cannot call them.
  - `free_teardown` ensures `conn_step_free_teardown`, but `ConnApi` has no method that ensures it. Its
    `backlog_step` (D13) steps the stream backlog and the teardown slots together, under another relation.
- **Escape**:
  - `sat_H3ServerApi` shows each relation satisfiable on views. No witness calls a `ConnApi` method, so a signature
    mismatch between the two traits never reached a proof.
- **Class**: C25 (unimplementable contract).
- **Catch**:
  - The fill's proof against the frozen trait (this is how the defect was found).
  - The class-level catch proposed in H3-4-report.md: each trait's witness calls its lower trait's methods through a
    generic instance. That needs the lower trait to have an implementation, so it is the fill's job and stays the
    class row's open item.
- **Evidence**:
  - The trait texts: crates/quic/src/h3_server_api.rs (getters without a budget, `free_teardown`).
  - crates/quic/src/api/conn.rs (every getter with `Tracked(b)`; no `free_teardown`).

## 3. The glue's memory cap cannot hold an application-sized response (C25)

- **Defect**:
  - `H3ServerApi::lemma_wf` ensures `mem_len() <= mem_h3s()`. That cap gives the glue's own state 1 MiB beyond the
    connection's and h3's caps (`h3_server_compose::lemma_h3s_mem_parts`).
  - `send_response` takes the whole `Response`, and h3 hands back one `StreamWrite` holding its whole wire
    (`one_response`). The connection takes at most the stream's send room (`stream_write`, `MAX_SEND_BUFFER`
    overall), so the rest waits in the glue's queue.
  - Nothing bounds the body. `allowed_h3s_send_err` allows `Busy` only while output waits, and h3 refuses only past
    `VARINT_MAX`. A response of 2 MiB therefore leaves the glue holding more than its cap.
- **Escape**:
  - The cap was sized from the queue's entry count (9b3 N3: `H3S_PENDING_CAP` entries), not from the entries'
    bytes. No body has to fit anything.
- **Class**: C25 (unimplementable contract). The same root is C10's (unbounded growth from input), here driven by the
  application.
- **Catch**: the fill's `lemma_wf` proof. The fix needs a ruling (H3-4-report.md, H34-R5): a response body taken in
  pieces that fit, as quiche's `send_body` and quinn's `write` do (they return the bytes accepted), with the
  application holding the rest.
- **Evidence**:
  - h3_server_api.rs: `mem_h3s`, `allowed_h3s_send_err`.
  - h3_server_compose.rs: `lemma_h3s_mem_parts`'s `+ 0x10_0000`.
  - crates/h3/src/api.rs: `h3_resp_too_long` (`VARINT_MAX`).
