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

## 4. ConnApi's relations were satisfiable but too weak for the glue's streams-ended invariant (C9)

Found 2026-12-08 by H34F3 while it planned `H3ServerG`'s `es` (the streams' last state, held once they end). Fixed by
CONN-IF2 (rulings H34F-R7..R10).

- **Defect**: three facts `H3ServerG`'s wf needs were true of `Connection` but missing from `ConnApi`.
  1. No revival. `conn_peer_step` (conn/stream_count.rs) let any op that states it take `streams` from `None` to
     fresh `Some`, including after a close. With `es` set, such a step hands the glue streams whose history and limits
     are unrelated to h3's table and to the held events, so g1, `rel_ok` and `held_ok` fail. `lemma_conn_peer_step_trans`
     already took "streams never come back after a close" as a requires.
  2. `accept` did not say the connection is fresh: `conn_step_accept` stated nothing of `streams`, `dead` or `events`,
     so the glue could not start with `es` empty.
  3. `streams_fresh` lacked `forall x. !s.is_released(x)`, so the `None` to `Some` arm could not give `rel_ok`
     (released implies receive side ended) for the new streams.

  H34F3 proposed `dead` as the closed marker (Some->None gives `dead is Some`, None->Some requires `dead is None`,
  every op keeps `dead` while both streams are `None`). That form is false: the teardown reaps `dead` to `None`
  (`drop_dead`, reached from `backlog_step` through `pump_backlog` and from `free_teardown`), and `backlog_step` states
  `conn_peer_step`. After a reap, a `dead is None` guard would allow revival again. The fix uses the phase, which nothing
  resets: `conn_no_revival` (in `conn_peer_step` and `conn_peer_step_by`) gives no return to Open, Some->None leaves
  Open, and None->Some only from Open (ruling H34F-R10).
- **Escape**:
  - SAT-OPEN's catch (`sat_ConnApi_open`, sc_conn_view's coverage) checks that every relation is satisfiable from a
    Closing and an Open view. It does not check that the relations are strong enough for a client's invariant: a
    relation that allows a revival is still satisfiable.
  - H34F's review read the relations against the glue's design and found the gaps, but it judged the `dead` form by
    reading too, and missed the reaping. Only a proof from the relations alone catches either.
  - The interface was written from the `Connection` side, where `wf_streams` already links streams, `dead` and the
    phase. The client sees only the relations, so a fact that `Connection`'s wf made obvious was never stated in them.
- **Class**: C9 (composition gap). Each side held alone. `Connection` never revived its streams, and the glue's
  design was sound given that fact, but nothing joined the two before the glue was planned. The `dead` proposal is a
  second instance of the same kind: an invariant argued over a field (`dead`) whose lifetime is shorter than the
  property it is meant to carry.
- **Catch**: crates/quic/src/api_spec/conn_ended.rs, proved in Verus from `ConnApi`'s relations alone, with no
  `Connection` in sight:
  - per op, `lemma_ended_<op>`: `conn_ended(old)` (out of Open, no streams) and the op's relation give
    `conn_ended(new)`, for all 19 step relations;
  - `lemma_ended_by_close`: a Some->None step leaves the connection ended;
  - `lemma_accept_fresh`: accept's connection has no streams, no dead streams and no event;
  - `lemma_opened_unreleased` (and `_by`): streams that appear through the `None` to `Some` arm have released nothing.

  A relation too weak for the glue's `es` invariant fails there before any glue is written. Had the lemmas existed,
  each of gaps 1-3 would have failed one of them, and so would the `dead` form, through `backlog_step`. For gap 3
  this was checked: with `streams_fresh`'s new conjunct removed, both `lemma_opened_unreleased` lemmas fail. This is the C25 row's
  class-level catch (a per-method preservation lemma for the client's invariant), applied to `ConnApi` and the
  streams-ended invariant. A new client invariant over `ConnApi` gets its own such module before its glue is planned.
- **Evidence**:
  - Revival allowed: conn/stream_count.rs `conn_peer_step` at 9e441af4, the None->Some arm with no guard.
  - Reaping: conn/tls.rs `drop_dead` (`self.dead = None`), called through `reap_dead`, `free_send_td`,
    `free_teardown_body` and `pump_backlog` (`backlog_step`).
  - Accept: api_spec/conn_step.rs `conn_step_accept` at 9e441af4.
  - `streams_fresh` at conn/stream_count.rs:33, against `Streams::new`'s ensures (streams/mod.rs).

## 5. H3Api's send calls did not say when h3 may forget the stream (C9/C25, ruling H34F-R20)

- **Defect**:
  - `H3Api::send_response` and `send_body` stated each call's outputs and the stream's new `ReqState` while h3 kept
    it. They did not state when h3 may drop it: `new.v_req_known(id) ==> ..` left `!new.v_req_known(id)` open on
    every `Ok`.
  - The glue queues the call's write and keeps it as an entry only while h3 will not write the stream again and the
    stream is unreleased (`h3s_req_entry`: h3 tracks it with no FIN seen, or it is drained). A stream h3 dropped
    before the peer's FIN is neither. Its entry could not be proved valid, and the release invariant (H3W-R18a)
    could not tell a dropped stream from a drained one.
  - `H3Conn` only drops a request in `end_send_b`, once both the request's FIN and our response's FIN are seen. That
    fact was proved there but not carried to the interface.
- **How it escaped**: the send calls' frame was written per output, from the h3 side. `on_stop_sending` had gained
  the "dropped only after its FIN" clause (H34F-R16) when its client needed it. No client of the send calls existed
  until H34F5, so nothing asked for theirs.
- **Class**: C9/C25 (a frame missing on an op the client needs). This is the same shape as H34F-R16 and
  H34F-R13/R14: a fact the implementation keeps, absent from the relation the client reads.
- **Fix**: `h3_kept(old, new, id, false)` added to both ensures (crates/h3/src/api.rs). It is proved through
  `send_response_b` and `send_body_b` (conn/respond.rs, from `end_send_b`'s ensures) and `lemma_kept_send`
  (conn/api_impl.rs). `sat_H3Api` discharges it.
- **Catch**: an H3Api-only lemma (H34F-R12 practice) that fails without the clause:
  - `lemma_send_entry` (crates/quic/src/h3s_send.rs): after a send, the stream's entry holds from `H3Api` alone;
  - the h3_glue lemmas behind it (crates/h3/src/api_spec/h3_glue.rs): `h3_send_step`, `lemma_send_quiet`,
    `lemma_hh_send`, and the head link `h3_head_ok`.
- The same pass added the frame the release invariant needs from the peer-event calls: `h3_resets_only(outs, id)` on
  `on_stream_data`, `on_stream_reset` and `on_stop_sending` (ruling H3W-R18a). h3 resets or stops only the stream it
  was fed. `apply_outs` consumes it in crates/quic/src/h3s_relall.rs's `wf_at`.
