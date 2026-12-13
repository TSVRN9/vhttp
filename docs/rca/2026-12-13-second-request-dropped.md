# The shipped shell answers one request per unit and drops the rest (2026-12-13, CUTOVER)

- **Defect**: `shell::units_g::tail::tail` answers only `first_request(ev)`, the first `Request` among the events of
  the unit's connection call (`RESP_PER_UNIT = 1`, costs.rs). Any later `Request` in the same `ev` is dropped:
  `ev` is the call's own `CapVec`, nothing records the request, and the connection does not deliver it again. A
  client that sends two requests in one datagram never gets the second answer (found by the CUTOVER-TESTPORT port of
  crates/server/tests/respond.rs: stream 4 stayed unanswered through 12 PINGs; the same requests in two datagrams are
  both answered). The legacy `server` crate answered every request.
- **Escape**: the shell's statement (`theorem::server_ok`, `Units`) bounds what a unit does with a request it
  answers, but nothing obliges a unit to answer, or to keep, a `Request` it is handed. RESP_PER_UNIT's comment
  ("the rest are owed") and row units-live (phase 11: "further ones are owed", liveness proved in the composed
  theorem later) both assume the rest are kept; nothing keeps them, so the later liveness proof cannot hold as built. The only tests that sent two requests (respond.rs) were on the deleted legacy path.
- **Class**: C34 HANDED EVENT NOT ACCOUNTED: an interface hands the caller events (here `AppEvent::H3(Request)`)
  whose processing the caller's spec leaves free, so dropping one meets every clause.
- **REQ2 finding (2026-12-13)**: a shell-side FIFO of owed requests cannot be given a proved capacity under the frozen
  interfaces. (1) `QuicServerApi` exports no bound on h3's tracked request streams (`v_req_count <= H3_MAX_PEER_STREAMS`
  holds inside quic, `h3s_in_room` with `lemma_g1_pigeonhole`, but `h3s_inv` does not carry it). (2) An owed request
  goes stale without the shell seeing it: a peer STOP_SENDING makes it unanswerable, its FIN then makes h3 forget it, and
  no `AppEvent` says so (`Aborted(id)` is emitted only on RESET_STREAM). The forgotten stream's credit is re-issued, so a
  peer that opens, stops and finishes requests in each round grows the FIFO by up to `H3_MAX_PEER_STREAMS - 1` per
  round while units pop one: no capacity holds. quiche (`h3::Connection::poll`), hyper's h3 (`accept`) and nghttp3 keep
  the not-yet-handled requests in the stack's per-stream state, bounded by the concurrent-stream limit, and the
  application pulls them; the proposals (interface change) are in the REQ2 report.
- **Fix** (REQ2, ruling COORD-R6): the glue holds what the shell may not lose. `H3ServerG` keeps every request head h3
  hands it (`apply_one`, while h3 is open and the stream answerable) in a per-connection tree by stream ID
  (`quic::h3s_held`), drops one only when h3 no longer lets it be answered (`held_sync` after each per-stream h3 call)
  or when `send_response` answers it, and no longer pushes `Request` among the events. Its capacity is h3's own:
  a held stream is answerable, so tracked, so at most `H3_MAX_PEER_STREAMS` (`lemma_held_room`); the memory is
  reserved up front (`held_max`, `mem_h3s` and `mem_qs` raised by 6 MiB, ruling REQ2-R2) and the drop is O(1)
  charged (`HELD_DROP`). `H3ServerApi`/`QuicServerApi::next_request` returns the least held stream while it is due
  (connection Open, h3 open, nothing pending), `has_backlog` counts a due request, and the shell's tail answers one
  per unit through it (`RESP_PER_UNIT` unchanged: rule 7's per-call cost), so the slot stays on the backlog ring
  until every held request is answered. This is quiche's `poll`, hyper h3's `accept`, nghttp3's per-stream state.
- **Catch**: (1) `h3s_inv` carries `h3s_held_ok`: every request h3 has made answerable (head seen, send side open, no
  response yet) is held or answered, so every glue body that loses one fails its `wf`. (2) Every connection relation
  the shell's theorem cites states it of its result (`receive_step`, `timeout_step`, `pump_step`, `respond_step`,
  `send_body_step`, `accepted_ok`, `qs_retire_step`; the reset step in `conn_moved` and `dispatch_ok`), and
  `server_ok` gains `requests_ok`: at every view of the run every slot meets it (`compose::lemma_run_push_req`). A
  shell or glue that drops a handed request now fails the proof. Liveness (each held request eventually answered)
  stays with row units-live.
