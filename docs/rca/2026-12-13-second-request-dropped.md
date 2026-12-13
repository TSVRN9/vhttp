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
- **Fix** (open, row units-live, which now names it): the tail answers every `Request` in `ev` or queues it in a per-connection
  owed-request queue with a proved capacity (h3's request-stream limit bounds it) that later units drain within
  their cost bound (rule 7: one response per unit stays the per-call cost; the queue keeps the rest).
- **REQ2 finding (2026-12-13)**: a shell-side FIFO of owed requests cannot be given a proved capacity under the frozen
  interfaces. (1) `QuicServerApi` exports no bound on h3's tracked request streams (`v_req_count <= H3_MAX_PEER_STREAMS`
  holds inside quic, `h3s_in_room` with `lemma_g1_pigeonhole`, but `h3s_inv` does not carry it). (2) An owed request
  goes stale without the shell seeing it: a peer STOP_SENDING makes it unanswerable, its FIN then makes h3 forget it, and
  no `AppEvent` says so (`Aborted(id)` is emitted only on RESET_STREAM). The forgotten stream's credit is re-issued, so a
  peer that opens, stops and finishes requests in each round grows the FIFO by up to `H3_MAX_PEER_STREAMS - 1` per
  round while units pop one: no capacity holds. quiche (`h3::Connection::poll`), hyper's h3 (`accept`) and nghttp3 keep
  the not-yet-handled requests in the stack's per-stream state, bounded by the concurrent-stream limit, and the
  application pulls them; the proposals (interface change) are in the REQ2 report.
- **Catch**: a `server_ok` clause over the history: every `Request` a connection call returns is answered in that
  turn or held in the owed queue, and a held request is answered before its connection is dropped (or its stream is
  reset/stopped by the peer). Verus checks it at every unit body, so a dropped event fails the proof.
