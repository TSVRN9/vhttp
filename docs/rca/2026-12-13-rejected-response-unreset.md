# A response the glue refuses leaves its request stream owed forever (2026-12-13, sc-rejected-response)

- **Defect**: `H3ServerG::send_response` (crates/quic/src/h3s_send.rs) returns `Err(SendError::Rejected)` when h3
  refuses the response (`allowed_h3_response_err`: content in a HEAD response, a field section over the peer's
  SETTINGS_MAX_FIELD_SECTION_SIZE, ...) or when it is over what the glue holds at once (`h3s_resp_over`). REQ2's
  ghost `answered` set (ruling REQ2-R4) then counted the stream as answered and the held head went, but nothing
  touched the stream: h3 still let it be answered, the transport never reset it, and the shell (the only caller)
  ignores `Rejected`. The client waits for a response that never comes, and the stream's slot (MAX_STREAMS credit)
  is never returned. The shipped `StaticHandler` triggered it on every HEAD request: it sent its 36-byte body in a
  HEAD response, which h3 refuses (RFC 9110 §9.3.2).
- **Escape**: C34's invariant (`h3s_held_at`) read "every answerable request is held *or answered*". The `answered`
  escape was satisfied by the bare call, whatever its result, so a refused response met every clause; no clause
  related "answered" to anything the peer can observe. `send_response`'s ensures said what a refusal leaves unchanged
  and that it is allowed (`allowed_h3s_send_err`), but not what the request becomes afterwards. The handler's
  contract states only cost and size, so a HEAD response with content was legal for it, and no test sent HEAD.
- **Class**: REFUSED ANSWER WITHOUT TERMINAL ACTION: an interface refuses the application's answer to a request and
  leaves the request stream with neither a response nor a reset, so the peer is owed something nobody will send.
- **Closed by** (proof obligations, no test):
  - `h3s_held_at` loses the `answered` escape: every request h3 lets the application answer (h3 open) is held for
    `next_request`. A request the application answered is no longer answerable: its head went out (`send_response`
    Ok), or the glue cancelled it. `requests_ok` (shell `server_ok`, via `h3s_held_ok`) carries it at every view, so
    an answered-but-owed stream is impossible by proof.
  - `h3s_step_send_response` (fn:send_response, `H3ServerApi`/`QuicServerApi`): a response not refused `Busy` leaves
    `id` not answerable (or h3 closed), and a `Rejected` one to a request h3 let the application answer is a cancel,
    `h3s_cancel_conn`: the transport's `stream_reset(id, H3_REQUEST_CANCELLED)` and `stream_stop_sending(id,
    H3_REQUEST_CANCELLED)`, then the stream's release if h3 let go of it (RFC 9114 §4.1.1).
  - `StaticHandler::respond` ensures an empty body for HEAD (GET's status and headers), so the shipped server no
    longer reaches the cancel on HEAD.
