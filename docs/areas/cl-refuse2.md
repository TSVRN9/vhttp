# cl-refuse2: what the refusals excuse

Rows `refusals-why` and `refusals-pending`. No exec code changed.

- `quic::h3s_why::stop_why` asks what `reset_why` asked: a refused response for H3_REQUEST_CANCELLED, and no room for any answer (or a GOAWAY) for H3_REQUEST_REJECTED. `reset_why` is now `stop_why` without H3_NO_ERROR, or
  the client's reset, and means what it did. For h3's own STOP_SENDING the ground comes from its step (`h3_refused`, `stop_code_ok`).
- `master::clogged` has one arm: bytes of a response written and not sent. A GOAWAY that waits excuses nothing (`critic::refusals::lemma_waiting_goaway_rejects`). This asks more of `lives_asleep`, which is not proved:
  `Reply`, `Reset` and `stream_over` no longer rest for a queued GOAWAY. The server's reason is docs/rca/2026-12-26-goaway-holds-replies.md; `held_back` and `home_replies` show `clogged` or `all_busy` where they need it.
  Nothing proves the `stream_over` part by itself.
