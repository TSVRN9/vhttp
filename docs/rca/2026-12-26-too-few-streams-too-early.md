# H3_GENERAL_PROTOCOL_ERROR with no handshake behind it (MM-173, cl-redteam, 2026-12-26)

- **Defect**: of a close with H3_GENERAL_PROTOCOL_ERROR the proved clause (`app_known`) asked that the client allow fewer than three streams, and not that the handshake was complete. A ClientHello's transport parameters are anybody's until
  the client's Finished is verified, so a server that ended a connection for them earlier met what is proved. `may_close`, which is not proved, had the condition as `hs_complete`: TLS is complete now, which refuses the close of
  a server whose TLS failed on the client's bytes after the handshake.
- **Escape**: the arm was named open (row `mm-close-hsdone`): quictls did not say that TLS was complete when 1-RTT keys live. It was in the glue's private invariant all along (`done_told`), and MM-172 brought it into `qs_inv`.
- **The same again (MM-174)**: H3_CLOSED_CRITICAL_STREAM for the client's STOP_SENDING on our control stream was proved without that the server had opened it (row `mm-close-refused`). HTTP/3 closes for what it read only once it
  started, and it starts by writing SETTINGS: `closed_for` (quictls) says `started`, a started HTTP/3 stays so (`told::lemma_told`), and what it wrote is in the life's `out` (`grounds::began_so`). Refused by
  `critic::closes::lemma_unwritten_refused_rejects`.
- **Class**: C6. An open arm whose missing fact an invariant of the layer below already had.
- **Fix**: `app_may` asks `tls_over`: TLS answered `Complete`, by then. The open arm of `app_known` is gone.
- **Proof**: HTTP/3's start gate closes only with 1-RTT live, and `few_uni` (quic) now says so; `log_few` (quictls) turns it into TLS's answer with `done_told`; `closed_h3::lemma_few_judged` says it of the acts.
- **Catch**: `closes_known` is a conjunct of `accounts_proved`.
- **Evidence**: `critic::closes::lemma_few_streams_early_rejects`, `quic::api_spec::credit::lemma_few_uni_early_rejects`. `lemma_app_groundless_rejects` lost its premise about this code.
