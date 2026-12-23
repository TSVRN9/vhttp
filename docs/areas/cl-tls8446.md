# cl-tls8446: the TLS 1.3 server handshake is RFC 8446's

Clause C of the master theorem. Owner of `crates/tls`; halfrtt owns the handshake as QUIC sees it, live the master theorem.

## What was proved before

`ServerHandshake::on_crypto` equals `spec_on_crypto` (server.rs), exactly, and every alert is one `rfc_server_abort` (rfc_scope.rs) allows.
Both are stated over `SpecServerHs`, the machine's own fields, one call at a time. Missing:

- no statement over a whole handshake's bytes: a reader must trust `spec_step`'s bookkeeping (transcript, `client_vd`, phase);
- the alert rules go one way only: nothing says that what a rule refuses is never accepted;
- what we send is given by our serializers (`spec_*_bytes`), not by the RFC's grammar read back from the bytes.

## The statement

`SpecHsWire` (new, `rfc8446.rs`) is what crossed the TLS boundary: the CRYPTO bytes received and sent per level, the secrets handed to QUIC,
the client's transport parameters, the random bytes drawn for the flight, and the outcome (open, done, alert). `tls_step` only appends to it.
`rfc8446_server(cfg, tp, w)` reads `w`, the configuration and nothing else:

- in: the messages are framed from the received bytes; a message is refused exactly when a rule refuses it, with an alert of such a rule;
- out: each sent message, parsed by the RFC's grammar, has the content the RFC asks for;
- the transcript is the wire bytes in order (`message_hash` for ClientHello1), and the secrets, CertificateVerify and Finished are over it.

`TlsApi::lemma_wf` ensures it for every handshake at every moment; `QuicServerApi::lemma_wf` re-exports it and ties the record to the wire both
ways: `v_tls_fed` (received: the CRYPTO bytes that arrived), `v_tls_sent` (every CRYPTO frame ever sent), `v_tls_going` (an open connection has
no alert, no unread byte and the whole flight). `theorem_run_rfc8446` states clause C over any run of calls, for the master theorem's fold.
`docs/rfc8446-server.md` goes through every MUST of RFC 8446, and of RFC 9001 §4 and §8, and says where it is met or why it binds nothing.

## Work

| # | Piece | State |
|---|---|---|
| 1 | SHA-1 fallback chain (RFC 8446 §4.2.3, §4.4.2.2): a chain without SHA-1 goes first; RCA | done |
| 2 | the refusal rules both ways: accepted implies no rule refuses | done (`rfc8446_hello.rs`) |
| 3 | grammars of the sent messages, and that ours parse to the required content | grammars and round trips done (`rfc8446_sent.rs`) |
| 4 | `SpecHsWire`, `rfc8446_server`, its invariant over `spec_on_crypto` | done (`rfc8446.rs`, `rfc8446_inv.rs`) |
| 5 | the ghost record beside `ServerHandshake`; `tls_step`, `lemma_wf`; `QuicServerApi::lemma_wf` re-exports it | done (`recorded.rs`) |
| 6 | quictls: received bytes are the CRYPTO streams' prefixes; no open connection has bytes TLS left unread; the packet keys are the record's secrets (`qs_slots_ok`) | done (`qsg/rx.rs`, `qsg/kp.rs`) |
| 6b | the bytes TLS sent are those QUIC sends: no `Send` is dropped while the connection is open, and every CRYPTO frame carries them | done (`qsg/out.rs`; quic: `spaces_kept`, `open_kinds.rs`) |
| 6c | the transport parameters QUIC uses are those of the handshake, both sides' | done (`tp_told`; `qsg_tp_ok`) |
| 6d | QUIC takes the handshake for complete exactly when TLS has verified the client's Finished | done (`v_tls_going`, `done_kept`) |
| 6e | the code TLS ends the handshake with is the one the connection closed with | done (`v_tls_failed`, `alert_closed`) |
| 6f | the keys of a level that ended are gone, and the close and HANDSHAKE_DONE rows cite what proves them | done (`v_keys_dropped`) |
| 6g | no open connection had a CRYPTO byte arrive at a level past what TLS read when it ended | done (`v_ended_at`, `ended_ok`) |
| 6h | a `poll_transmit` that sends nothing leaves no CRYPTO byte that could go | done (`v_crypto_out`) |
| 6i | no ClientHello without TLS 1.3, or without transport parameters, is accepted; an older one ends in protocol_version | done (`rfc_quic_hello_ends`) |
| 7 | every server MUST of RFC 8446, and of RFC 9001 §4 and §8 for TLS: follows from the statement, or why it does not bind | done (`docs/rfc8446-server.md`) |
| 8 | next to it: the peer's second key update is refused only while no packet of the phase is acknowledged (RFC 9001 §6.2); RCA | done (`acks_from`) |
| 9 | next to it: over the connection's life, higher packet numbers go with the same or newer keys, each phase's of TLS's secrets (RFC 9001 §5.5, §6.1, §6.4) | done (`v_keys_ordered`) |
| 10 | next to it: completing the handshake resets the PTO and loss timers (RFC 9002 §6.2.2) | done (`rec_completed`) |
| 11 | next to it: a key phase's receive keys are chosen without a branch on the packet (RFC 9001 §6.3), and the choice is charged | done (`open_sel_ct`) |
| 12 | next to it: a packet out of the keys' order is KEY_UPDATE_ERROR whichever of the two came first (RFC 9001 §6.4) | done (`kp_late`) |

## Decisions

- An invariant over a ghost record, not a theorem over call traces: a caller gets it from `wf`, with no history of its own to keep.
- The record stops at the first alert (RFC 8446 §6.2: nothing more is received).
- Bytes left at Initial or Handshake after its last message, in the call that ends the level, stay unread in TLS; QUIC closes on them
  (RFC 9001 §4.1.3). The statement names them, and piece 6 shows that no open connection has any.
- Received bytes are named by level, not by call, so the statement does not depend on how the stream was cut.
- `v_tls_sent` is over the log of datagrams, not over the send buffer, so nothing in quic between the buffer and the packet is trusted.
- After an alert the record holds the bytes up to the call that raised it, that one included (`tls_heard`).
- quinn, quiche and ngtcp2 leave TLS to a library, so rustls (0.23.45, read) is the one compared. It checks each message against its own state
  and states no list of what a server must refuse, so there was no form to copy. After a HelloRetryRequest it checks that the second ClientHello
  gives the same suite (`server/hs.rs:481`) and has the share asked for (`server/tls13.rs:234`); we compare all that RFC 8446 §4.1.2 does not
  except. A handshake message cut by a key change is an error in both (`check_aligned_handshake`; here `rfc_levels_read`).
- `v_keys_ordered` numbers the key phases by a ghost count in `SpecKeyPhase` and keeps the packets opened and sealed beside it, so a duplicate
  or reordered datagram is covered without a history the caller holds. The numbers sealed are tied to the log of datagrams (`kp_logged`).
- The record is a ghost field of a wrapper, `recorded::TlsServer`, which is the `TlsApi` implementation: the machine itself knows nothing of it.
