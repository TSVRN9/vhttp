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

`TlsApi::lemma_wf` ensures it for every handshake at every moment; `QuicServerApi::lemma_wf` re-exports it, with the received bytes tied to the
connection's CRYPTO streams.

## Work

| # | Piece | State |
|---|---|---|
| 1 | SHA-1 fallback chain (RFC 8446 §4.2.3, §4.4.2.2): a chain without SHA-1 goes first; RCA | done |
| 2 | the refusal rules both ways: accepted implies no rule refuses | done (`rfc8446_hello.rs`) |
| 3 | grammars of the sent messages, and that ours parse to the required content | grammars and round trips done (`rfc8446_sent.rs`) |
| 4 | `SpecHsWire`, `rfc8446_server`, its invariant over `spec_on_crypto` | done (`rfc8446.rs`, `rfc8446_inv.rs`) |
| 5 | the ghost record beside `ServerHandshake`; `tls_step`, `lemma_wf`; `QuicServerApi::lemma_wf` re-exports it | done (`recorded.rs`) |
| 6 | quictls: received bytes are the CRYPTO streams' prefixes; no open connection has bytes TLS left unread | open |
| 7 | every server MUST of RFC 8446, and of RFC 9001 §4 and §8 for TLS: follows from the statement, or why it does not bind | open |

## Decisions

- An invariant over a ghost record, not a theorem over call traces: a caller gets it from `wf`, with no history of its own to keep.
- The record stops at the first alert (RFC 8446 §6.2: nothing more is received).
- Bytes left at Initial or Handshake after its last message, in the call that ends the level, stay unread in TLS; QUIC closes on them
  (RFC 9001 §4.1.3). The statement names them, and piece 6 shows that no open connection has any.
- Received bytes are named by level, not by call, so the statement does not depend on how the stream was cut.
- The record is a ghost field of a wrapper, `recorded::TlsServer`, which is the `TlsApi` implementation: the machine itself knows nothing of it.
