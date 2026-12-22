# Area: handshake and keys (phase-cl-halfrtt)

The TLS 1.3 server handshake as QUIC sees it, from the first Initial to key discard and key update: crates/tls, quictls, quic.

## End state

One theorem over a connection's run (shell `server_ok_run`, beside `handshakes_ok`): a conjunct `keys_ok` that says, for every
prefix of the run,

1. which keys: the Handshake and 1-RTT keys held are those TLS's `Secrets` events gave, the Initial ones come from the
   client's first Destination Connection ID, and each keeps its value while it is held, but for a 1-RTT key update;
2. when: a key exists from its event until its space is discarded, and never comes back;
3. what they protect: a packet sent in space k is sealed under k's key of that time, Initial and Handshake CRYPTO bytes are
   TLS's bytes of their own level, and packets under one key stay below the AEAD's limits;
4. what the peer has proved: nothing sent before the client's Finished answers a request; 1-RTT packets are opened only once
   TLS verified that Finished (`qs_complete_ok`, `theorem_complete_iff_finished`).

Three times of the 1-RTT level stay apart: the keys exist (our flight is built), 1-RTT packets go (`tx_open`, the flight is
sent), 1-RTT packets are opened (`live`, the client's Finished is verified). docs/design/half-rtt.md.

## Work, in order

| # | piece | rows | state |
|---|---|---|---|
| 1 | send-only 1-RTT level from our Finished | rfcgap-settings-wait | proved, checks running |
| 2 | an owed HANDSHAKE_DONE goes out: completion owes it, a `None` leaves none that fits | dq-handshake-done | written |
| 3 | Initial and Handshake keys stop at 2^23 packets | dq-aead-limit-hs, bind-4d, req-4d | next |
| 4 | key order over packet numbers across a connection's life: `lemma_kp_order` (p4d_order.rs) carried by every step | req-4d | |
| 5 | key provenance and constancy in the quictls API | the QT gap of quictls api.rs | |
| 6 | CRYPTO bytes at their own level, over the log | dq-crypto-level | |
| 7 | key selection without branches on unauthenticated bits, a CT root | dq-keyphase-timing, req-9t3 | |
| 8 | `lemma_key_step` over every step, `keys_ok` in the shell's run | the end state | needs 4 and 5 |
| 9 | a checked scope for RFC quotes | rca-rfc-scope | tools only |

## Built on, not redone

- phase-cl-live: `qs_complete_ok`, `qs_keys_discarded`, `v_done_step` (pieces 2, 5 and 8 state over them once merged).
- phase-cl-membound: `crypto_write` keeps TLS's bytes exactly and in order (cat-C15-crypto-write; piece 6).
- mem-tls-close is closed (`feed_tls_post`).

## Decisions

- Piece 3 closes at the limit instead of proving it unreachable: the 10 s handshake deadline bounds time, not a rate, and no
  model here gives packets per second. The cap goes on the space's packet number, which counts at least the packets sealed.
