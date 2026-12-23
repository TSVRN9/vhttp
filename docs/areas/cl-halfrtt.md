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

## State at the stop (2026-12-23)

Closed: rfcgap-settings-wait, bind-4d, req-4d, dq-handshake-done, dq-crypto-level, dq-aead-limit-hs, dq-keyphase-timing,
cat-C15-crypto-write, rca-rfc-scope, mem-tls-close. Checked with scripts/ready.sh on 19ae6c22.

Open:

- req-9t3 (timing rows).
- The keys part of the master theorem (phase-cl-live: docs/master-theorem.md, rows B1, B2, B4, B5, C1, C2, C4): the connection's
  log holds packets opened and refused, TLS calls and keys, but it is not yet mapped to that file's `Act`s, and the keys of
  packets sent are not yet tied to the log.
- The merge with phase-cl-live (4aae4d958): saved unfinished in a7c47b584 and undone by the commit after it. Its message says
  what is resolved and what fails (quictls keys_run.rs and qsg/ops.rs, the shell, 36 mutant patches).
- Near the cap, 80 to 85% of 8,000,000 in the fast loop: shell timer_unit, part, ev_send and lemma_run_ready, quic
  on_gated_one_b and add_spaces_b.

## Built on, not redone

- phase-cl-live: `qs_complete_ok`, `qs_keys_discarded`, `v_done_step` (pieces 2, 5 and 8 state over them once merged).
- phase-cl-membound: `crypto_write` keeps TLS's bytes exactly and in order (cat-C15-crypto-write; piece 6).
- mem-tls-close is closed (`feed_tls_post`).

## Decisions

- Piece 3 closes at the limit instead of proving it unreachable: the 10 s handshake deadline bounds time, not a rate, and no
  model here gives packets per second. The cap goes on the space's packet number, which counts at least the packets sealed.
