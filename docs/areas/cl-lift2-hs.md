# cl-lift2-hs: the handshake duties of row owes-lift

## Done
`master::lifted` has Duty::Crypto before the handshake is complete also for a byte never sent while other CRYPTO data is out, as long as nothing can
hold it (`crypto_unheld`, master/rests.rs): 256 bytes or more of the level were never sent, and no ACK frame received names a CRYPTO packet of it.
That is the server's first flight before the client's first ACK of it. The statement (`asleep_ok`) is unchanged; `lifted` only speaks of more, and
`critic::rests_begun::lemma_waited_unasked_rejects` takes any `under_way` duty, so it refuses a server that sleeps on such a byte.

- quic: `ctx_sound` also says that a live Handshake context is flushed, has no flow control and holds at most `CRYPTO_SEND_CAP`;
  `crypt_kept::lemma_hs_fresh`: with nothing due and `FLOOR` bytes unsent, the client acknowledged some byte.
- shell: `home_crypto::lemma_byte_unheld`, `lemma_low_named`.

## Left
- A byte never sent once a CRYPTO packet was acknowledged, or with fewer than 256 left. quic may hold it behind 4 short pieces or 64 ranges
  (`SendStream::lemma_new_held`). `able` has no such excuse, so it needs a ruling and a `kept_back` of CRYPTO frames. The proof then needs of quic,
  for the Handshake context, what `streams::told` has of a stream: each of the 4 places holds a piece that was sent as a frame (`cuts_said`), and a
  byte whose acknowledgement recovery reported is `ackd` (`tx_known`). `conn_crypt` has only the other direction (`low_heard`).
- Crypto and Probe before the client's first Handshake packet, and an Initial ACK's wake and the Initial probe timeout: unchanged from
  docs/areas/cl-shake.md. They need that a path counts at least `bytes_from`; row owes-uncounted, which stood before it, is closed.

## Checked
quic and shell whole on seed 0 (`scripts/quick.sh`; dearest `quic::conn::Connection::rewrite_stale` 7,524,521 and
`shell::critic::goodbye::lemma_period_over` 7,816,231, neither edited here; not measured on the base). The cheap gates of prepush.sh. Not run: seeds 1-4
of the changed modules to the end, `cargo test`, ct-check (no exec code changed), mutants.
