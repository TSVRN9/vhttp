# cl-shake: the handshake's duties (row owes-lift, items (2) and (5))

## Done
`master::lifted` has Duty::Crypto before the handshake is complete for every byte already sent (`crypto_sent`), also while other CRYPTO data is out. The statement
(`asleep_ok`) is unchanged; `under_way` (master/rests.rs) only speaks of more.

- quic: `conn_inv` has `crypto_below(out_log, ctx_h.sent_end)`: no Handshake CRYPTO frame ever sent ends past the sent mark (`api_spec/crypto_log.rs`). It is shown where a
  datagram is recorded (`conn/tx_record.rs`, from the pieces pending before the record), and kept by TLS writes, teardown and key discard.
- quic: `crypt_kept::lemma_hs_sent`: a byte sent, with nothing due, is acknowledged or in a packet in flight.
- shell: `home_crypto::lemma_sent_carried`.

## Left (the row has it)
- A byte never sent while CRYPTO data is out. quic may hold it (`SendStream::lemma_new_held`: 4 pieces under 256 bytes, or 64 acknowledged ranges). `able` has no such excuse, so
  this needs a ruling and a clause like `kept_back`, with a critic.
- Crypto and Probe before the client's first Handshake packet, and item (5) (an Initial ACK's wake, the Initial probe timeout). Both need a LOWER bound on what the
  server counts towards the amplification budget (RFC 9000 §8.1). The shell has only the upper one (`amps.rs` `path_counts`: `recv_sum(t) <= recv_by`). Without it a
  server that counts nothing sleeps lawfully by its own budget and owes by the statement's (`bytes_from`). Commit e910700ab has the first step, proved and then taken out
  for having no caller (`conn_fed::lemma_counted_pipe`, `qsg::feds::lemma_receive_counts`: a `receive` on a held path of a connection neither draining nor closed counts
  the whole datagram). Still to do: `accept`'s datagram, then an induction over the units that relates the path's `recv_sum` to `bytes_from`. Row owes-uncounted (a
  starved turn dropped a datagram uncounted) is closed (docs/rca/2026-12-28-starved-draw-drops-a-datagram.md); row owes-pathless is what is left of it.
- Read, not proved: the Initial probe timeout may also need a "no loss time in any space" guard (RFC 9002 A.8 gives loss times precedence); look before writing the clause.

## Checked at 577532396
quic and shell whole on seed 0; the changed shell modules and their users on seeds 0-4 (at most 3.6M); quic on five seeds before the last merge, which brought only
`conn/stream_count.rs` of phase-srv-int's; `cargo test --workspace`; the text gates of prepush.sh. Not run: mutants and their rekey, shell's whole five seeds, ct-check
(no exec code of this area changed). 577532396 has phase-srv-int b79294b00 merged: quic and shell whole on seed 0 again (at most 7.5M), tests and gates again.
