# A client's packet turned the keys of a connection that was over (cl-ensures4, 2026-12-25)

- **Defect**: a datagram for a closing connection was still decrypted with the 1-RTT keys before quic dropped its packets, and a packet in the client's next key phase turned the connection's keys. RFC 9001 §6.2 has
  the peer's update when "a packet is successfully processed using the next key and IV", and a closing connection processes none (RFC 9000 §10.2.1). It does not record their numbers either, so the next packet
  was decoded against a largest number that was not the largest opened. A client that follows the RFC could read the close all the same; the statement over the lives could not be made of closes, and each
  datagram cost an AEAD call whose result was thrown away.
- **Escape**: `rx_of` gated the 1-RTT keys on the handshake alone (§5.7). What quictls said of the key generation (`updates_by`), and `gens_led` of the master statement, left out connections that were over: the
  exception hid it. Found closing row mm-close-gen.
- **Class**: C12, as docs/rca/2026-12-24-update-after-the-end.md: a permission of an open connection left standing after its end.
- **Fix**: `opens_1rtt` (quic `api_spec/pipe_step.rs`): the 1-RTT keys open packets while the handshake is complete and the connection is open. The comparison with the Stateless Reset tokens stays: a packet not
  opened is one that "cannot be decrypted" (RFC 9000 §10.3.1). The datagram is counted and answered as before, which never read a packet.
- **Catch**: `rx_logged` (quictls) and `updates_by` say of every step, whatever becomes of the connection, that the generation moves only with a packet in the log or of the datagram; `gens_led` asks B4 of every
  datagram, closes too (`critic::sealed::lemma_other_generation_rejects`).
- **Evidence**: with the gate as it was, `lemma_dgram_log` fails: it has `ks[2] is Some ==> Open` as a requires, and the receive could not meet it.
- **Sweep**: the other keys. Initial and Handshake packets still open on a closing connection: no key moves with them, and no packet is processed. Our own update asks for an open connection already.
