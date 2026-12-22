# Area cl-duvetquic: the RFC text itself, for QUIC and TLS

Goal: every MUST of RFC 8446, 9000, 9001 and 9002 has a proved statement as strong as the sentence, or a true exception;
`tools/duvet-open.txt` holds none of theirs; `docs/requirements.md` reads as a proof index.

## Order

1. Citation audit. Every citation and exception read again as an adversary: does the cited ensures imply the sentence over
   the whole connection, on the path the shipped server runs? A weak one is proved, a wrong exception removed, a gap in
   another area becomes a row there.
   First pass done 2026-12-22, by reading alone: RFC 9000, 9001, 9002 and 8446 each read by a reviewer that did not write
   the citations. One pattern: a leaf fn's ensures is exact and the connection's relation (`conn_step_*`) drops it. The
   27 `dq-*` rows after `dq-9846-legacy-version` hold it, bugs first; the requirement rows they contradict are open.
   Fixed: the peer's ACK Delay was used without its ack_delay_exponent (RFC 9000 §19.3).
   In work on branch `area-frames`: the lifts of the frame effects, acknowledgments, address validation, flow control
   limits, challenge data, spin bit, connection IDs and transport parameters to `conn_step_*` and `conn_inv`.
2. `dq-df`: done, `Server::boot` refuses to run without the DF bit.
3. RFC 9846 (below): `dq-9846-legacy-version`, then its other new sentences.
4. The `dq-*` rows. Done: what a received frame does (`dgram_fx`), what is sent (`acks_told`, `within_limits`,
   `sends_bounded`, `conn_chals_by`, `conn_spin_by`, `dcid_unshared`), TLS's parameters and extensions. Next: the MAX_* frames raise
   the send limits (`dq-frames-processed`), up to `may_send` and `may_send_all` of docs/master-theorem.md (B9); `dq-ctrl-out`
   and the rest of B10; then `dq-kp-dropped-trigger`, `dq-evict-as-lost`, `dq-second-probe`. `dq-migrate-zero-cid` waits for a
   ruling: its fix weakens `cid_reuse_ok`. ptoloss has `dq-pto-no-room` and `dq-pto-step`.
5. requirements.md: each `proved:` names the statement the audit found to carry the row.

## Errata (read 2026-12-22, rfc-editor.org)

None contradicts the code.

| Erratum | Rule | Code |
|---|---|---|
| 9000/6811 | the first NEW_CONNECTION_ID has sequence 1 without preferred_address | `LocalCids::new` (`next_seq_spec() == 1`); we send no preferred_address |
| 9000/9281 | packet number size: 2^n > 2d, also at powers of two | `pn_len_ok` transcribes the prose, not Appendix A.2 |
| 9000/8240 | CONNECTION_CLOSE alone is not in flight | `tx_record::in_flight` |
| 9000/7365 | RETIRE_CONNECTION_ID is 1-RTT only | `frame_permitted` |
| 9000/7578 (held) | Version Negotiation sets 0x40 | `spec_vn_bytes`, first byte 0xc0 |
| 9000/7861 | only a token identifiable as a Retry token is INVALID_TOKEN | `initial_ok`: a stale token of ours is refused with nothing sent |
| 9002/7539 | rttvar before smoothed_rtt | `rtt_update` reads the old `smoothed` for both |
| 9002/9169 | an unset loss time never wins the minimum | `rfc_loss_time`: `None` is not zero |
| 8446/8423, 5682 | shorter extension vectors | `rfc_ch_ext_block` has floor 0; we send no CertificateRequest |

RFC 9001's, and the others of RFC 8446, change no rule for a server. RFC 9221 and 9287 have none.

## Extensions not offered

- RFC 9221: we send no max_datagram_frame_size, so no DATAGRAM frame is sent, and one received is an unknown frame type
  (FRAME_ENCODING_ERROR, RFC 9000 §12.4). RFC 9221 §3 asks PROTOCOL_VIOLATION of an endpoint that knows the extension.
- RFC 9287: we neither send nor understand grease_quic_bit: ignored as an unknown transport parameter, and the QUIC bit
  is always 1 in what we send and required in what we accept.

## RFC 9846 obsoletes RFC 8446

Same protocol and version number, some requirements tightened. New for this server: a legacy_version other than 0x0303 is
protocol_version (§4.2.2; we refuse only up to 0x0300: row `dq-9846-legacy-version`); no key share is reused across
connections (§4.3.8). The specification file stays RFC 8446 until the citations are moved in one step.
