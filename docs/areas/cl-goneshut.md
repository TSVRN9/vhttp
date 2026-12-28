# `cl-goneshut`: more of `gone_excused` proved (premise `acts_allowed`, row e5-deadlines)

Branch `phase-cl-goneshut`, on `phase-cl-gone`.

## Proved

| Item | What | Where |
|---|---|---|
| 1 | of a connection to one address that a server asked to stop closed (`CONNECTION_CLOSE`, application, `H3_NO_ERROR`) after a packet that did not end it, its client having proved its address: it is kept three PTOs from a time no later than the close (RFC 9000 §10.2, RFC 9114 §5.2) | `gone_stop::lemma_gone_stop`, from `closed_h3::lemma_shut_part` |
| 2 | of a connection to one address whose handshake TLS failed, also in its first datagram, with no ACK, PATH_RESPONSE or retiring NEW_CONNECTION_ID before it, the client's `max_ack_delay` (as TLS had read it) at most 25 ms, no token, nobody asked and no packet number space used up: it is kept three PTOs (RFC 9000 §10.2) | `gone_tls::lemma_gone_tls`; `quictls::qsg::born_rtt::lemma_born_rtt`, `lemma_end_rtt` |

No datagram closes with `H3_NO_ERROR`: HTTP/3's bytes never ask for it (`h3::api_spec::h3_codes`: `own_code` and `lemma_uni_code` now say so), so the unit
that ended the connection was the stopping server's `Part`, which takes no packet. So the packet was there before that unit, and `lemma_kept_else`
gives `lasted_at`. No statement of the master theorem changed and the server did not change.

## Left of the shutdown case

- A shutdown before the handshake is complete sends `APPLICATION_ERROR` in place of the code (RFC 9000 §10.2.3): the acts then do not say which
  unit closed. Still excused.
- A close with any other code after a packet that did not end the connection (HTTP/3 or TLS found the error in what that packet brought, in the same
  unit): `lasted_at` needs the probe timeout the unit left after it heard the packet. Still excused.

## Left of a failed handshake (still excused)

- A packet of the connection carried an ACK, a PATH_RESPONSE or a NEW_CONNECTION_ID that retires (mostly failures in the client's second flight):
  the server's sampled round trip has to be read off the acts for a call that ran TLS; `lemma_end_rtt` covers only a call with none of them.
- The client's `max_ack_delay` is over 25 ms: the server's probe timeout in the Initial and Handshake spaces leaves it out (RFC 9002 §6.2.1), the
  statement's `kept_for` has it. Keeping such a connection longer is lawful (RFC 9000 §10.2 says "at least"), so a change of the server can close this.
- A token came, the server was asked, or a space's packet numbers were used up.

## Checked (item 1)

At 660335fd8: the four shell modules, `shell/act_ok`, `h3/api_spec::{h3_codes,h3_refused,h3_unsaid}`, `quic/h3s_why`, `cargo test --workspace`, the cheap gates.
`carryovers.sh` is red on docs/roadmap.md's `cl-asleep2` row, as it is at the base 739ca1465. Not run: seeds, ct-check, a whole crate.

## Checked (item 2)

At the merge with `cl-goneshut-tls`: `shell/{gone_tls,gone_stop,gone_idle,act_ok}`, `cargo test --workspace`, the cheap gates. The changed `quictls`
modules and their shell users were checked before the merge. Not run: seeds, ct-check, a whole crate.
