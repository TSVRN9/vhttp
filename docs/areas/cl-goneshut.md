# `cl-goneshut`: more of `gone_excused` proved (premise `acts_allowed`, row e5-deadlines)

Branch `phase-cl-goneshut`, on `phase-cl-gone`.

## Proved

| Item | What | Where |
|---|---|---|
| 1 | of a connection to one address that a server asked to stop closed (`CONNECTION_CLOSE`, application, `H3_NO_ERROR`) after a packet that did not end it, its client having proved its address: it is kept three PTOs from a time no later than the close (RFC 9000 §10.2, RFC 9114 §5.2) | `gone_stop::lemma_gone_stop`, from `closed_h3::lemma_shut_part` |

No datagram closes with `H3_NO_ERROR`: HTTP/3's bytes never ask for it (`h3::api_spec::h3_codes`: `own_code` and `lemma_uni_code` now say so), so the unit
that ended the connection was the stopping server's `Part`, which takes no packet. So the packet was there before that unit, and `lemma_kept_else`
gives `lasted_at`. No statement of the master theorem changed and the server did not change.

## Left of the shutdown case

- A shutdown before the handshake is complete sends `APPLICATION_ERROR` in place of the code (RFC 9000 §10.2.3): the acts then do not say which
  unit closed. Still excused.
- A close with any other code after a packet that did not end the connection (HTTP/3 or TLS found the error in what that packet brought, in the same
  unit): `lasted_at` needs the probe timeout the unit left after it heard the packet. Still excused.

## Checked (item 1)

At 660335fd8: the four shell modules, `shell/act_ok`, `h3/api_spec::{h3_codes,h3_refused,h3_unsaid}`, `quic/h3s_why`, `cargo test --workspace`, the cheap gates.
`carryovers.sh` is red on docs/roadmap.md's `cl-asleep2` row, as it is at the base 739ca1465. Not run: seeds, ct-check, a whole crate.
