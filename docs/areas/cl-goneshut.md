# `cl-goneshut`: more of `gone_excused` proved (premise `acts_allowed`, row e5-deadlines)

Branch `phase-cl-goneshut`, on `phase-cl-gone`.

## Proved

| Item | What | Where |
|---|---|---|
| 1 | of a connection to one address that a server asked to stop closed (`CONNECTION_CLOSE`, application, `H3_NO_ERROR`) after a packet that did not end it, its client having proved its address: it is kept three PTOs from a time no later than the close (RFC 9000 §10.2, RFC 9114 §5.2) | `gone_stop::lemma_gone_stop`, from `closed_h3::lemma_shut_part` |
| 2 | of a connection to one address whose handshake TLS failed, also in its first datagram, with no ACK, PATH_RESPONSE or retiring NEW_CONNECTION_ID before it, the client's `max_ack_delay` (as TLS had read it) at most 25 ms, no token, nobody asked and no packet number space used up: it is kept three PTOs (RFC 9000 §10.2) | `gone_tls::lemma_gone_tls`; `quictls::qsg::born_rtt::lemma_born_rtt`, `lemma_end_rtt` |
| 3 | of a connection to one address whose close for a `may_close` packet the amplification limit held back (first packet of its datagram, the last an open connection did, nothing sent and nothing heard after, the address never proved, `ended_for >= kept_for`): it is kept three PTOs (RFC 9000 §10.2, §8.1) | `gone_held::lemma_gone_held`, `amps`, `amps_named` |

The server changed for item 3: it validates the path on a Handshake packet it opens also when that packet closes the connection (RFC 9000 §8.1;
`docs/rca/2026-12-28-close-held-on-the-closing-handshake-packet.md`, test `quic/tests/closing_packet.rs`).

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

## Left of a close to an unproved client (still excused)

- The client sent another datagram after that one, or the held close went out later.
- A probe or any datagram was sent after the packet.
- A close that did go out to an unproved client (`closed_by_server` asks `!unproved`).
- A held close for a shutdown, not for a `may_close` reason.
- `ended_for` shorter than `kept_for`.

Seen, not looked into: a Handshake CRYPTO frame at offset 2^40 left the connection open; RFC 9000 §7.5 may ask for `CRYPTO_BUFFER_EXCEEDED`.

## Checked (item 1)

At 660335fd8: the four shell modules, `shell/act_ok`, `h3/api_spec::{h3_codes,h3_refused,h3_unsaid}`, `quic/h3s_why`, `cargo test --workspace`, the cheap gates.
`carryovers.sh` is red on docs/roadmap.md's `cl-asleep2` row, as it is at the base 739ca1465. Not run: seeds, ct-check, a whole crate.

## Checked (item 2)

At the merge with `cl-goneshut-tls`: `shell/{gone_tls,gone_stop,gone_idle,act_ok}`, `cargo test --workspace`, the cheap gates. The changed `quictls`
modules and their shell users were checked before the merge. Not run: seeds, ct-check, a whole crate.

## Checked (item 3)

At 95777747e: `quick.sh` on `shell/{gone_stop,gone_idle,gone_held,act_ok,blind,gone_told,amps,amps_low,amps_named,theorem,reaches,compose,drain_told}`
and `quic/conn::{rx_gone,rx_ev}`, `cargo test --workspace`, the cheap gates but `proof-callers`. It is red on `lemma_born_rtt`,
`lemma_born_kept_view` and `lemma_born_pto`, as at `phase-cl-gone` 23396c974 (`cl-gone2`'s; its 9cf267474 reports them removed or used).
Not run: seeds of the whole crates (`gone_stop`: seeds 0-4 by dev.sh before its last split, 0, 1, 3 after), ct-check.

## Merged with `cl-gone2` (9cf267474) and `cl-goneids` (892233f45)

At 0aa4e402a `gone_excused` is `!one_address`, or (`gone_else_dry` or `failed_shut`) and none of `closed_by_packet`, `closed_by_server`,
`closed_by_stop`, `closed_by_tls`, `closed_held`, `closed_at_birth`. Checked there: 19 shell modules of the merge by `quick.sh`,
`cargo test --workspace`, every cheap gate (`proof-callers` green again). Not run: a crate whole, seeds, ct-check.

## A failed path is no excuse at one address

`gone_excused` lost `failed_shut` and the unanswered PATH_CHALLENGE of its reasons: quic sends none to a client on one path until something on it
was answered (`Paths::may_ask`, kept by `Paths::wf`), so a connection to one address never asks (`gone_unasked`). No exec code changed.

Left of `gone_excused` for one address: a close by either side that no proved case covers, the client's reset token (`cl-gone2`'s), and a close of
ours that never went (a client that never proved its address, or packet numbers used up).

Checked: `quic/{path,conn::cids,api_spec::conn_paths}`, `shell/{gone_unasked,gone_idle,act_ok,gone_pn}`, seeds 0-4 of `gone_unasked` and
`gone_idle` by `dev.sh`, `cargo test --workspace`, every cheap gate. Not run: a crate whole, ct-check.
