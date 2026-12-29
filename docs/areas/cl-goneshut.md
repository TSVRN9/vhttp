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

## The arm: what `gone_excused` still excuses at one address

`gone_else_unasked` (a close of ours or of the client's is in the acts, or a reset token; or `unproved` or numbers used up, with `shut_said`) and none
of `closed_by_packet`, `closed_by_server`, `closed_by_stop`, `closed_by_tls`, `closed_held`, `closed_at_birth`, `closed_after`. "Left" includes
every history not marked proved.

| History | State | Where / what is needed |
|---|---|---|
| The client's CONNECTION_CLOSE, or a violation, in the first packet of its datagram, nothing having ended the connection | proved | `closed_by_packet` |
| Our close went out to a proved client after a datagram we sent, nothing having ended the connection before it | proved | `closed_by_server` |
| Our close (any code) to a proved client after a packet that did not end the connection, whose frames gave no shorter probe timeout than the whole packet (no ACK, or one that did not raise it) | proved | `gone_still::lemma_gone_after`, `closed_after` |
| The same with H3_NO_ERROR, whatever the ACK did | proved | `closed_by_stop` |
| An application's close (any code) after that packet, whatever the ACK did | proved | `closed_after`: HTTP/3 closes only once all the frames are taken (quictls `lemma_one_app`, `gone_first::took_whole`, `gone_app`) |
| A transport close of ours after a packet that did not end the connection, with an ACK frame that raised the probe timeout | left | the close is TLS's (`closed_by_tls` covers some), the AEAD limit's or a timer's; `gone_took` keeps only the least of the cuts |
| The closing packet (ours found, or the client's CLOSE) not first of its datagram, as an ACK packet before it in one datagram | left | `gone_took` says nothing of it (`took_last`); needs quictls `lemma_one_heard` for a call that took two packets |
| Bytes for TLS before that packet with no datagram since | left | the same clause |
| That packet asks us to retire connection IDs (`asks_retire`) | left | `told_retire`, see cl-gone.md |
| A close of ours to a client that never proved its address, gone at the packet's time (`gone_still::close_timely`), with the ACK condition or an application's close as above | proved | `closed_after`; `lasted_for` gives the period from the packet, and `close_timely` puts the first end no later |
| The same, the close first going out later (the amplification limit held it) | left | `end_at` counts from the close for a reason that need not close (as row mm-held-close-late) |
| A close held back, then sent when a later datagram made room, for a reason that need not close (`may_close`: a shutdown, a CRYPTO buffer) | open row mm-held-close-late: `gone_ok` is false | see below |
| A close never sent: the packet first of its datagram and last heard, nothing sent or heard after, `ended_for >= kept_for` | proved | `closed_held` |
| A close never sent, otherwise: a later datagram of the client's, a probe or datagram of ours after the packet, `ended_for < kept_for`, a shutdown's close (no `may_close` of a packet) | left | `gone_held`'s argument, over more datagrams; `shut_unsaid` or `lasted_at` |
| Closed in the first datagram but for `closed_at_birth` | left | the born-closed work |
| Numbers used up | left | cl-gone.md |
| A handshake TLS failed, outside `closed_by_tls` | left | `gone_tls` (below) |
| The client's reset token | left | `cl-gone2` |

**A held close that goes out late (open; reproduced on `quic::Connection`, not fixed).** `Lifecycle::enter_closing` sets the deadline, `on_close_sent`
leaves it. A server asked to stop while the amplification limit holds its close starts three PTOs then; a datagram of the client's makes room, the
close goes, and the state still goes at the old deadline (measured: stop at 1 ms, deadline 3.073 s, close sent at 2.973 s, deadline unchanged).
`end_at` counts from the first act after which the connection is `ending`, and for a reason that need not close that is the datagram with the
close, so `gone_ok` is false; `shut_unsaid` asks that nothing was sent. Keeping the state longer is lawful (RFC 9000 §10.2 "at least"), but:

No fix keeps every ensures (row mm-held-close-late). Restarting the deadline breaks `lifecycle::shut_went` (same phase, same deadline). A field of its
own that only delays the drop is no way round: a connection is `Closed` once its closing deadline passed (`on_timeout`, conn/timers.rs), a `Closed` one
has no timer (`v_timers_cover`), and a `Closed` slot is gone when its backlog step ends unless it has a backlog (`units::tail_served`); holding the slot
weakens one of the three. Going to draining after the late close is ruled out too (`transmit_close` ensures `Closing` with its deadline), and a
reason that must close may not be kept longer anyway: `due_at` asks to wake by `end_at`.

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

## Checked (`closed_after`)

`quick.sh shell/{gone_still,gone_idle,act_ok}`, seeds 0-4 of `gone_still` and `gone_idle` by `dev.sh`, textgate, proof-callers. No exec code
changed. Not run: a crate whole.

Checked at ff4b8aa64: `shell/{gone_still,gone_idle,act_ok}`, `cargo test --workspace`, every cheap gate. Not run: a crate whole, ct-check.

`closed_after` with application closes: `quick.sh` on `shell/{gone_app,gone_first,gone_still,gone_idle,gone_stop,act_ok}` and
`quictls/{qsg::heard_one,qsg::cuts,closing_read}`. No exec code changed. Not run: a crate whole.

Checked at 64a1de8d5 (application closes): `shell/{gone_app,gone_first,gone_still,gone_idle,gone_stop,act_ok}`,
`quictls/{qsg::heard_one,qsg::cuts,closing_read}`, `cargo test --workspace`, the cheap gates (`carryovers` red on the `cl-asleep2` roadmap
row, as at the base). Not run: a crate whole, ct-check.

`closed_after` with unproved clients: `quick.sh` on `shell/{gone_still,gone_closed,gone_stop,gone_idle,act_ok}`, seeds 0-4 of the first three by `dev.sh`. No exec
code changed.

Checked at 070c9e067 (timely close to an unproved client): `shell/{gone_still,gone_closed,gone_stop,gone_idle,act_ok}`,
`cargo test --workspace`, the cheap gates. Not run: a crate whole, ct-check.
