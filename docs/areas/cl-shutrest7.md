# cl-shutrest7

Takes over from cl-shutrest6 (`cl-shutrest6.md`). The server did not change.

## A statement change: the period of a datagram that ended a connection

`master::gone_ok` counted three PTOs from the first act that ended the connection, by the acts up to it. An ACK in a later packet of the same
datagram can lower the probe timeout, and the server counts by the lowered one: a test shows 975 ms against 3072 ms
(`quictls` `an_ack_behind_a_superseded_byte_shortens_the_period`). RFC 9000 §10.2 asks for the current PTO and §12.2 for every coalesced packet to be
processed, so the statement was wrong. `gone_ok` also takes `datagram_period_over`, with witnesses that refuse the near cases
(`critic::ended`). `docs/rca/2027-01-01-period-from-before-the-datagrams-ack.md` has what quiche, quinn and ngtcp2 do.

## Taken out of the premise

Two ACK frames of one packet number space in the datagram TLS failed on (`goneshut-acks`): `gone_tls::quiet_end` also takes
`gone_tls_lone::read_last`, which asks nothing of the datagram's earlier packets. Still excused: the last packet before the failure retires
connection IDs, or no packet of an earlier datagram was opened (`closed_tls_born` covers the first datagram).

## A shutdown's close with no room (case 3 of `cl-shutrest4.md`)

Read, not re-proved: most of it is already out. `gone_past::closed_past` takes any close held back from a client that never proved its address,
whatever gave the reason and whenever, so a reason passed over and then a stop is covered where `gone_held::unsent_at` holds of the last packet.
Left, with neither `closed_past` nor `closed_stopped` (which asks `stop_only`): such a life whose last packet is not `took_far` (not the first of
its datagram, or acted on after) or whose frames give a shorter period than the whole packet (`ended_for` below `kept_for`). `closed_led` takes
part of the first.

## Still open

`gone_excused` is still not false at one address.

- The corners above.
- The pump's kept 1-RTT packet (`gone_fed::fed_kept`), untouched.
- `due_at` of an ending connection takes `end_at`: an ACK in a later packet that raises the PTO makes the server's period longer than that.
  Neither tested nor proved.

## For the merge

`critic::clauses::lemma_gone_alive_rejects` takes one more premise, `!datagram_period_over`: the widened `gone_ok` forces it.

## Checked

At 6f946e973: the `shell` modules that changed and their users in one Verus run per seed (rlimit 4, `--no-cheating`), seeds 0 to 4: 1492
verified, 0 errors each, every fn under 8M, the dearest `dgram_order::lemma_moved_ordered` (7.58M). `cargo test -p shell -p quictls` (101
passed), `textgate` and `check-quotes` again on this commit; `proof-callers`, `exec-callers`, `ask-sites`, `gates-wired` and
`stub-gate` at 2ec0574d4. Not run: a whole crate, ct-check, prepush.
