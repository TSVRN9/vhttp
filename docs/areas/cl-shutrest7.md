# cl-shutrest7

Takes over from cl-shutrest6 (`cl-shutrest6.md`). No file under `master/` differs from the base.

## A server defect: a later ACK shortened the closing period

A close decided after its datagram (TLS's refusals among them) took the probe timeout after whatever ACK came behind the packet that ended the
connection: 975 ms against 3072 ms. `master::gone_ok` counts from that packet. RFC 9000 §10.2 asks at least three PTOs, so the server was changed:
`close_body` takes the longest probe timeout an ACK of the datagram began from, or the current one if longer.
`docs/rca/2027-01-01-period-shortened-by-a-later-packet.md`.

A first answer widened `gone_ok` (24ed0b9f6); it was not accepted and is reverted (434a86727, 6d809a7c3).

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


## Checked

At 08bcfb479, one Verus run per crate and seed (rlimit 4, `--no-cheating`), seeds 0 to 4, every fn under 8M: all of `quic`'s `conn` modules, 1823
verified, 0 errors (dearest `poll_transmit`, 7.55M); the `shell` modules this branch changed and their users, 1488 verified, 0 errors (dearest
`dgram_order::lemma_moved_ordered`, 7.58M). `cargo test -p quic -p quictls -p shell`: 617 passed. `textgate`, `check-quotes`, `proof-callers`,
`exec-callers`, `ask-sites`, `gates-wired`, `stub-gate`, `cost-charge`, `deps-gate` pass. `rfc-quantity` fails on two vouches of `quictls`'s
`allowed_qs_*_err` as it does on the base (d71de3a6e). Not run: a whole crate, ct-check, prepush.
