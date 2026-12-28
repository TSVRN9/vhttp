# SETTINGS before the client's Finished (0.5-RTT), 2026-12-22

Row: rfcgap-settings-wait. RFC 9114 §7.2.4.2: "Endpoints MUST NOT require any data to be received from the peer prior to
sending the SETTINGS frame; settings MUST be sent as soon as the transport is ready to send data." A server's transport is
ready once its Finished is sent: RFC 8446 §4.4.4 lets it send application data then, and RFC 9001 §5.7 only forbids it to
*process* 1-RTT packets before the handshake completes. Today `complete` opens the 1-RTT level for both directions at once.

## The send-only level

`Connection::live(OneRtt)` keeps its meaning: the handshake is complete, so 1-RTT packets are opened, acknowledged and
timed. A second predicate, `tx_live(k)`, says that a packet of space `k` may be sent:

- `tx_live(Initial)` and `tx_live(Handshake)` are `live`.
- `tx_live(OneRtt)` is `complete`, or the send-only level is open.

The level opens in `poll_transmit`, never closes while the connection is Open, and becomes the full level at completion. It
opens when the connection is Open and not complete, holds the client's transport parameters and its stream table, and every
byte of our Handshake CRYPTO stream has been sent at least once (some was written, none is unsent). TLS writes that stream
in one piece that ends with Finished (`theorem_flight_order`), so this is "our Finished is sent" (RFC 8446 §2). The check
runs first in `poll_transmit`, so the level opens at the first call after the one that built the last of the flight.

An early 1-RTT data packet goes alone in its datagram. A close's goes with the long-header ones: before completion the
path's Destination Connection ID is the client's Source Connection ID (`wf_solo`), so P6 holds. It is never padded.

No new field: `hs_done` (HANDSHAKE_DONE: not due, owed, sent, acknowledged) gains the state "send-only 1-RTT", between "not
due" and "owed". `tx_live(OneRtt)` is `hs_done` past "not due". The state and its lemmas go in `conn/half_rtt.rs`.

## What is sent there

Whatever the streams hold. Before completion that is h3's control stream with SETTINGS, and nothing else: no 1-RTT packet
was opened, so there is no request to answer, no ACK, flow-control or CID frame to send. We send no QPACK stream (no
dynamic table). HANDSHAKE_DONE and NEW_CONNECTION_ID stay at completion, PATH frames need `complete` already, and
CONNECTION_CLOSE goes in a 1-RTT packet too, beside the Initial and Handshake ones (RFC 9000 §10.2.3,
docs/rca/2026-12-28-close-without-1rtt-before-completion.md).

h3 itself starts earlier still: `start` only queues the preamble on stream 3, so the glue calls it once the stream table
exists and allows our three unidirectional streams (`h3s_can_start`). A peer that allows fewer is refused at completion, as
before. The queue waits for the level, not h3 for the client.

## Rules of the space before completion

| rule | how |
|---|---|
| RFC 9000 §8.1, three times the bytes received | unchanged: one budget per datagram on the path, whatever its packets |
| RFC 9001 §5.7, no 1-RTT packet opened | unchanged: `gate_keys`, the stash and `on_packet` read `live`, not `tx_live` |
| RFC 9002 §6.2.1, no 1-RTT PTO before confirmation | unchanged: `rec_due` reads `live`; at completion the timer runs from `last_sent` |
| loss of an early packet | found by that PTO, or by the ACKs that arrive after completion |
| RFC 9002 §6.4, key discard | Initial and Handshake as today; the 1-RTT records stay in flight across completion |
| RFC 9001 §6.1, no key update before confirmation | unchanged: `qs_may` reads `live` |
| RFC 9002 §7, window | unchanged: the early packet spends it like any other |

## The burst allowance

`burst_armed` proves that a spent allowance (RFC 9002 §7.7) always has a loss timer to reopen it. It rests on "a record in
flight is in a live space", which an early 1-RTT record breaks: it has no timer until completion. The proof is kept, not
weakened, by three changes:

1. `burst_ok` asks for a record in flight in Initial or Handshake, or in 1-RTT once the handshake is complete (`rec_timed`).
2. An early 1-RTT packet is built only while the allowance has room for two datagrams, so it never spends the last of it.
3. `rs_evict` takes a 1-RTT record first when there is one, so making room for a probe never removes the last timed record.
   After completion Initial and Handshake hold no records, so the order changes nothing there.

## Steps, each mergeable alone

1. The start gate: `h3s_can_start` in place of "1-RTT live" in `start_h3`, `h3s_start_ok` and `h3s_ensures_pump`.
2. `burst_ok` over timed records, and the eviction order.
3. `tx_live`, the opening in `poll_transmit`, `stream_fits` over `tx_live`: a `poll_transmit` that returns None has left no
   owed stream frame that fits, SETTINGS included. This closes the row.
