# The burst allowance (RFC 9002 §7.7), 2026-12-22

RFC 9002 §7.7: "Senders MUST either use pacing or limit such bursts. Senders SHOULD limit bursts to the initial congestion
window". This server limits; it has no pacer. RCA: docs/rca/2026-12-22-burst-never-reset.md.

## The rule

- An allowance is `BURST` = 12,000 bytes, the initial window (10 * 1200, §7.2). Every packet in flight that is not a probe
  spends it (`burst_sent`), and `send_room_spec` gives the least of the window's room and the allowance's.
- A new allowance opens, `burst_sent` to 0, in exactly these steps:
  - `on_datagram` recorded a packet: it authenticated, passed the gate, was no duplicate, and its frames were processed.
    `rx_burst_step` states it both ways: 0 if a packet number was recorded, else unchanged.
  - `on_timeout` left the connection Open and declared a loss or a PTO (`burst_timed`, `ld_out::ran_out`): 0, else unchanged.
    A loss time gone stale is only armed again and opens nothing (docs/rca/2026-12-25-burst-for-nothing-lost.md).
  - a key discard (§6.4, `rec_step_discard`), which removes records from flight without an ACK. A server discards in the
    call that processed the packet confirming it, or on completing the handshake, which may be a call that brought no
    packet: TLS read the last of bytes that waited. The master statement
    has that one as `master::completes` (MM-191).
- A datagram that was dropped, a duplicate or forged packet, and an early `on_timeout` open nothing. Anyone can send the
  first three, and the shell chooses when to make the fourth.

## Why it meets the MUST

A burst is what goes out with no delay between packets. Between two events above, at most 12,000 bytes of non-probe
packets go out, whatever the window is and however often the shell polls. That is the RFC's own SHOULD bound.

What the rule does not bound: several datagrams read back to back each open an allowance, so their sends can follow one
another closely. The congestion window still bounds them. An ACK frees what it acknowledges, so a sender with a full
window is clocked by its ACKs; one whose window is mostly free (after idling) sends 12,000 bytes per packet of the peer's.
Only the authenticated peer can cause this, and its reward is packets to itself within its own path's window. A pacer
would spread these; §7.7 makes pacing a SHOULD, not the MUST.

## The limit cannot stop a connection

The gate is live as an invariant of `ConnApi::wf` (`burst_live`): on an Open connection, if the allowance has no room for a
packet of `MAX_DATAGRAM` bytes, a record is in flight. `wf_pn` adds that records are in flight in live spaces only, and
`next_timeout_ok` then gives (`burst_armed`) a space whose loss detection timer `next_timeout` reports, so an ACK or
`on_timeout` is still to come and opens a new allowance. Two exceptions, neither of them caused by the burst limit:
- §8.1's amplification limit has no budget left: the PTO is not armed (§6.2.2.1) and the client's next bytes are awaited.
- a probe is owed: the limit does not gate it, and the next `poll_transmit` that has room for it sends it (`probes_out`).

So data the application hands over needs no allowance of its own: with nothing in flight there is always room for a
packet, and with something in flight an event is to come. The states that could break the invariant:

| state | why it holds |
|---|---|
| key discard | opens a new allowance |
| record evicted for a probe (`free_room_b`) | the table is full (more than one record), so another stays in flight |
| an ACK of the last record | its packet is recorded in the same call; if a later frame fails, the connection closes |
| loss declared (`on_timeout`) | the call that declares a loss opens an allowance; a stale loss time takes no record from flight |
| path added, path validated, active path changed | the stores and `burst_sent` are per connection and unchanged |
| amplification limit | the first exception |

## What others do (read 2026-12-22)

- quinn (quinn-proto/src/connection/pacing.rs, main): a token bucket refilled by elapsed time at 1.25 * window / RTT, its
  capacity between 10 and 256 datagrams. When it blocks, `poll_transmit` sets `Timer::Pacing`, so a wake-up always
  follows. Loss probes skip it.
- quiche (src/recovery/gcongestion/pacer.rs, master): reports a release time for the application to honour rather than
  refusing the send; 10 packets go unpaced at first and again after quiescence (`INITIAL_UNPACED_BURST`).
- ngtcp2 (programmers' guide; lib/ngtcp2_conn.c, main): the application sends up to `ngtcp2_conn_get_send_quantum` bytes
  without spacing, then calls `ngtcp2_conn_update_pkt_tx_time`, whose timer is part of the connection's expiry.

Where quinn and ngtcp2 can hold a send, they arm a timer for it. This server arms none for the allowance; the loss
detection timer takes that part, which is what `burst_armed` proves.
