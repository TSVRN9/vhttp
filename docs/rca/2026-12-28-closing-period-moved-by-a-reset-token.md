# A reset token could move the end of a closing period

- **Defect**: a Closing connection that hears the client's reset token drains (`Connection::drain_on_reset`, RFC 9000 §10.3.1), and
  `Lifecycle::enter_draining` set the deadline to three PTOs from that datagram, whatever the closing period had promised. Nothing kept the new end
  from being before the old one (the PTO was only known not to grow after Open). No run shows an early drop: it takes a PTO that shrank while
  closing. Fixed: the later of the two ends stays.
- **Escape**: the statement. `master::gone_kept` and `gone_took` let a state go at any time once a datagram with a reset token had come, and
  `shell::gone::kept_till` set the deadline aside for one, so no proof had to say where the end went.
- **Class**: a transition between two states that share a promise (RFC 9000 §10.2: closing and draining together last three PTOs) was stated to set
  its own end, not to keep the one before.
- **Catch**: `quic::lifecycle::shut_went` says the deadline of a Closing connection that comes to drain does not move back; `shell::gone::kept_till`
  asks it of every Closing or Draining view.
- **Statement**: `master::gone_kept` and `gone_took` no longer have the reset-token disjunct.
- **Evidence**: with `enter_draining` as before, `shut_went` is not provable for `drain_on_reset` (no fact bounds the old deadline by the new one).
- **Superseded**: the fix above still moved the end later. docs/rca/2026-12-28-reset-moved-the-end.md (the end is unchanged) replaced it.
