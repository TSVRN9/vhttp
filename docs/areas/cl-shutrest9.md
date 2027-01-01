# cl-shutrest9

Takes over from cl-shutrest8 (`cl-shutrest8.md`). No file under `master/` differs from the base.

## Taken out of the premise, in part

`gone_fed::fed_kept` excused every 1-RTT packet whose last act before it, loss recovery's aside, was bytes for TLS. That took in the usual
packet of a datagram that follows the one completing the handshake in the same clock read. It now asks also that no datagram came in between
the draw of that call of TLS and the packet's datagram (`gone_fed::came_between`), so it holds of a call made in the packet's own turn, or of a
pump before it. `took_far` and `led_last` take the history for this. The clause excuses less: `came_between` is false only where the old
predicate held.

The proof is `gone_first::lemma_unit_fresh`: a datagram's or a pump's calls of TLS are of its own turn's draw, and no datagram is read between
that draw and the one whose packets it takes (`lemma_none_came`).

## Still open

- The pump's kept 1-RTT packet, and a datagram's own refeed of it (`receive` takes the kept packet after its TLS step completes the handshake,
  RFC 9001 §5.7). Both are still `fed_kept`.
- A shutdown's close with no room, as `cl-shutrest7.md` states it.

## What the rest of the pump case needs

- A datagram's refeed: `gone_lead::lemma_led_cut` is generic over the packet, and `woven::whole_one` weaves an ending datagram by the history
  before the packet that ended it. What is missing is its preconditions for a packet that is not the first act of its unit.
- The pump: `woven::whole_one` gives an ending pump no loss recovery acts (`put_all`), though the pump's backlog step, before TLS's, may emit
  `Counted` and `Persist`. `Persist` resets `min_rtt`, which the probe timeout after the packet depends on. It needs an ending pump woven by the
  history before the kept packet (`quictls::qsg::fed_one::lemma_fed_pump` gives it), and then each proof that reads `ending_heard::cuts_here` as
  a datagram's (`home_end`, `home_fired`, `gone_kept`, `paths_counted`, `acked_run`, `quits_told` and others).

## Checked

See the commit's message.
