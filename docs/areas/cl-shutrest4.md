# cl-shutrest4

Takes over from cl-shutrest3 (`cl-shutrest3.md`). No statement of the master theorem changed and the server did not change.

## Proved

`gone_brought::lemma_from_packet` (about 130% of 8M) is split by case; the dearest fn of `shell/gone_brought` is about 1.0M on seeds 0 to 4.
The cost was its `hide`s (verus-proof-techniques, move 14). Contracts are unchanged.

## Not proved: the four open cases

`gone_excused` is not false at one address yet, so that arm of `acts_allowed` stays. What was learned about each:

1. **A reset token that reset nothing, of a close never sent.** `rx_tail` runs on every datagram after its packets, so a connection that is
   `Closing` and gets a matching token drains. Needed: a quic lemma (`Closing` and a token match give `reset_told`), a stronger conjunct in
   `drain_told` (today only `quiet && !peer_end ==> was_reset`), and the never-sent arms of `gone_excused` allowing token datagrams up to the
   packet's own.
2. **The pump's kept 1-RTT packet** (`gone_fed::fed_kept`). As in `cl-goneshut.md`: half is proved (`quictls::qsg::fed_one`); the acts of
   a pump are not tied to loss recovery's across its call of TLS.
3. **A shutdown's close with no room, an earlier reason passed over.** Dropping `stop_only` does not work by itself: most reasons of
   `close_known` are `exists` over the acts, so a passed-over reason is still known at every later prefix, and the acts do not tell which unit
   ended the connection. Needed: `gone_ok` for an ending unit that took the last packet, asking no new reason at that packet (the probe
   timeout bound of `closed_by_packet`'s proof), beside the stopping server's `Part` that `gone_stopped` has.
4. **Failed handshakes.** `max_ack_delay` over 25 ms: a reading in an earlier unit is covered (`read_before`). Left is a reading and a
   failure in one unit. Between TLS calls `qsg_known_ok` gives that the parameters are applied (`hs.peer_tp` is `Some`), but no step
   relation carries it out of the unit: quictls' accept, or an invariant over the TLS log, must say that parameters read by an earlier
   call of the unit were applied. Two ACK frames of one space: `goneshut-acks`, untouched.

None of these showed the statement or the server wrong.
