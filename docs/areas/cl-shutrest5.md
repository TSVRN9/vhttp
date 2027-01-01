# cl-shutrest5

Takes over from cl-shutrest4 (`cl-shutrest4.md`), its case 1: a reset token that reset nothing, of a close never sent. The server did not change.

## The statement changed (for the coordinator to rule on)

The never-sent arms of `gone_excused` (`closed_held`, `woken`, `early`, `past`, `probed`, `halted`, `stopped`, `fits`) ask `!end_told_late` where
they asked `!end_told`. `end_told_late` (`master/gone.rs`) is the same list, with a reset token counted only if its datagram is no earlier than that
of every packet the connection took. `end_told` and every other clause are as they were. The arms are wider, so `gone_excused` is narrower and the
theorem stronger.

Why: a token in a datagram before a packet that was then taken reset nothing, because a connection that a token drains takes no more packets
(RFC 9000 §10.3.1). The old list still took such a drop out of every arm. The datagram of the last packet itself still excuses: §10.3.1, "This
comparison can be performed for every inbound datagram."

Witness: `critic::gone::lemma_stale_token_rejects`. The near case that stays excused: `token_drain::lemma_late_acts`.

## Proved

- `token_drain::lemma_drain_why`: at every view, a connection that is Draining has the client's close or a token that came no earlier than its last
  packet; a Closed one has another end that the logs show, or that token. This is the stronger `drain_told`. The `quic` lemma that
  `cl-shutrest4.md` asked for was not needed (and "Closing and a token match give `reset_told`" does not hold where the packet of that datagram
  retires IDs): `quictls::resets::lemma_receive_drained` and `lemma_reset_drained` give enough.
- `token_drain::lemma_gone_told` and `lemma_drained_on`, used by `gone_held::lemma_why_closed` and `gone_woken::lemma_shut_seen`.

## Still open

Cases 2, 3 and 4 of `cl-shutrest4.md`, untouched. `gone_excused` is still not false at one address.

## Checked

The changed modules and their users, seeds 0 to 4 (`quick.sh`'s Verus flags, all the modules in one run per seed): 825 verified, 0 errors each; the
dearest fn is `shut_why::lemma_acts_grow`, 7.5M of 8M (not changed here). `cargo test -p shell` passes, and the gates run by hand but for
`check-quotes`, red only on quotes in `tls` and `wire`, which this branch does not touch. Not run: a whole crate, ct-check, prepush.
