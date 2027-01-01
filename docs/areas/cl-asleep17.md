# cl-asleep17: `lives_asleep_rest`, after cl-asleep16

Branch `phase-cl-asleep17`, from `phase-srv-int` with `phase-cl-asleep16` (25b9df8b3) merged.

## 1. `Close` of a Closed connection, by the deadline route (done)

`uses_ended::lemma_ended_close`. The premise no longer asks `Close` of a `Closed` slot where `uses_ended::spoke_and_ended` holds: by the
acts until the clock read the client stayed at one address, we logged no close, and nothing had ended the connection by the last
datagram that a packet was taken from. Such a connection was ended by a unit that heard nothing, or by a timer; its closing period is
over (`gone_kept::lemma_end_late`, at the run cut to the view; `gone_lift::lemma_kept_why`), so `close_wanted` asks nothing. No change to
`quic` or `master`. A run that a timer closed while open has nothing that had to close it (`timely::no_end`).

Left of this case in the premise, by the condition: the client moved (the path branches); something ended the connection before the
last datagram (`ending` of an earlier prefix; `end_at` then counts from there, and monotonicity of `ending` over prefixes is not
proved); ends by a packet (`gone_took`, `gone_tls`, `gone_held` have them, docs/areas/cl-gone.md "Left").

**The TLS failure with `max_ack_delay` over 25 ms is no server fault.** `quic`'s closing period is three of `pto_max`, which takes
`PacketKind::OneRtt` in every space, and a refused batch that brings the client's parameters still gives its `max_ack_delay`
(`quictls::qsg::keychg`, "The closing period is of the client's max_ack_delay, where the refused batch brings it";
`quic` `on_peer_params_body`, "parameters refused too"). `kept_for` tells no longer period than the server keeps, so no code changed.
What is left is the shell's: `gone_tls::lemma_mad_there` carries the value only where it is at most 25 ms or was read before, and
`tls_failed_at` asks the same.

## Checked

Seeds 0-4 with `scripts/quick.sh` of `shell/{uses_ended, uses_rest, assembly, still, shut_silent, gone_closed, gone_idle, gone_lift,
gone_unasked, uses_close}` (all pass; the last five changed only in visibility). The dearest new lemmas are
`uses_ended::lemma_ended_case` (79% of the cap) and `lemma_ended_facts` (75%), by `scripts/dev.sh`. `cargo test -p shell`; `textgate`,
`proof-callers`, `conflict-markers`, `stub-gate`, `check-quotes`, `duvet`, `clean-tree`. `comment_gate.py` fails on `uses_held.rs` alone
(lines 1 and 59, not of this branch). `carryovers` fails on the
roadmap's cl-rulings row, not touched here. No crate was run whole.

## 2. `Wake` of a `Closing` or `Draining` slot: the first piece

`gone_kept::lemma_pto_left` now says both directions where the slot has path 0 alone (`pto_one::lemma_pto_one`: `quic`'s `pto_max` over
slots that are all 0 is path 0's): three of the probe timeout are `kept_for`. No case has left the premise by it. Checked: `shell/pto_one`
and `shell/gone_kept` on seeds 0-4 with `quick.sh`.

What the upper bound against `end_at(.., true)` still needs, by reading:

- the closing deadline as an equality above `quic`. `Lifecycle::enter_closing` sets `now + 3 * pto`; `quictls::ends::ended_in` and
  `close_body`'s `shut_after` keep `>=` only;
- that the unit that took the slot out of `Open` is no later than the first prefix of the acts that is `ending`. That is "the server
  closes in the unit that gives it the ground", which the master's close clauses have only for some grounds (`errors_end` at `Sent`);
- `ended_for(.., true)` at that prefix: for an `Opened` act it is `kept_upto` over its frames, so the path and round trip must be tied
  inside the packet, the upper side of what `gone_took` did for the lower one.

## Next

2. as above.
3. `Close` with no packet number left, after `phase-cl-joinlives` holds 6277de602 (it did not when this was written).
