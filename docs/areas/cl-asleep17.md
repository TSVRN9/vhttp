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
`proof-callers`, `conflict-markers`, `stub-gate`, `comment-gate`, `check-quotes`, `duvet`, `clean-tree`. `carryovers` fails on the
roadmap's cl-rulings row, not touched here. No crate was run whole.

## Next

2. `Wake` of a `Closing` or `Draining` slot: the upper bound against `end_at(.., true)`; start as docs/areas/cl-asleep16.md says
   (`gone_kept::lemma_pto_left` as an equality for one path).
3. `Close` with no packet number left, after `phase-cl-joinlives` holds 6277de602.
