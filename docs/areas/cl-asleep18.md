# cl-asleep18: `lives_asleep_rest`, after cl-asleep17

Branch `phase-cl-asleep18`, from `phase-cl-asleep17` (32266d1f6).

## 1. `Close` of a Closed connection that a packet ended (done)

`uses_took::lemma_took_close`. The premise no longer asks `Close` of a `Closed` slot where `uses_took::took_and_ended` holds: by the acts
until the clock read the client stayed at one address, we logged no close, nothing had ended the connection before a packet it took
(`gone_first::took_far`, `uses_ended::unended_upto`), and that packet ends it by itself (`ending` of the acts up to it). No change to
`quic` or `master`.

Either the unit that ended the connection took that packet, and then its period is counted from there and is over (`took_over`), or the
packet was taken before that unit, and then the unit heard nothing and `uses_silent::lemma_earlier_over` serves, which is also what
`uses_ended`'s case now calls.

Choice: this went before item 1 of the task (`Wake` of a Closing or Draining slot), whose upper bound changes `quic`'s and `quictls`'s
ensures across many callers (docs/areas/cl-asleep17.md), and item 2 waits for `phase-cl-joinlives` to hold 6277de602 (it does not).

## Tidy

`uses_ended`: `lemma_ended_case` is under 20% of the cap (its tail is `uses_silent`'s) and `lemma_ended_facts` 66% (`lemma_facts_lives`
split off), `lemma_cut_ready` 70%, by `scripts/dev.sh`, seed 0. `comment_gate.py` passes (`uses_held.rs` said "not proved" of an address).

## Checked

`scripts/quick.sh` of `shell/{uses_took, took_case, took_over, uses_silent, took_run, took_path, uses_ended, gone_first, uses_rest,
assembly, uses_held}`, seeds 0-4, all pass. `cargo test -p shell`; `textgate`, `proof-callers`, `conflict-markers`, `stub-gate`,
`check-quotes`, `duvet`, `comment_gate.py`, `clean-tree`. No crate was run whole.

## Left

- Item 3, ends by a packet: the packet ends the connection only through a later act (`Read`, HTTP/3, TLS), so `ending` does not hold at
  the packet; something ended the connection before the last datagram; the client moved (the path branches).
- The TLS failure with `max_ack_delay` over 25 ms: `gone_tls::lemma_mad_there` / `tls_failed_at` (docs/areas/cl-asleep17.md).
- `Wake` of a `Closing` or `Draining` slot, as docs/areas/cl-asleep17.md says.
- `Close` with no packet number left, after `phase-cl-joinlives` holds 6277de602.
