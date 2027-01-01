# cl-asleep26: the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep25` (9e236ec58), as the task says. `phase-srv-int` not merged. No change to master, no premise added, no
server fault found.

## Out: `Wake` where a packet ended it, whenever our close went (`uses_drain::shut_for_good`)
The question left by cl-asleep25 was whether a run gives our close the packet's time, as `answered_at_once` needs. For a close the
server has to make, the time does not matter: only the first send of a close that it was free not to send restarts the period
(`lifecycle::on_close_sent`, `shut_went`; `lifecycle::by_choice` and `mark_may`). So for a connection with
`!lc.lc.choice_spec()` the deadline stays where the unit that took the packet put it, until the connection is gone
(`uses_drain::still_ends`), and `lemma_drain_run` covers it: Closing or Draining, any count of closes, our close sent at once,
later (held by the amplification limit) or never. Every close for a breach or for an HTTP/3 error other than
H3_NO_ERROR and H3_GENERAL_PROTOCOL_ERROR is of this kind, unless it is marked `may`. This also takes the "Draining with a close
counted that the log does not have" remainder of cl-asleep25 for these connections.

### What is left of this case
A close by choice (`choice_spec`) that a packet forced, sent after a later clock read than the packet: the period restarts past
`end_at`. `answered_at_once` covers the one sent at once. Whether a run of ours can hold such a close back was not checked: the
codes are FINAL_SIZE_ERROR, INVALID_TOKEN, KEY_UPDATE_ERROR, AEAD_LIMIT_REACHED and those marked `may`, and all but early
data's need a complete handshake, after which the limit holds nothing back for a client that has not moved.

Checked: `quick`-style Verus runs of shell `uses_drain`, `uses_rest`, `assembly`, `critic::premises`, seeds 0-4: 102 verified,
the dearest fn 6.65M. `cargo test -p shell`; textgate, proof-callers, stub-gate, check-quotes, duvet, comment gate. No
whole-crate run.

## Out: the same where only a later `Read` shows the end (`uses_drain::shut_at`, `drain_read`)
`shut_for_good` now takes the act `t` that first shows the end: the packet `a[s]`, or a `Read` of what it brought before the
clock was read again (`uses_took::reads_on`). What was missing was the deadline: the unit that ended the connection left three
PTOs of `p` from then, and `end_at` counts the period by the acts up to `t`.
- The packet was the ending unit's own: HTTP/3 closed for what it brought, so all its frames were taken, and three of that PTO
  are no more than what the whole packet gives (`gone_first::whole_pto`, a new conjunct of what the packet's call ensures).
- The packet was taken by an earlier unit: the ending unit's `Read` shows it, and its period is exactly three PTOs by the acts
  it began at (`uses_wake::lemma_ended_deadline`, `gone_early::same_end`).
Either way nothing between the packet and `t` changes that count or the time (`took_read::lemma_calm_kept`), and the count for
the period of a closing connection, `longest_ptos`, is no less. `ended_took::lemma_took_not_before` serves a `Read` too.
Wider only: at `t == s` it is the clause of the section above. Same limit: `!choice_spec`.

### What is left
- A close by choice, as above.
- An end shown only by a `Read` after a later clock read (`reads_on` stops at a `Tick`).


Checked: `quick`-style Verus runs of shell `drain_read`, `uses_drain`, `uses_rest`, `uses_wake`, `uses_ended`, `gone_early`,
`gone_first`, `gone_lead`, `took_run`, `took_over`, `ended_took`, `reasons`, `assembly`, `critic::premises`, seeds 0-4: 290
verified, the dearest fn 6.65M (`lemma_drain_run`). `cargo test -p shell`; textgate (its pins gain `drain_read`), proof-callers,
stub-gate, check-quotes, duvet, comment gate. No whole-crate run.

## The `Close` side of the same ends
No new case there. A Closed connection that the packet or a later `Read` ended was already out (`uses_took::took_and_ended`,
through `reads_on`), and a Closing one with no close sent is out whatever ended it (`uses_held::close_held`, but for its bounds on
the address and packet numbers).

## Still in the premise, the most ordinary first
- `Wake` where TLS failed (an ALPN or transport parameter mismatch). The failure shows at a `Tls` act, which counts as heard, so
  `took_far` of the ClientHello's packet does not hold and `shut_at` does not reach it. `uses_tls` has the Closed side
  (`tls_shut`) from a lower bound of the failing unit's PTO; `Wake` needs the upper bound (`gone_first::long_pto` of the call
  that took the packet, without `took_far`). Not proved.
- `Wake` ended by a stateless reset; after `spent`; our close by choice after a later clock read than its packet.
- Other duties than `Wake` and `Close` of an open connection that the premise's named cases do not cover (cl-asleep25's table).
