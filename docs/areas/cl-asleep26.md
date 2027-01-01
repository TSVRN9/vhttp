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
