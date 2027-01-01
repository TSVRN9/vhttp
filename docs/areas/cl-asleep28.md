# cl-asleep28: the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep27` (f2f3a5f87), as the task says. `phase-srv-int` has diverged and does not hold the cl-asleep work; not merged.
No change to master, no premise added, no server fault found.

## Out: `Wake` where HTTP/3 ended the connection in a later turn (`uses_late::shut_later`)
A `Read` after a clock read shows the end, and nothing was heard from that clock read on: HTTP/3 went on with bytes that had come
earlier (the backlog), whatever the server sent in between, acknowledgements too. `shut_for_good` needed the packet that brought the
bytes to be the last one taken; this needs no packet. Closing or Draining with `!lc.lc.choice_spec()`: a send of ours restarts
nothing. No test drives such a run: the case is said of the acts, and the proof shows what the server owes of them.

The proof: the unit that ended the connection cannot hold the clock read (a unit that appends a `Tick` is the clock's own, and it
ends nothing), so all it took in was taken before it, and it appends no heard act: it is deaf, and left three PTOs of the state it
found. The acts up to the `Read` say no less (`took_read::lemma_calm_pto`, `lemma_calm_kept` without its "no clock read"), and are
from no earlier a time. A connection born and ended in one unit has no `Tick` among its acts.

## Why this before the `Close` rows
The task put the `Close` rows first. What is left of them needs a close that the amplification limit held back until the period ran
out, a packet number space run dry, or a client that moved (cl-asleep27's list); a later turn of HTTP/3 needs only a busy server.

## Still in the premise, the most ordinary first
- `Wake` ended by a stateless reset; after `spent`; our close by choice after a later clock read than its packet.
- `Close` of a connection not open, and no close sent, that the named cases do not cover.
- Other duties than `Wake` and `Close` of an open connection that the premise's named cases do not cover (cl-asleep25's table).

## Checked
`quick.sh` on shell `uses_late`, `uses_rest`, `uses_drain`, `took_read`, `drain_read`, `ended_took`, `gone_kept`, `gone_early`,
`gone_latest`, `gone_lead`, `gone_first`, `assembly`, `critic::premises`, seeds 0-4, and `took_over` (seeds 0-3): all verified, no fn
over 8M. The dearest of the new module is `lemma_late_timer`, 7.22M (seed 2). `cargo test -p shell`; textgate (its pins gain
`uses_late`), proof-callers, stub-gate, check-quotes, duvet, comment gate. No whole-crate run.

`took_read::lemma_packet_end` cost 9.79M on seed 2 once its module changed (dev: 20% to 105% of the cap by seed); its `Read`
branch is `lemma_packet_read` now, and the module is under 3.2M on five seeds.
