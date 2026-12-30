# cl-asleep13: the arms of `shell::shut_silent::unshown`

Branch `phase-cl-asleep13`, from `origin/phase-cl-asleep10`. One case is gone from the premise: a timer's close of a client that had stayed.

## Arms
| Arm | State |
| --- | --- |
| `went_still`, idle half, client stayed | **Gone**: it is `master::lapsed`. |
| `went_still`, idle half, client moved | Open (`idle_still` with no `stayed_till`). |
| `went_still`, `closes_free` half | Open, no ruling (`free_still`). |
| `asked_path` | Not started. |
| `told_retire_again` with two paths | Not started. |
| The packet count of a client that moved | Not started. |

## `went_still`, the idle half
No server bug was found: the idle timer runs for `max(advertised, 3 * PTO)`, the PTO the largest over all paths (`conn/timers.rs`, `idle_term`), so the
server does not end a connection short of three PTOs (RFC 9000 §10.1). What was missing was the proof that a connection so ended is `master::lapsed`:
- `gone_waited::lemma_waited_then`: the run is cut at the clock read, and the connection had waited in full (`waited_at`) where the timer ran out.
- Nothing after that unit is an open connection's (`shut_silent::lemma_still_timer`), carried to the whole acts (`lemma_timer_wholes`, `lemma_quiet_tail`).
- `lemma_lapsed_on`: waited, then nothing live, at the same address, time not going back: lapsed. `shut_silent::lemma_shut_timer` calls it all.
- `unshown`'s `went_still` is split: `free_still`, and `idle_still` which now excuses only a client that moved.

For a moved client, `gone_paths::lemma_paths_due` also asks `rtts_told` and `ends_road`, which are not proved over a run (`docs/areas/cl-recpaths.md`, "The join").

## `went_still`, the `closes_free` half: a lead, not a ruling
`close_known` is wider than `master::may_close`. `broken` holds what an RFC says SHOULD end the connection (RFC 9000 §13.1, an ACK of a packet never
sent), which `must_close` does not, and `lapsed`'s third arm asks `may_close`. So a server that closed for such a reason and whose close has not gone
out is neither `ending` nor `lapsed` by those words. Whether some history reaches a clock read in that state I did not establish: read it before
proving, and before calling the statement wrong.

## What the proof cost taught
- A precondition that the facts in hand do not give can show as "rlimit exceeded", not as "precondition not satisfied": here an index bound known for
  the lives of view `i` and asked of those of view `k`.
- `hide` can be the cost, not the cure: `lemma_back`, one call, took 91% of the cap with two `hide`s and 2% with none.
- A large conclusion as one opaque predicate (`quiet`, `bare`) is what got `lemma_timer_tail` from 148% to passing.
