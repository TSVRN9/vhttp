# cl-asleep13: the arms of `shell::shut_silent::unshown`

Branch `phase-cl-asleep13`, from `origin/phase-cl-asleep10`. **No arm is gone and there is no Ready.** The tree is the base's; only this note is new.

## Arms
| Arm | State |
| --- | --- |
| `went_still`, idle half, client stayed | Proof started, not within rlimit (below). |
| `went_still`, idle half, client moved | Not started. |
| `went_still`, `closes_free` half | Not proved. No ruling. |
| `asked_path` | Not started. |
| `told_retire_again` with two paths | Not started. |
| The packet count of a client that moved | Not started. |

## `went_still`, the idle half
No server bug was found here: the idle timer runs for `max(advertised, 3 * PTO)`, the PTO the largest over all paths (`conn/timers.rs`, `idle_term`), so the
server does not end a connection short of three PTOs (RFC 9000 §10.1). What is missing is the proof that a connection so ended is `master::lapsed`.

Commit `d818d7a66` holds the attempt for a client that stayed. Its plan:
- `gone_waited::lemma_waited_then`: the run is cut at the clock read, and the connection had waited in full (`waited_at`) where the timer ran out.
- Nothing after that unit is an open connection's (`shut_silent::lemma_still_timer`), carried to the whole acts (`lemma_timer_wholes`, `lemma_quiet_tail`).
- `lemma_lapsed_on`: waited, then nothing live, at the same address, time not going back: lapsed.
- `unshown`'s `went_still` splits into `free_still`, and `idle_still` which then excuses only a client that moved.

With `scripts/dev.sh` on seed 0 (not a check) `lemma_waited_then`, `lemma_timer_wholes`, `lemma_quiet_tail` and `lemma_lapsed_on` verified.
`lemma_timer_tail` and `lemma_timer_lapsed` run out (150% of 8M), so the arm is as it was.

For a moved client, `gone_paths::lemma_paths_due` also asks `rtts_told` and `ends_road`, which are not proved over a run (`docs/areas/cl-recpaths.md`, "The join").

## `went_still`, the `closes_free` half: a lead, not a ruling
`close_known` is wider than `master::may_close`. `broken` holds what an RFC says SHOULD end the connection (RFC 9000 §13.1, an ACK of a packet never
sent), which `must_close` does not, and `lapsed`'s third arm asks `may_close`. So a server that closed for such a reason and whose close has not gone
out is neither `ending` nor `lapsed` by those words. Whether some history reaches a clock read in that state I did not establish: read it before
proving, and before calling the statement wrong.

## What the proof cost taught
- A precondition that the facts in hand do not give can show as "rlimit exceeded", not as "precondition not satisfied": here an index bound known for
  the lives of view `i` and asked of those of view `k`.
- Two facts `strip(f) == strip(a)` loose in one context ran small lemmas out; an opaque name for the pair helped (`bare`).
- An `ensures` with `let (f, b) = (whole_of(..), whole_of(..))` cost more than one over parameters `f`, `b` that a `requires` ties to those terms.
- `lemma_timer_tail`: with all calls made it stands at 2% of the cap before the last call; asserting the fact `begun(a)` that a callee ensures takes it to
  148%. Why is not known. That is where to start.
