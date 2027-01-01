# cl-asleep13: the arms of `shell::shut_silent::unshown`

Branch `phase-cl-asleep13`, from `origin/phase-cl-asleep10`. One case is gone from the premise: a timer's close of a client that had stayed.

## Arms
| Arm | State |
| --- | --- |
| `went_still`, idle half, client stayed | **Gone**: it is `master::lapsed`. |
| `went_still`, idle half, client moved | Open (`idle_still` with no `stayed_till`). |
| `went_still`, `closes_free` half | Open, no ruling (`free_still`). |
| `asked_path` | Open. |
| `told_retire_again` with two paths | Open. |
| The packet count of a client that moved | Open. |

## `went_still`, the idle half
No server bug was found: the idle timer runs for `max(advertised, 3 * PTO)`, the PTO the largest over all paths (`conn/timers.rs`, `idle_term`), so the
server does not end a connection short of three PTOs (RFC 9000 §10.1). What was missing was the proof that a connection so ended is `master::lapsed`:
- `gone_waited::lemma_waited_then`: the run is cut at the clock read, and the connection had waited in full (`waited_at`) where the timer ran out.
- Nothing after that unit is an open connection's (`shut_silent::lemma_still_timer`), carried to the whole acts (`lemma_timer_wholes`, `lemma_quiet_tail`).
- `lemma_lapsed_on`: waited, then nothing live, at the same address, time not going back: lapsed. `shut_silent::lemma_shut_timer` calls it all.
- `unshown`'s `went_still` is split: `free_still`, and `idle_still` which now excuses only a client that moved.

For a moved client, `gone_paths::lemma_paths_due` also asks `rtts_told` and `ends_road`, which are not proved over a run (`docs/areas/cl-recpaths.md`, "The join").

## `went_still`, the `closes_free` half: what is left, by reading (nothing here is proved or run)
`free_still` is a connection that decided to close and at the clock read has sent no CONNECTION_CLOSE (one that had is `ending`). Much of the proof exists:
- `gone::lemma_clock_holds`: a closing connection with no close sent at a clock read is held back (`gone::holds_back`, budget under `CLOSE_DATAGRAM_MAX`).
- `gone_held` turns a held close into `!close_fits` of the acts' own count. `close_fits` asks for 292 bytes and `may_answer` (`roomy`) for 1200, so
  `!close_fits` gives `!may_answer`, and with a `may_close` reason `lapsed`'s third arm.

So the next step, for a client that stayed and a `may_close` reason, is that lemma at the clock read of a slot still `Closing`. The arm narrows only once
it also holds of a slot that left `Closing` by a timer or a drain before the read, which needs an induction over views like `gone_pn::lemma_count_why`.

For a reason that only an RFC's SHOULD gives (`broken` and not `must_close`, e.g. RFC 9000 §13.1, an ACK of a packet never sent), the second point does
not hold: `lapsed` asks `may_close`, while `shuts` (in `act_ok`) takes any `close_known`. Whether a lawful history gets there with a short budget I did
not establish (a new datagram adds three times its size, so it needs a path whose budget was already spent), so this is no ruling on the statement.

## The other arms: where each stops
- Idle, client moved: `gone_paths::lemma_paths_due` asks `rtts_told` and `ends_road` over a run.
- `told_retire_again`, two paths: `gone::retire_end` is `conn_stranded` (RFC 9000 §10, no path to send on). The statement's word for it is
  `master::no_path`; missing is that no connection ID the acts show is usable for a validated address once quic's table has all retired.
- Packet count, moved client: a path dropped since an earlier view hides whether the connection had two there (`docs/areas/cl-asleep10.md`).
- `asked_path`: not looked at here; the path's failure is recpaths'.

## What the proof cost taught
- A precondition that the facts in hand do not give can show as "rlimit exceeded", not as "precondition not satisfied": here an index bound known for
  the lives of view `i` and asked of those of view `k`.
- `hide` can be the cost, not the cure: `lemma_back`, one call, took 91% of the cap with two `hide`s and 2% with none.
- A large conclusion as one opaque predicate (`quiet`, `bare`) is what got `lemma_timer_tail` from 148% to passing.
