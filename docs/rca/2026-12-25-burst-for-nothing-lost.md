# A timer that found nothing lost opened a new burst (cl-actok, 2026-12-25)

- **Defect**: `on_timeout` set the burst count to 0 whenever a timer was due, also when that was a loss time gone stale (its packet acknowledged or lost since) and nothing was declared lost and no PTO fired. The server could then send another
  12,000 bytes with no event of loss recovery between (RFC 9002 §7.7).
- **Escape**: `burst_timed` said just that, "a timer was due", so the proof agreed with the code. docs/design/burst-allowance.md gave the same rule. That such a wake-up may do nothing was seen only when the rule had to be told from the
  acts of a life (`master::burst`), which have no act for it.
- **Class**: C6: a rule stated by what the code tests (a timer due) and not by what happened (a loss, a PTO).
- **Fix**: a new allowance iff the call declared a loss or a PTO (`rs_timeout_new` in quic conn/timers.rs; `ld_out::ran_out`). A stale loss time is only armed again.
- **Catch**: a proof. `v_burst_timed` is an equality over recovery's own history: 0 iff `ran_out`, else unchanged. quictls hands it on (`went::timed_by`).
- **Evidence**: at a stale loss time `ran_out` is false and the old code stored 0, which the equality refuses (by argument; the old code was not run against the proof). Left open: a key discard opens an allowance too, and one that no packet brought has no act (row mm-burst-pump, closed since: MM-197).
