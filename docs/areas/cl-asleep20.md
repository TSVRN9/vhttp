# cl-asleep20: `Wake` and `Close` of the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep19` (9ad742da0), as the task says to take over from it, not from `phase-srv-int`.

## Out of the premise: `Wake` of a Closing or Draining slot that we closed first
The premise no longer asks for `Wake` of such a slot where `uses_wake::closed_first` holds: the acts until the clock read show that the
connection is ending, the client stayed at one address, its last live datagram came while we had not closed, and every ending prefix of
those acts holds a close of ours. There nothing is owed (`uses_wake::lemma_wake_closed`): the server's deadline is at most three PTOs
after the first act by which we closed, and the period the client may see ends no earlier.

**The first close goes at `time_of(P)`, or the deadline is bounded by it: no server fault.** A closing period restarts at the first close
that is sent. A by-choice restart happens only while no close is logged, and every call of a unit runs at the unit's one clock read.
While the log holds no close frame the lives say we have not closed, so such a time is no later than that of the first act that closed.
The deadline is therefore at most `time_of(P) + 3 PTO <= end_at`.

- `gone_early::lemma_end_exact` (taken back from 7f4a5b64b): the deadline and PTO the ending unit leaves.
- `gone_wake::lemma_run_held`: over the units after it, the connection stays not Open, its PTO stays while it is not Closed, and its
  deadline is at most three PTOs after `t1`, if every view with no close sent is no later than `t1`.
- `uses_wake::lemma_wake_run`: the case over the run.

## Still in the premise, of `Wake`
- A client that moved (the path branches').
- An end that is not by a close of ours (the client's close or reset, a TLS failure shown only by what was heard).
- A connection that was already ending before our close (the period is then counted from the earlier end).
- An end before the last live datagram.

## Checked
(filled in at Ready)
