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
`scripts/quick.sh`, seeds 0-4, one module per run: `shell/` gone_early, gone_kept, gone_wake, uses_wake, uses_ended, uses_rest,
assembly, gone_first, gone_lead, gone_lone, uses_close, uses_hs, uses_took. `cargo test -p shell`, textgate (pins regenerated for the
three new modules), proof-callers, stub-gate, check-quotes, duvet, comment gate, doclint pass. No crate run whole.

On this machine (15 GB) two `shell` checks at once are killed for lack of memory; run them one at a time.

## Left of the task
The TLS failure's `max_ack_delay`; ends that a later `Read` or TLS act of the packet's unit shows; ends before the last datagram; `Close`
with no packet number left (`phase-cl-joinlives` holds 6277de602 now, so it can be merged).

Read for the first of these: `quictls::qsg::keychg` has `mad_of` of the refused batch up to `key_changes`; its caller
`qsg::events::apply_checked` / `apply` and the call relations in `call_at` do not carry it, so `gone_tls::ended_call` cannot read it.

## The merge of `phase-cl-joinlives`, tried and backed out (not verified, nothing of it is committed)
At f9b307cda it is 552 commits ahead of the merge base. It conflicts in `uses_rest`, `client_reset`, `uses_held`, the theorem-clauses skill,
`tools/proof-uncalled.txt` and `tools/mutants/U2-M1.patch`.
- `uses_rest::lives_asleep_rest`: each side excludes what the other does not. The merged premise takes both sides' exclusions (ours: the
  `Close` of a Closed slot that spoke or took, the two `Wake` cases; theirs: `full_duty`, `short_duty`, `free_held`, `left_held`).
- The last hunk of `uses_rest`: ours calls `lemma_in_hand`, theirs `lemma_owed_in_hand` with `keeps || may_leave`.
- `client_reset`: the two sides split the same over-limit lemma differently.
