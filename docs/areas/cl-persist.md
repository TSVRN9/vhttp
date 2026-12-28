# cl-persist: persistent congestion (on phase-cl-acts2)

The estimate on `Act::Lost` (phase-cl-acts2, docs/rca/2026-12-27-losses-judged-late.md) stands; phase-cl-rec2's `lost_duration` version is kept
for reference only.

## Step 1: `lost_together`'s second arm (ported from phase-cl-rec2)
Two packets were also lost together when one look for losses declared both (one ACK frame, or the loss timer), whatever the controller did
between the two `Lost` acts. RFC 9002 B.8 judges the packets of one OnPacketsLost call. The clause only grew: `persistent_judged`, so
`persistent_seen`, `Duty::Persist` and `act_ok::persists_counted`, hold of more pairs. Nothing proved now rests on the new arm:
`persists_counted` is not proved yet (row mm-persist-all, step 2). No critic is written for it.

## Ruling: which `max_ack_delay`
`persistent_loss` reads `their_mad` when the acts are judged, as on phase-cl-acts2; phase-cl-rec2 read it at the loss. Not ported. quic reads
it at the pump that judges (`Pump_mad`), so the clause and the server agree. The two readings differ only if the value changes between a loss
and its judgment: a pair needs an RTT sample before it, so the client's parameters were in before the loss. That is an argument, not a proof.

## Step 2: row mm-persist-all (WIP; `window_left` is unchanged)
`home_judged::judged_all` is of each prefix of a life's acts that judged a pair (`seen_in_run`: lost with only losses between), by what
that prefix held. The pair is persisted; or its space was given up; or an ACK frame of the prefix named a number between (which
`persistent_judged` refuses, so this is empty once the acts skip no number); or the client's `max_ack_delay` is now greater than the
prefix had (`mad_raised`); or it waits in the lost batch begun, shown by the prefix's delay and by the batch's own `acked_before` flags.
A frame read after the judging act excuses nothing: the flags were set before the batch was declared, and a unit's ACK frames are read
after the controller's steps that it follows (`home_judged::heard_to`, from `home_lasting::steps_no_ack`).

**Proved** (`home_excepted::lemma_counted_upto`): at a view of a `server_ok_run`, of the open slot of a life whose client stayed, with no
lost record waiting, every pair seen is persisted or of a space given up, given `mad_held`. `mad_held` holds where each ack-eliciting
packet left after the client's parameters (`lemma_params_held`), and where the client's `max_ack_delay` is at most 25 ms
(`lemma_small_held`). This ends the two earlier open items: the other `max_ack_delay` of a whole life, and naming over all the acts.

**Open: the server judges by another delay than the RFC.** RFC 9002 B.8 judges in OnPacketsLost, by `max_ack_delay` as it is when the
packets are declared lost. quic reads it at the pump that takes the batch's last record (`Pump_mad`); the statement reads it at the
`Counted` of the pair's second packet. The shell takes a datagram between two backlog steps (`server.rs`, `dgrams_next`), so the client's
parameters can arrive between the two readings. Read from the code, not shown by a test: the server answers with a HelloRetryRequest; the
client acknowledges it (the RTT sample) and holds its second ClientHello while the server sends two more ack-eliciting Initial packets;
they are lost and declared in one batch with a further record after them; the second ClientHello, with `max_ack_delay` above 25 ms, is
processed after the pair is counted and before the batch's last. The server then finds no persistent congestion that the statement
demands. Fix, not done: the batch keeps the delay held when it was declared (beside `est` and `floor` in `SpecRecBatch`, read by
`pc_apply`), and the statement reads `their_mad` at the `Lost` acts. Both together: the delay only goes from the default to the client's,
which may be smaller too, so either change alone leaves the gap the other way round.

Left before `persists_counted` can leave `act_ok::window_left`:
1. The fix above (else `mad_held` stays a premise, which no caller can meet for every client).
2. `persists_counted` has no given-up space: a pair of a discarded space whose batch `pc_due` refuses is excused here and demanded there
   (see "Open: a discard with an ACK of another space").
3. The second arm of `lost_together` (`home_look`: one look for losses, the controller's acts between) and eviction; only the first is
   proved.
4. `lemma_counted_upto` is at views. `window_left` asks at each datagram sent, a prefix within a unit's woven acts: `judged_at` is carried
   there (`home_judged_life::lemma_judged_range`) but no lemma gives it at the `Sent` act, with `lemma_sent_open` and `lemma_no_wait`. A
   probe may go while a batch waits, which `window_left` allows.

The second arm's plan: a loss is the `loser` frame's whose pass made it (`home_look`, proved). A loss pass takes every due packet of its
space (`RecSpaces::on_lost_b` ensures `lost_cut`), so no cost bound splits a look. Left: carry that over the run, so that two `Lost` acts
of one `loser` with no clock read or packet between are of one step; and eviction. Mended
   (`docs/rca/2026-12-28-eviction-split-one-loss.md`): in an acknowledged space one eviction gives up three packets as one lot
   (`ld_run::evict_n`), so their `Lost` acts are contiguous (the first arm). Left to the proof: that a poll makes at most one
   eviction. No test shows the history (1022 packets in flight).

## Discards and names
- Space given up: mended (`docs/rca/2026-12-28-discard-dropped-losses.md`). The controller takes a discarded space's lost records still,
  one a pump, judges at the batch's last, and nothing but a probe or an ACK goes before.
- A discard with an ACK of another space: mended. A discarded space's batch is judged while no packet of another space that left
  after the batch's floor was acknowledged (`sent_floor`, `lot_floor`); only an ACK of a packet sent after the lot's start keeps
  it unjudged, the pair's own times not being compared (conservative).
- **Open: `losses_counted` excuses a space discarded** (`uncounted`), whenever the loss was declared. `takeable` permits the take; no
  clause demands it, and `persistent_judged` sees only what was taken.
- **A number named between: ruled, on the RFC's side.** `persistent_judged` now also bars `named_between`: an ACK frame read named one of the
  packets `i` to `j`. RFC 9002 §7.6.2: "none of the packets sent between the send times of these two packets are acknowledged"; an ACK that
  names an ACK-only packet, or one already declared lost, acknowledges it though no `Acked` act says so. Only the demand narrows
  (`persistent_judged`); `persistent_loss`, and so the excuse `lasts_anew`, are as they were. The near case, no ACK naming one, is still
  refused (`critic::rtt::lemma_one_frame_counted_between_rejects`). Before the ruling, quic did this and the statement refused it: pair at
  110 and 1150 ms, the server's ACK-only packet at 600 ms, 5988 bytes go if the client's ACK names it, 2397 if not.
- **The number told between is one a frame names** (`shell/home_told.rs`): every number `ld_judged::told` holds is named by an ACK frame of
  a packet the life opened (`lemma_told_upto`), and no life skips a number (`lemma_gapless_upto`), so a number heard between two packets
  sent is one `named_between` has (`lemma_heard_named`).
