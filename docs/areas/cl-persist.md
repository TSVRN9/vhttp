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

## Step 2: row mm-persist-all (WIP, not Ready; `window_left` is unchanged)
mm-persist-all.patch is applied, with its four failures against this tree fixed: `home_lasting::lemma_calm_floors` asks for `lossless`,
`home_timed::lemma_timed_cat` for `0 <= i`, `lemma_quiet_timed` routes by `shell_route`, and `home_judged` speaks of `seen_in_run` (pairs
lost with only losses between). Critic `critic::rtt::lemma_one_frame_counted_between_rejects` covers the second arm.

Left before `persists_counted` can leave `act_ok::window_left`:
1. One step of a run carries `judged_at` (`home_judged::lemma_judged_step`, five seeds), and nothing calls it: still to write are the range,
   the unit's weave and the life (`home_lasting::lemma_lasting_range`, `lemma_lasting_woven`, `lemma_unit_lasting`, `lemma_lasting_upto`).
2. What `judged_all` excepts is to be disproved: the space given up, a number between the two named, another `max_ack_delay` (the mad
   lemma: the client's parameters are in before the first sample), and a batch still waiting at a datagram sent.
3. The second arm: that two losses of one look for losses come from one step of the run, so that no act of the controller lies between them.
   `home_lots::lots` says it only of losses with only losses between. It needs that a step loses all that its frame's news makes due.
