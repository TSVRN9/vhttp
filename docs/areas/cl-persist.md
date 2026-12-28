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
3. The second arm (`home_look`: a loss is the `loser` frame's whose pass made it, proved). A loss pass takes every due packet of its
   space (`RecSpaces::on_lost_b` ensures `lost_cut`), so no cost bound splits a look. Left: carry that over the run, so that two `Lost` acts
   of one `loser` with no clock read or packet between are of one step; and eviction. `free_room_b` can give up one packet, count it and
   give up another in one poll; if both were also past the time threshold (a full table of 1024, a probe owed, an ACK since that left a loss
   time, which passed before the timer ran), the arm calls them lost together and the server counts two batches. Read from the code, not
   shown by a test. The fix would be a loss pass in place of an eviction once a loss time has passed.

## What `judged_all` leaves open at a datagram (`home_excepted`, branch cl-persist-excepted)

- Waiting batch: closed. A packet that is no probe goes only with no lost record waiting (`lemma_sent_open`), and then a pair waits only in a
  stale batch, its space given up (`lemma_no_wait`). A probe may go while one waits; `window_left` allows that (`probes`, `can_probe`).
- `mad_anew`: `lemma_mad_kept`, given `params_first` (each ack-eliciting packet left after the client's parameters were in). `params_first` is
  not proved: of an Initial packet it needs that quic puts a PING only in a probe (`tx_probe::frames_b`), which no ensures says as far as the
  shell. `lemma_params_stay` has that the parameters, once in, do not change.
- **Space given up: a server fault, not fixed.** The controller takes one record a pump, and counts persistent congestion at the batch's last
  one. A datagram between two pumps can discard the space (the first Handshake packet: Initial; the handshake's end: Handshake); the rest of
  the batch is stale then and `pc_all` never runs, though the acts have judged a pair whose two records were taken. Run on `quic::conn`
  (Initial packets sent at 110, 1150, 1155 and 1300 ms, the last acknowledged at 1410 ms, then a Handshake packet of the client's after `k`
  calls of `backlog_step`): with the acknowledged record, both of the pair and one more lost one taken (`k` = 4) the window is the minimum
  2400; with `k` = 3 (the last lost one not taken) 5985 bytes go. RFC 9002 B.8 judges the lot when it is declared lost.
- **A number named between: ruled, on the RFC's side.** `persistent_judged` now also bars `named_between`: an ACK frame read named one of the
  packets `i` to `j`. RFC 9002 §7.6.2: "none of the packets sent between the send times of these two packets are acknowledged"; an ACK that
  names an ACK-only packet, or one already declared lost, acknowledges it though no `Acked` act says so. Only the demand narrows
  (`persistent_judged`); `persistent_loss`, and so the excuse `lasts_anew`, are as they were. The near case, no ACK naming one, is still
  refused (`critic::rtt::lemma_one_frame_counted_between_rejects`). Before the ruling, quic did this and the statement refused it: pair at
  110 and 1150 ms, the server's ACK-only packet at 600 ms, 5988 bytes go if the client's ACK names it, 2397 if not.
- **The number told between is one a frame names** (`shell/home_told.rs`): every number `ld_judged::told` holds is named by an ACK frame of
  a packet the life opened (`told_by_acks`, in `lemma_judged_upto` beside `judged_at`), and no life skips a number (`lemma_gapless_upto`), so
  `between(told(..))` is `named_between` (`lemma_between_named`, `home_excepted::lemma_judged_named`). **Open:** over all the acts, while
  `persistent_judged` bars naming only in the prefix that judges. A frame read after the judging act satisfies the one and not the other;
  closing it needs the history's steps tied to the woven acts that made them, up to each.
