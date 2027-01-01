# cl-persist: persistent congestion (on phase-cl-acts2)

The estimate on `Act::Lost` (phase-cl-acts2, docs/rca/2026-12-27-losses-judged-late.md) stands; phase-cl-rec2's `lost_duration` version is kept
for reference only.

## Step 1: `lost_together`'s second arm (ported from phase-cl-rec2)
Two packets were also lost together when one look for losses declared both (one ACK frame, or the loss timer), whatever the controller did
between the two `Lost` acts. RFC 9002 B.8 judges the packets of one OnPacketsLost call. The clause only grew: `persistent_judged`, so
`persistent_seen`, `Duty::Persist` and `act_ok::persists_counted`, hold of more pairs. Nothing proved now rests on the new arm:
`persists_counted` is not proved yet (row mm-persist-all, step 2). No critic is written for it.

## Ruling: which `max_ack_delay`
The one held when the packets were declared lost (RFC 9002 B.8 judges in OnPacketsLost). A lost batch keeps it (`SpecRecBatch::mad`, read by
`pc_apply`), `Act::Lost` carries it, `master::lost_ok` holds it to `their_mad` at that act, and `persistent_loss` reads it of the pair's second
packet (`mad_of`). Before, quic read it at the pump that judged and the statement at the `Counted`
(docs/rca/2026-12-29-delay-at-the-pump.md).

## Step 2: row mm-persist-all (WIP; `window_left` is unchanged)
`home_judged::judged_all` is of each prefix of a life's acts that judged a pair (`seen_in_run`: lost with only losses between), by what
that prefix held. The pair is persisted; or its space was given up; or an ACK frame of the prefix named a number between (which
`persistent_judged` refuses, so this is empty once the acts skip no number); or it waits in the lost batch begun, shown by the batch's own
delay and `acked_before` flags.
A frame read after the judging act excuses nothing: the flags were set before the batch was declared, and a unit's ACK frames are read
after the controller's steps that it follows (`home_judged::heard_to`, from `home_lasting::steps_no_ack`).

**Proved** (`home_excepted::lemma_counted_upto`): at a view of a `server_ok_run`, of the open slot of a life whose client stayed, with no
lost record waiting, every pair seen is persisted or of a space given up.

Since (2026-12-30): `persists_counted` left `window_left` of a client that stays (docs/areas/cl-lotarm.md, "The join"); what follows is
history.

Left before `persists_counted` can leave `act_ok::window_left`:
1. Given-up space. The judged invariant now covers every lot `pc_due` judges, a discarded space's too (`home_lots::takes_judged`,
   `ld_judged::theorem_judged` asks `pc_due`). Left: a discarded space's lot that `pc_due` refuses, which `home_judged::excepted` still
   excuses as `given_up`. No server change is owed: `persistent_judged` asks nothing of it, the ACK that lifts `sent_floor` past the lot's
   floor being read after the lot was declared. Plan: (a) `ld_persist::theorem_sent_floored` (`cl-persist-floor.patch`, verifies, not
   applied: no caller yet) says a live lot has `sent_floor` at or below its floor at a state with `floored`; (b) a `stamps` conjunct:
   `sent_floor` past a queued lot's floor implies an `Acked` of another space after the lot's `Lost` acts (kept by every step: only
   `Acked` raises `acked_sent`); (c) at the refused take that act denies `persistent_judged`'s last conjunct, and `excepted` drops
   `given_up`. Open in (b): `floored` at the step that pushes the lot. `ld_floor` gives it at unit boundaries, not between an ACK's loss
   pass and a discard in the same coalesced datagram.
2. The second arm of `lost_together` and eviction: proved (docs/areas/cl-lotarm.md, `home_tidy::lemma_tidy_upto` and
   `lemma_seen_sent`).
3. `lemma_counted_upto` is at views. `window_left` asks at each datagram sent, a prefix within a unit's woven acts: `judged_at` is carried
   there (`home_judged_life::lemma_judged_range`) but no lemma gives it at the `Sent` act, with `lemma_no_wait`. A
   probe may go while a batch waits, which `window_left` allows.

The second arm's plan: a loss is the `loser` frame's whose pass made it (`home_look`, proved). A loss pass takes every due packet of its
space (`RecSpaces::on_lost_b` ensures `lost_cut`), so no cost bound splits a look. Left: carry that over the run, so that two `Lost` acts
of one `loser` with no clock read or packet between are of one step; and eviction. Mended
   (`docs/rca/2026-12-28-eviction-split-one-loss.md`): in an acknowledged space one eviction gives up three packets as one lot
   (`ld_run::evict_n`), so their `Lost` acts are contiguous (the first arm). Left to the proof: that a poll makes at most one
   eviction. No test shows the history (1022 packets in flight).

**The lot and the empty queue (merge of cl-lostq).** A send keeps recovery's queue empty (`theorem::sent_ok`), and a lot of three is three
pump steps. A poll's three free rounds now take it (`rec_room::free_step_b`: a round runs while a lot an eviction of this poll left still
waits), and an eviction gives up from a space with an ACK frame first (`acked_full`), so a single-packet eviction is never followed by a lot
of three. Proved: `free_room_b` leaves the queue empty if it found it empty. Two specs read differently: a pump step may take a record of a
lot given up down to five records under full (`ld_run::scarce`; an eviction still only where three would not fit), and `ld_fits::full` is the
data gate, `N_DATA`, not three under `MAX_RECORDS`. No test drives a poll over a full table.

## Discards and names
- Space given up: mended (`docs/rca/2026-12-28-discard-dropped-losses.md`). The controller takes a discarded space's lost records still,
  one a pump, judges at the batch's last, and nothing but a probe or an ACK goes before.
- A discard with an ACK of another space: mended. A discarded space's batch is judged while no packet of another space that left
  after the batch's floor was acknowledged (`sent_floor`, `lot_floor`); only an ACK of a packet sent after the lot's start keeps
  it unjudged, the pair's own times not being compared (conservative).
- **Open: `losses_counted` excuses a space discarded** (`uncounted`), whenever the loss was declared. `takeable` permits the take; no
  clause demands it, and `persistent_judged` sees only what was taken.
- **A number named between: ruled, on the RFC's side.** `persistent_judged` now also bars `named_between`: an ACK frame read named a packet
  between `i` and `j`. RFC 9002 §7.6.2: "none of the packets sent between the send times of these two packets are acknowledged"; an ACK that
  names an ACK-only packet, or one already declared lost, acknowledges it though no `Acked` act says so. Only the demand narrows
  (`persistent_judged`); `persistent_loss`, and so the excuse `lasts_anew`, are as they were. The near case, no ACK naming one, is still
  refused (`critic::rtt::lemma_one_frame_counted_between_rejects`). Before the ruling, quic did this and the statement refused it: pair at
  110 and 1150 ms, the server's ACK-only packet at 600 ms, 5988 bytes go if the client's ACK names it, 2397 if not.
- **The number told between is one a frame names** (`shell/home_told.rs`): every number `ld_judged::told_nums` holds is named by an ACK frame of
  a packet the life opened (`lemma_told_upto`), and no life skips a number (`lemma_gapless_upto`), so a number heard between two packets
  sent is one `named_between` has (`lemma_heard_named`).

## Review of a567040ac
Done: the critic for a wrong `max_ack_delay` (`critic::rtt::lemma_loss_by_another_delay_rejects`); `lemma_uncounted_pair_rejects` removed, so
`proof-callers` is red on `lemma_counted_upto` until `persists_counted` leaves `window_left`; rows corrected and added.
`ending_home` was red at a567040ac (a caller of `lemma_quiet_slot` without its `delays_as`): mended.

`named_between` now takes a packet strictly between the pair (`i < m < j`).

Done (row mm-persist-late-ack): `named_between` also asks that the ACK frame was read while one of the pair was not yet lost, so a frame read after both losses excuses nothing
(`critic::rtt::lemma_late_ack_excuses_rejects`). The server meets it unchanged: recovery sets `acked_before` when a packet is sent, so the frame is read before the batch is
declared. The proof carries that in `flags::flags_early` (part of `home_lots::stamps`), and `acked_run::placed` hands every weave step the ACK frames recovery had read.

