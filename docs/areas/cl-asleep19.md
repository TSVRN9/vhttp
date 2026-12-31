# cl-asleep19: the upper bound of a closing period (premise `lives_asleep_rest`)

From `phase-cl-asleep18` (d0e685007). **No case is out of the premise yet.** What stands is the groundwork for `Wake` of a Closing or
Draining slot. No server behaviour changed and no server fault was found.

## Proved
- `quic::lifecycle::shut_went`: a connection that stops being open has its closing deadline at three PTOs from the step, no
  earlier **and no later**, and the PTO of a connection that is no longer open stays as it is (`==`, was `<=`). Also
  `conn::timers::lemma_pumped_pto_spec`, `quictls::shut::lemma_shut_same`.
- `quictls::ends::ended_in`: the same two sides for a connection that one unit ended.
- `shell::gone_tls::lemma_born_mad` was over the rlimit on two seeds before this branch; split (`born_prep`, `born_read`).

## Written, not in the tree
Commit 7f4a5b64b has `shell::gone_early::lemma_end_exact` (verified on seeds 1-4): with one path, the deadline of a connection that a unit
ended without hearing anything is three times the PTO of the unit's whole acts after the unit's time, the upper side of
`gone_kept::lemma_end_late`. It is reverted because nothing calls it yet (proof-callers). Take it back with the lemma that does.

## What a case needs next
`Duty::Wake(t)` is owed for an ending connection iff `end_at(.., true) == Some(t)` and the slot's timer is later than `t`. With
`t = time_of(P) + ended_for(P, true)`, `P` the first ending prefix:
1. **The deadline stays** from the ending unit to the view. No lemma of the run says so yet: `shut_went` per call, with no close sent
   (`closes == 0`), leaves it unchanged. This is an induction over the units.
2. **The first close restarts the period** (at its send time `T`). Show `T == time_of(P)` (the close goes in the turn that gave the
   reason, one clock read), or the server wakes later than `end_at` asks; then it is a finding. Without a close sent the case is only
   the one held back by the amplification limit.
3. A packet that ended it: `P` is that packet's act, `ended_for(P, true)` is at least `kept_cut(P, n, true)` for the `n` frames taken
   (`gone_took::lemma_left_kept`), and with one path that is three PTOs of what the unit left. `time_of(P)` is the unit's time
   (`gone_kept::said_like`), and no earlier prefix ends (`timely::lemma_open_at`).

## Left of the task
The TLS failure's `max_ack_delay` (`mad_of` from `quictls::qsg::keychg` to what `gone_tls::ended_call` reads); ends that a later act of
the unit shows; ends before the last datagram; `Close` with no packet number left (`phase-cl-joinlives` at 6c2fea81a
does not hold 6277de602 yet).

## Checked
`scripts/quick.sh`, seeds 0-4: `quic/` lifecycle, conn::{moved, timers, rx, tls, close}; `quictls/` shut, ends, resets; `shell/` gone_tls,
gone_kept. Seed 0 also: the other users (`quic/conn`'s other modules that compose `shut_went`, `quic/rfc_resets`, `quictls/` cids and qsg's,
`shell/` took_run, born_shut, gone, gone_first, gone_lead, gone_late, gone_latest). cargo test of quic, quictls, shell and the cheap gates
pass. No crate run whole.
