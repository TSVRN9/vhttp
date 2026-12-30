# cl-lotarm: the second arm of `lost_together`

Item 2 of docs/areas/cl-persist.md, "Left before `persists_counted` can leave". Branch phase-cl-lotarm: phase-srv-int with phase-cl-persist
(0e47e4696) merged.

## Done (`scripts/quick.sh` on each module, seed 0 only)
- `shell::home_look`: on acts that are `looked` (two losses of one space by one look have only losses between), `persistent_seen` is
  `home_judged::seen_in_run` (`lemma_seen_looked`). `home_judged` is unchanged.
- Frame passes, two packets of one `loser`: `doomed::parted` (each loss step of a packet takes what no earlier frame had fated), carried
  by `fated::lemma_mid_upto`; `home_look::lemma_looked_frames` and `home_ack::lemma_packet_looked` (a whole packet with ACK frames
  keeps a looked list looked).
- `home_look::lemma_looked_block`: more acts that are all losses, or none, keep it, given no pair of one look across the join.

## The order of a turn's units (`order.rs`, a conjunct of `server_ok_run`)
`timers_first`: after a transmit to a connection that is not `wake::ready` (some timer of its own but the ACKs' is due), no timer unit
follows before the next clock read. `critic::order::lemma_late_timer_rejects` refuses such a run.
- Choice (decided with the coordinating session): the conjunct, not a change to eviction.
- `ready`, not the slot's timer index: after its timer unit a slot can still be due for an ACK.
- The server proves it: `observe` begins clean, the first half transmits after its timer ran (`timer_ran`), and `serve_again` runs a due
  timer before the second transmit or, for want of randomness, none (`order::kept` along the turn).
- `theorem::sends_chain` says of each send of a transmit that it keeps `ready` (`order::chain_ready`, from
  `wake::lemma_transmit_later`), so it holds before every datagram, not only the first.
- `cut_run::lemma_cut` and the run's builders carry it. No premise of the master theorem and no `requires` of an entry point changed.

## Since (branch phase-cl-lotarm2)
- **One space only** (the approved invariant): `quic::api_spec::one_due::theorem_one_due_space_rfc9001_4_9`: of an open connection at most
  one space has a largest acknowledged number and a packet in flight. It follows from `conn_inv` as it stands (`named_told`, `got_tied`,
  `initial_ended`, `rtt_heard`), so no operation had to be changed and no server bug came of it. Seeds 0-4.
- **Eviction and loss pass, on recovery's history** (`quic::api_spec::one_lot`, seeds 0-4): after an eviction of a lot no other comes before
  a `Sent` step (`theorem_one_lot_a_send_rfc9002_6_2`, by `records_total` less the queue, which only a send raises); a second pass at the
  same time and delay declares nothing (`theorem_one_pass_rfc9002_6_1`).
- **The reduction for every unit** (`home_look::lemma_looked_look`): a list that is `looked` and `swept` stays looked with the losses of
  another look. `swept`: a space where a look declared a due packet lost, since the last clock read, packet or datagram, has no due packet
  left that left in flight and is neither acknowledged nor lost. (The first forms did not leave out the acknowledged, nor the packets that
  carry ACK alone and that recovery never had, so no list with an old one of either met it.) The unit has to say that what its look
  declares was neither.
- **The pass, said of the acts** (`home_look::lemma_pass_sweeps`): where the acts say what recovery has (`home_ack::stands`), its largest
  acknowledged and delay are theirs, and no packet in flight of a space is past a threshold, every packet of that space that left in flight
  and is due was acknowledged or declared lost. So `looked` is proved over a life once `swept` is carried with it.

- **A timer unit, over recovery's steps** (`home_fired::lemma_timer_looked`): a list that was `looked` and `swept` stays so over the
  timer's steps, where the connection's clock is at the unit's time (`on_timeout` clamps it to the read or later). The passes are of one
  space each, so two losses of one space are of one step; a PTO after them loses nothing. No change to quic.
- **A timer unit's whole acts** (`home_fired::lemma_timer_unit_looked`): the same with what HTTP/3 then reads and answers
  (`home_look::lemma_looked_said`).

- **The run** (`home_tidy::lemma_tidy_upto`): at every view a life that stayed is `home_look::tidy` (`looked` and `swept`), over birth, datagram,
  pump, clock read, the timer and every other unit, given `home_tidy::sends_keep`: no poll gives a packet up. It takes no other premise.
  - Each slot-level lemma says it: `home_run::lemma_heard_slot` / `_born_slot` / `_said_slot`, then `home_rtt::lemma_next_on` and
    `_next_born`; `home_unit::lemma_unit_quiet` (only an ACK, the timer and a poll give a packet up); `home_fired::lemma_timer_at` and
    `lemma_timer_tidy_one`. `went::lemma_went_count` now says counting gives nothing up, `lemma_went_timeout` that the timer ran.

## Since (branch phase-cl-lotarm3): the transmit that evicts
- **Server change** (docs/rca/2026-12-30-evict-no-probe.md): a poll gives a lot up to make room for a probe only where it then builds
  the probe (`rec_room::probe_due_b`, `tx_build`: `probe_due() ==> r is Some`). So a transmit that evicts and sends nothing does not
  exist, and no argument from the schedule is owed. RFC 9002 §6.2.4 asks a PTO for an ack-eliciting packet; quinn and ngtcp2 give old
  records up only to send.
- **What the server says of a transmit** (`ld_run::ld_polled`, `went::lemma_went_transmit`, `rooms::lemma_unit_lots`): the history a
  transmit leaves, also of a connection it ends, has no `Acked`, `Lost` or `Pto` step, and gives a lot up only before the first packet
  of a datagram it sends, by the count of packets sent (`home_fired::lots_between`).
- **Over the weave** (`home_fired::lemma_weave_looked`, `lemma_sent_looked`, `lemma_sent_tidy`): the acts stay `looked` at every
  datagram of a transmit and `tidy` after it, however many lots a poll gives up (a space with no ACK yet: up to three; `top_named` of
  the acts' frames is `None` there because the largest acknowledged only rises, `ld_acked::lemma_la_on`).
- **The run** (`home_tidy::lemma_tidy_upto`): no premise left; `sends_keep` is gone.
- **At each datagram** (`home_tidy::lemma_seen_sent`): every pair persistent congestion saw in the acts in front of datagram `n` of a
  transmit is `home_judged::seen_in_run` there, the form `paths_kept::lemma_persisted_sent` (branch phase-cl-lotfloor) answers for.

## The join with cl-lotfloor (037ea11bc merged in)
- The datagram that ends a connection keeps the life tidy too (`home_tidy::lemma_tidy_cut`): recovery's acts up to the packet that
  ended it (`home_end::lemma_cut_own`), the rest put behind them.
- lotfloor's eviction (the lot after the oldest) and its `Persist` at each take merged into `home_fired::lemma_looked_lot` and
  `lemma_pump_controls`.

## The join: `persists_counted` of a client that stays (row mm-persist-all, closed)
`act_ok::window_left` of such a life asks nothing now. `sent_persisted::lemma_counted_sent_end`: the whole life is `looked` at the end
of the run (`home_tidy::lemma_tidy_upto`), so before each datagram a `persistent_seen` pair is `seen_in_run`
(`home_look::lemma_looked_take`, `lemma_seen_looked`), which cl-lotfloor's `lemma_persisted_end` shows persisted, or the datagram is the
probe of a PTO. `act_ok::life_had` carries it (`sent_persisted::counted_sent`). No premise added, no statement loosened: `acts_left`
asks less.

## Left
`window_left` of a client that moves still asks `persists_counted` (row mm-rec-paths, cl-lotmoved).

## Checked (8b514da77, then at 7ee5bec05 (with shell/home_log and shell/home_ack) `shell/home_look` and `shell/home_fired` with `lemma_timer_looked`, seeds 0-4, last 36cb633cb; `shell/home_fired` seeds 0-4 after `lemma_paused_swept`; `shell/home_look` again after `lemma_swept_ended` and `lemma_swept_calm`, seeds 0-4)
- At 8a430cdb9, seeds 0-4: `quictls/qsg::went`, `shell/home_unit`, `home_look`, `home_log`, `home_run`, `home_rtt`, `home_fired`, `home_tidy`.
  Seed 0: the shell modules that use their lemmas. `cargo test -p quic -p quictls -p shell`, textgate and duvet pass. Red as before:
  proof-callers (`lemma_counted_upto`; the list is over `MAX_UNCALLED`).
- Seeds 0-4: `quic/api_spec::one_due`, `quic/api_spec::one_lot`, `shell/home_look`, `shell/units`, `shell/critic`.
- `shell` whole crate once, seed 0 (the merge of cl-lotarm is over most of it): two proofs that merge broke, both mended
  (`units::sat_Units_transmit`, which now asks the connection's `conn_inv`, and `critic::lemma_open_findings`' guard, which did not ask `r.mad`).
  `quic`'s modules that the merge changed were not run again here.
- `cargo test -p quic -p shell`, textgate and duvet pass. Red: proof-callers (`lemma_counted_upto`, until `persists_counted` leaves; the
  list is over `MAX_UNCALLED`, left to the merge). check-quotes and carryovers fail in files this branch does not touch.

## Checked (after the two cl-lotfloor merges and the join, at ca9cc02a1)
- Seeds 0-4: `shell` `sent_persisted`, `act_ok`, `home_tidy`, `home_fired`, `home_end`, `home_look`, `home_log`, `rooms`, `home_rtt`,
  `decided`, `ruling`, `assembly`; `quic` `conn::{rec_room,tx_build,tx_probe,half_rtt,timers}`, `api_spec::{ld_run,ld_told,ld_acked,conn_vocab::sat}`;
  `quictls/qsg::went`. `home_fired` had two lemmas over the cap on seeds 2 and 3; both split, statements unchanged, and rechecked.
- Seed 0 only: the other direct users of what changed (`home_run`, `home_unit`, `units`, `critic`, `home_judged_life`, `paths_kept`,
  `home_fits`, `home_excepted`), and `quic/api_spec::{one_due,one_lot}` (a comment changed).
- `cargo test -p quic -p quictls -p shell`: 596 passed. Gates pass but proof-callers: `tools/proof-uncalled.txt` has 85 lines, over
  `MAX_UNCALLED` = 84 (the merged branches' lines together; left to the merge).


Handover: the checks are above; the rest of `mm-persist-all` is closed, and what a client that moved still owes is row `mm-rec-paths`.
