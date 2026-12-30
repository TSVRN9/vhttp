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

## Left
1. The open arm: a transmit that evicts.
   - `looked` needs no more than what is had: `lemma_looked_look` takes a `swept` list and packets neither acknowledged nor uncounted,
     which evicted ones in flight are (`decided::agrees` at the step, still to be carried through a transmit's weave, as
     `lemma_paused_stands` does for the timer's).
   - Two lots of one space cannot stand between two `Sent` acts, and no quic change is needed: a poll's evictions come before its
     first packet (`went::lemma_went_transmit`), so none falls between the marks of one datagram, and between the last `Sent` step
     of one and the first of the next there is one at most (`quic::api_spec::one_lot::theorem_one_lot_a_send_rfc9002_6_2`).
   - Only a transmit that evicts and then sends nothing may leave a list not `swept`. No look follows it before the window ends: no
     second eviction (`theorem_one_lot`), and no timer unit before a clock read, at an early transmit by `order::timers_first`, at a
     ready one because its timer is left later than the clock (`wake::sent_later`). So the run's invariant is `swept`, or that.
   - Had for that: `home_fired::lemma_unsent_looked`, the steps of a poll before its first `Sent` keep the acts `looked`, and
     `swept` until a lot is given up. It asks: the unit's start stands, looked, swept and `over`; no `Sent`, `Acked`, `Lost` or
     `Pto` step (`quic::api_spec::ld_fits::poll_act` has none of the last three); one `Evicted` step at most.
   - That last premise is too strong for a space with no ACK yet: `evict_n` is 1 there and `theorem_one_lot` allows the next
     one, up to three rounds a poll. Such a packet is not `due_lost` (no packet after it is named), so those lots keep the list
     `swept`. It needs: `top_named` of the acts' frames is `None` where recovery's `la` is (had for 1-RTT from `sync`; not for the
     spaces before it).
   - Not had besides: the premises for a transmit unit, the weave from the first `Sent` on, the transmit that sends nothing,
     and the run's invariant across the schedule.
2. `persists_counted` itself. The second arm is had from the run, under `sends_keep`: `home_tidy::lemma_tidy_upto`, then
   `home_look::lemma_seen_looked` turns `persistent_seen` of a life's whole acts into `home_judged::seen_in_run`, the form `home_excepted`
   and `home_lots` answer for. Item 1 takes that premise away.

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
