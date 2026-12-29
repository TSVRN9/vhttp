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

## Left
1. `swept` over a life's acts, by kind of unit. Had already: a read, a packet or a datagram sent ends the window
   (`lemma_swept_ended`), and the controller's acts and a probe timeout keep it where the current path stays (`lemma_swept_calm`; a path
   whose check has just failed is left at the next act, so each unit has to say that of its acts). To show:
   - a timer unit: had at each loss step of the unit's time (`home_fired::lemma_paused_swept`, by `home_look::lemma_lost_step_sweeps`:
     no packet of the pass's space is left due and undecided in the acts until then). Still to do: that the connection's clock
     is at the unit's time (`timer_unit` says only that it is not past `t`; `on_timeout` clamps it to the read or later), the pass's steps to the whole
     unit's acts (`woven`, with the controller's between: `lemma_swept_calm`), and `looked` of those acts by `lemma_looked_look`.
   - a transmit: an eviction with a due packet happens only at a connection that was not `ready`, after which `timers_first` has no timer
     unit follow and `theorem_one_lot` no second eviction before a send; `swept` there may need the form "no due packet, or neither can
     come". Evicted packets that are not due are no `one_look` partner at all.
   - the other space: `theorem_one_due_space` (a space with no largest acknowledged has no due packet).
2. None of this is yet said of `master`'s acts: `lemma_looked_look`'s premises are what each unit's proof has to give.

## Checked (8b514da77, last 36cb633cb; `shell/home_fired` seeds 0-4 after `lemma_paused_swept`; `shell/home_look` again after `lemma_swept_ended` and `lemma_swept_calm`, seeds 0-4)
- Seeds 0-4: `quic/api_spec::one_due`, `quic/api_spec::one_lot`, `shell/home_look`, `shell/units`, `shell/critic`.
- `shell` whole crate once, seed 0 (the merge of cl-lotarm is over most of it): two proofs that merge broke, both mended
  (`units::sat_Units_transmit`, which now asks the connection's `conn_inv`, and `critic::lemma_open_findings`' guard, which did not ask `r.mad`).
  `quic`'s modules that the merge changed were not run again here.
- `cargo test -p quic -p shell`, textgate and duvet pass. Red: proof-callers (`lemma_counted_upto`, until `persists_counted` leaves; the
  list is over `MAX_UNCALLED`, left to the merge). check-quotes and carryovers fail in files this branch does not touch.
