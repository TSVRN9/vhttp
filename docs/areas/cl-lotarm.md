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

## Left
1. Two packets with no `loser`, both due: losses of the loss timer or evictions. No violation by the running server is known.
   What is left of it, by pair, at one clock read with no packet between:
   - timer pass, then timer pass: the second declares nothing, since `rs_loss_all` leaves every loss time after `t` (or saturated).
   - eviction, then eviction: a datagram is sent between.
   - eviction, then timer pass: at a `ready` connection every loss time is already after `t`; at another, `timers_first` has no timer
     unit follow.
   - timer pass, then eviction (same unit, the drain's controller acts between): the evicted packet must not be due.
     Same space: `ld_run::lost_step` takes exactly the due ones (`first_lost`), and no sample comes between. Another space: the
     evicted space must have no largest acknowledged packet above what it has in flight. By the handshake that holds (1-RTT takes no
     packet before it is complete, which discards the other two; a Handshake packet discards Initial), but no invariant of quic says
     it in these words yet. `near` does not help: a loss time may be later than the current delay gives (the RTT fell after it was set).
   None of the four is yet said of the acts (`master::due_lost`).
2. `looked` as an invariant over a life's acts: every kind of unit of the home weave. Calm units and packets have their lemmas above.
   Until 1 is proved it does not hold of all units, so `persists_counted` cannot leave yet.
