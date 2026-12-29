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

## Left
1. Two packets with no `loser`, both due: losses of the loss timer or evictions. No violation by the running server is known.
   - After a timer unit's pass nothing is due: `quic::conn::timers::rs_loss_all` ensures every loss time left is after `t` (or
     saturated). Not yet said of the acts (`due_lost`).
   - An eviction can give up a due packet only at a transmit of a connection whose timer is due. In the server that happens only when the
     timer was skipped (`server::serve_again`, `!part_fresh`), and then no timer unit of it follows before the next clock read. A run of
     arbitrary units does not have that order: `server_ok_run` needs a conjunct that says it (with `cut_run.rs` and the critics), or the
     eviction has to change.
2. `looked` as an invariant over a life's acts: every kind of unit of the home weave. Calm units and packets have their lemmas above.
   Until 1 is proved it does not hold of all units, so `persists_counted` cannot leave yet.
