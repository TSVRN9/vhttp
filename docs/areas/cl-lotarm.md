# cl-lotarm: the second arm of `lost_together`

Item 2 of docs/areas/cl-persist.md, "Left before `persists_counted` can leave". Branch phase-cl-lotarm: phase-srv-int with phase-cl-persist
(0e47e4696) merged.

## Done
`shell::home_look` (dev, seed 0): on acts that are `looked` (two losses of one space by one look have only losses between),
`persistent_seen` is `home_judged::seen_in_run` (`lemma_seen_looked`). `home_judged` is unchanged.

## Left: `looked` over a life's acts
- Two packets of one `loser` frame. Frame passes: a loss step of frame `f` takes packets not fated at `f - 1`, and every earlier loss of
  the packet's steps is fated at `f - 1`, so the losers differ (`fated.rs`, `lemma_mid_upto`).
- Two packets with no `loser`, both due: losses of the loss timer or evictions. A timer unit's passes leave nothing due in any space
  (`rs_loss_all`). An eviction can give up a due packet only in a poll of a connection whose timer was not served in that turn, and then
  no timer unit of it follows before the next clock read (`server.rs`, `halves`). A run of arbitrary units does not have that order:
  it has to become a conjunct of the run, or the eviction has to change. No violation by the running server is known.
