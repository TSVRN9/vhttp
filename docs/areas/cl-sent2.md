# cl-sent2: the order of a moved client's acts

Task: `acts_allowed`, `act_ok::order_left` of a client that moved (rows mm-rec-paths, mm-quits-settled). Started from phase-srv-int with
phase-cl-sent1 merged.

## What was asked of every act that turns
Before a clock's reading, a packet or a datagram sent, all that the last packet opened decided is done (`may_go_on`), or the connection
`shuts`. Proved only of a client that stays at one address.

## Done: every act that a view of the run shows
`order_left` asks nothing of an act that stands in the life's acts at a view where its slot is open, or at a later view that only the
connection's own transmits have added to it since (`order_run::viewed`): it is proved there, of every life, on however many paths.
- `order_done::done`: nothing that recovery decided is left undone after the acts, and before each turning act in them.
- A datagram: the walk over its packets keeps it (`paths_packet::lemma_all_packet`: after a packet's steps, what is not decided is still
  in flight by the model too).
- A unit that reads none: it sends only above every number that a frame named (`order_run::lemma_quiet_done`).
- A connection's first unit sends no datagram from the life's acts, and an `Act::Path` put after the last packet changes nothing it
  decided (`order_done::lemma_done_turned`).
- A transmit that ends its connection, and one of a connection that is not open: what it sends while open is above every number named,
  and a close is not padded, so no packet of it counts (`order_end::lemma_done_shut`).

The premise is weaker: `acts_left` takes the `walked` predicate beside `uncut`, and no conjunct of any statement is dropped or changed.

## Left of the order, of a client that moved
The turning acts that no view shows: those of the datagram or timer in which the connection stops being open, and those that any unit
but its own transmit adds after it (datagrams read while closing or draining, clock reads). And the three lefts of
docs/areas/cl-sent1.md other than this one.

## Checked

act_ok, assembly, critic::premises, home_run, order_done, order_end, order_run, paths_all, paths_born, paths_carry, paths_cases,
paths_fits_run, paths_heard, paths_join, paths_packet, paths_pumped, paths_unit, ruling and settled_joined in one run per seed, seeds
0-4: 481 verified, 0 errors; order_run again on each seed after its last split. cargo test and the cheap gates pass. Nearest the 8M
limit, each as on the base: paths_heard::lemma_from_unit 99.3%, paths_pumped::lemma_pg_of 98.6%, paths_heard::lemma_dg_no_drop 95.6%,
paths_heard::lemma_dg_new 90.5%. act_ok::lemma_later_ok went from 0.9M to up to 6.5M with the `walked` premise, `settled` hidden;
without that it is over the limit.

Steps: every act that a view shows (39175a6d6), then the transmits after it (aa96cea44).
