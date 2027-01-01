# cl-sent2: the order of a moved client's acts

Task: `acts_allowed`, `act_ok::order_left` of a client that moved (rows mm-rec-paths, mm-quits-settled). Started from phase-srv-int with
phase-cl-sent1 merged.

## What was asked of every act that turns
Before a clock's reading, a packet or a datagram sent, all that the last packet opened decided is done (`may_go_on`), or the connection
`shuts`. Proved only of a client that stays at one address.

## Done: every act that a view of the run shows
`order_left` asks nothing of an act that stands in the life's acts at a view where its slot is open, or at a later view, if no unit in
between closed the connection but a transmit (`order_run::viewed`): it is proved there, of every life, on however many paths.
- `order_done::done`: nothing that recovery decided is left undone after the acts, and before each turning act in them.
- A datagram: the walk over its packets keeps it (`paths_packet::lemma_all_packet`: after a packet's steps, what is not decided is still
  in flight by the model too).
- A unit that reads none: it sends only above every number that a frame named (`order_run::lemma_quiet_done`).
- A connection's first unit sends no datagram from the life's acts, and an `Act::Path` put after the last packet changes nothing it
  decided (`order_done::lemma_done_turned`).
- A transmit that ends its connection, and one of a connection that is not open: what it sends while open is above every number named,
  and a close is not padded, so no packet of it counts (`order_end::lemma_done_shut`).
- Any unit of a connection that no longer is open: it takes no packet in (`quits_told`'s `deaf`) and sends closes alone
  (`quits_told::lemma_done_dead`).

The premise is weaker: `acts_left` takes the `walked` predicate beside `uncut`, and no conjunct of any statement is dropped or changed.

## Left of the order, of a client that moved
The turning acts of a connection that a datagram or a timer closed: those of that unit, and of every unit after it. For the first, the
walk over a datagram's packets has `done` up to the packet that closes (`paths_packet::lemma_all_packet` is of packets after which the
connection is open), and a timer needs that it takes no packet in. And the three lefts of docs/areas/cl-sent1.md other than this one.

## Checked

act_ok, assembly, critic::premises, home_run, order_done, order_end, order_run, paths_all, paths_born, paths_carry, paths_cases,
paths_fits_run, paths_heard, paths_join, paths_packet, paths_pumped, paths_unit, quits_told, ruling and settled_joined in one run per
seed, seeds 0-4: 534 verified, 0 errors. cargo test and the cheap gates pass. Nearest the 8M limit, each as on the base:
paths_heard::lemma_from_unit 99.3%, paths_pumped::lemma_pg_of 98.6%, paths_heard::lemma_dg_no_drop 95.6%,
paths_heard::lemma_dg_new 90.5%. act_ok::lemma_later_ok went from 0.9M to up to 6.5M with the `walked` premise, `settled` hidden;
without that it is over the limit.

Steps: every act that a view shows (39175a6d6), the transmits after it (aa96cea44), then every unit but a datagram or timer that closes.
