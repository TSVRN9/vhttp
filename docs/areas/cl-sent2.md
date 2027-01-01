# cl-sent2: the order of a moved client's acts

Task: `acts_allowed`, `act_ok::order_left` of a client that moved (rows mm-rec-paths, mm-quits-settled). Started from phase-srv-int with
phase-cl-sent1 merged.

## What was asked of every act that turns
Before a clock's reading, a packet or a datagram sent, all that the last packet opened decided is done (`may_go_on`), or the connection
`shuts`. Proved only of a client that stays at one address.

## Done: every act that a view of the run shows
`order_left` asks nothing of an act that stands in the life's acts at a view where its slot is open (`order_run::viewed`): it is proved
there, of every life, on however many paths.
- `order_done::done`: nothing that recovery decided is left undone after the acts, and before each turning act in them.
- A datagram: the walk over its packets keeps it (`paths_packet::lemma_all_packet`: after a packet's steps, what is not decided is still
  in flight by the model too).
- A unit that reads none: it sends only above every number that a frame named (`order_run::lemma_quiet_done`).
- A connection's first unit sends no datagram from the life's acts, and an `Act::Path` put after the last packet changes nothing it
  decided (`order_done::lemma_done_turned`).

The premise is weaker: `acts_left` takes the `walked` predicate beside `uncut`, and no conjunct of any statement is dropped or changed.

## Left of the order, of a client that moved
The turning acts that no view shows: those of the unit in which the connection stops being open (the datagram that closes it, the
transmit or timer that ends it), and what it does after (closes, clock reads). And the three lefts of docs/areas/cl-sent1.md other than
this one.
