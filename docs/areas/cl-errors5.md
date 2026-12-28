# cl-errors5: the premise `errors_answered` is proved

`assembly::errors_answered` and its two corners, `packets_left::packet_corner` and `first_met::first_corner`, are gone. `assembly::lemma_errors_all` proves
`errors_seen` of every life from the same two facts as `all_opened`: what the walk over a datagram was heard to do.

## What closed it

- errors3 and cl-opened2 meet: the log lists a datagram's packets in the order of the walk, those in error among them, and each entry names its place
  (`quic::api_spec::passes_flat::listed_offs`). A header in error therefore has its turn at its own offset, not after all the others.
- So the lemmas that show a packet that opens to be judged in order (`packets_left::lemma_opened_first`, `lemma_opened_rest`; `first_met::lemma_in_order`)
  hold of one in error too: `opens_under` gives it `packet_at`, which is all they asked beside its turn. `turned_oddly` and `full_oddly` cannot be true.

## Rulings

- RFC 9000 §12.2 ("each is processed individually"): a packet in error is judged at its turn, in front of the packets behind it. No excuse is left that
  looks at another packet of the datagram.

## Rows

`gate-log-offsets` and `gate-walk-errors` ask for nothing any more that a premise of the master theorem depends on; the merge may close them.

## Handed over with

- The merge of phase-cl-errors3 (b540a933e) and phase-cl-opened2 (d0e43ab6b). `quictls` whole, seed 0: every fn under 8,000,000, the nearest
  `qs_met::lemma_listed_at` (7.92M) and `qsg::limit::lemma_received_past` (7.82M). Five seeds not run.
- For the merge: `scripts/rfc-quantity.sh` fails, the vouches of `quic::allowed_accept_err` want a new review since cl-errors2 made the walk stop at a
  packet in error (`tools/rfc-quantity-allow.txt` is the merge's).
