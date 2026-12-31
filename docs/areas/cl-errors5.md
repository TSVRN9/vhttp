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

- phase-srv-int 5a3fa5aa2 (batches 9 and 10) and phase-cl-errors3 3cef1cfad merged. The passes and batch 10 meet in `quictls::qsg::logrx`: each pass keeps
  what `on_datagram`'s one walk was proved to keep (no allowance without a packet taken, a close with no reason octets, none refused before the last).
- `quic`, `quictls` and `shell` whole, seed 0: every fn under 8,000,000. `cargo test` of the three, `ct-check.sh`, `mutants.sh check` and the cheap gates
  pass, but the one below. Five seeds of the merged tree not run.
- For the merge: `scripts/proof-callers.sh` fails on the count alone, `tools/proof-uncalled.txt` has 84 lines and `MAX_UNCALLED` is 83. Both sides'
  lines are wanted: `quic::lemma_pass_error` and `quic::lemma_passes_cover` (the passes) beside batch 10's three of cl-gone.
- The vouches of `quic::allowed_accept_err` are renewed (`tools/rfc-quantity-allow.txt`, `tools/rfc_quantity.py`).

## `resets_answered`

Goneids' 5e3bafdb1 (a `Reset` also where the logs after the datagram still give its token) with close-resets 85d652479 (a token drains only from a path
its ID was sent on) and phase-srv-int 1a8d14fe4. Narrowed, not proved: `reset_corner` is left with

- the datagram's first ID names another connection (close-resets; row reset-token-addr, docs/rca/2026-12-28-reset-token-behind-another-connections-id.md);
- `given_elsewhere` without `given_to_another` (done since, docs/areas/cl-toldcorner.md: the shell asks every owner).

The "longer than a UDP payload" clause is gone: no unit takes such a datagram (`lemma_one_own`).

Checked: `quic`, `quictls` and `shell` on five seeds, every fn under 8,000,000 (the fns that went over were re-run by module); `cargo test` of the three,
`ct-check.sh`, `mutants.sh check`, cheap gates.

Seams of the merge: `quictls::resets` says of the drain which path it was; a reset now keeps a close that was recorded, so no packet refused behind a
reset follows from the order of the acts (`shell::refused_when::resets_end`), not from "a reset connection records no close".
