# cl-recpaths4: `gone_ok` of a client that moved (rows e5-deadlines, mm-rec-paths)

Takes over from session recpaths2 (lost). Base `phase-srv-int`, with `phase-cl-recpaths2` and `phase-cl-goneshut` merged.
The history of steps 4 to 6 and of `gone_moved` is in docs/areas/cl-recpaths.md.

## Done

- `paths_told`'s wording needs nothing settled with recpaths: recpaths2's bd619f4fa and recpaths' cfce60bcd are one change.
- The held close (`gone_held`). `held_close_at` asked "not validated, and silent since" of every `x` with `one_address(h, l, x)`, which is
  empty of a client that moved. It asks it of the address the connection is on (`current_path`). At one address the two are the same, so
  `gone_excused` excuses the same lives as before; no statement in master.rs changed.
- `gone_held::lemma_moved_held`: `gone_ok` of a held close wherever the client has been, like `lemma_moved_packet` and `lemma_moved_ours`.
  Its premises: `gone_took`, the road from the closing packet on (`gone_closed::stays`), and that the close did not fit where the
  connection is by the last clock read.
- `lemma_unfit` (the close did not fit) no longer asks that the client stayed: it takes that the slot's first path goes to `x` and lacks
  room, which `lemma_one_path` gives at one address.

## Left: the first arm of `gone_excused` (`!one_address`) stays

No moved arm can be wired yet:

- `gone_took` and `gone_kept`, which every moved arm takes, are conjuncts of master.rs's `accounts` only of `one_address` lives, and
  `gone_first` and `gone_kept` prove them by `stayed` at that address. A moved life has neither.
- Their proof over several paths reads the server's probe timeout where the connection was closed, so it takes `paths_told` and
  `on_the_road` at that view (`gone_moved::lemma_moved_pto_low`). `paths_told`'s round trip and window are not proved at any view (step 4,
  session recpaths).
- `stays` after the close is not to be had from the acts in general: a challenge unanswered at the close can run out during the closing
  period, and `current_path` then goes back (`path_failed`). A proof over several paths should go from `end_at`, which is fixed at the
  first act after which the connection is ending, and not from the path at the end. Not built.
- The held close of a moved client also wants the server's first path to be the active one (no migration before the handshake is
  confirmed), not proved.

The wiring of the step 4 lemmas into `act_ok` waits for recpaths to hand step 4 over.

## The batch 10 merge

- Conflicts: `gone_excused` kept this branch's text (it excuses strictly less), `over.rs` and `shut_ticks.rs` took `phase-srv-int`'s,
  `gone_tls.rs` this branch's.
- Two proofs failed afterwards. `amps_named` said a dropped datagram was routed as a new connection; a reset token now counts only at its
  connection's addresses (`shell_route`), so what it says is that the table names no connection by ID, which is all it used.
  `gone_pn::lemma_dry` went over the cap and is in four steps. No statement changed.

## Checked

- On the merge with batch 10: `quick.sh quic quictls shell h3` once, seed 0 (`quic`, `quictls` ok; `shell` failed the two proofs above,
  repaired and checked by module); `h3` whole after the repair; `gone_pn` and `amps_named` on seeds 0-4; `gone_held` on seeds 0-4 before
  the merge; `cargo test --workspace`; the cheap gates. `proof-callers` is red on the count alone: tools/proof-uncalled.txt lists the
  lemmas that wait for step 4 and is over MAX_UNCALLED, which the merge sets.
- Not run: `shell` whole after the repairs, seeds of a whole crate, ct-check, mutants.
