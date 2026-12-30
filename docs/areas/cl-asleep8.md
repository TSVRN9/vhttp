# cl-asleep8: `lives_asleep_rest`

Takes over from cl-asleep6 (`docs/areas/cl-asleep6.md`). The branch starts at its tip 7de3f4530; phase-srv-int is not merged here
(merging it gave six conflicts, left to the integrator).

## Done

- **The Handshake case of the width half of `owes_wide`.** `paths_wide::lemma_paths_wide` now gives, of each path the server holds to
  carry 1200 bytes, `!owes_wide(h, cfg, l, a, x)` for its address `x`. No statement changed and no server bug was found.
  - `quic`: `path_run::run_may` says of a path's history that a `Validated` event (the handshake) has no `Asked` unpadded before or after
    it (`ask_fits`); `lemma_hs_wide`, `lemma_validated_wide`. It holds because one path only is ever held until the handshake is
    complete (`conn::parts::wf_solo`, now over every path ever held), and that one has asked nothing (`path::lemma_unasked`).
  - `shell`: `amps::narrow_held`, a conjunct of `amp_told`: a challenge sent in a datagram under 1200 bytes is on a path whose history
    is not `asks_wide`.
- Two fns over the cap, both mended: `Paths::answer_at` takes one borrow of its entry (106.6% on seed 3, 48% after);
  `conn::cids` `rewrite_active` is split into `rewrite_fresh` and `rewrite_held` (115% on seed 4, under 25% after). `fresh_dcid` now
  ensures that a false return changed nothing.

## Checked

`dev.sh`, seeds 0-4: `quic` `path`, `api_spec::path_run`, `conn::{accept, parts, api_lemmas, cids, hist, rx, rx_gone, timers,
tx_build, tx_commit}`; `shell` `amps`, `paths_wide`. Seed 0 by module run: every `shell` module that reads `amp_told`. `cargo test` of
quic, quictls and shell; textgate, deps, cost-charge, exec-callers, ask-sites, gates-wired, stub, requirements, duvet, acceptance ok.
Red as before this branch: proof-callers (recpaths', see cl-asleep6) and check-quotes (the `rfc_scope` scope lines). Not run: crates
whole, mutants, ct-check.

## Open

- As in cl-asleep6, "Open": `told_retire` of a moved client, then `unshown`'s other arms.
- `paths_wide::lemma_paths_wide` still waits for its caller (`owes_wide`, cl-asleep7).

## For the reviewer

Requires added, each met by its caller's proof: `Paths::set_validated` (`path_run::asks_wide` of the path's history),
`Paths::take_challenge` (a path the handshake validated is challenged padded only), `Connection::take_path_frames` (the same),
`path::lemma_quiet_push` and `rx::lemma_path_event`; `rx_gone::validate_closed_b` asks `!old.complete` in place of "every path held is
the handshake's". `conn::cids::rewrite_held` and `rewrite_fresh` are new halves of `rewrite_active`, whose contract is unchanged.
Specs that read differently: `path_run::run_may` (+`ask_fits`), `path::quiet` (every `Started` comes after an answer, not only the
trace as a whole), `parts::wf_solo` (over `ever`), `amps::amp_told` (+`narrow_held`). Each is stronger.
