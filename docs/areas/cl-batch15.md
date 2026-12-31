# cl-batch15: merge batch after batch 13

## First handover: phase-land-paths 74c201245 and the asleep19 join

On ee6fac7fe (cl-batch13's last).

What changed beyond the merge (the master statement did not):
- A reset after a close over a full table is said of the whole life. The plain lives have no loss recovery's acts, so when only the HANDSHAKE_DONE
  dropped under a full table gives the reason, they have none: the invariant asked for (`lemma_closing_drained` from the unit at which the close was
  held) is false of them as stated. It holds of the whole lives, which is what the theorem is about. Done as `closes_beside` does it:
  `client_reset::acts_reset_beside` (`reset_ok`, or `reset_shut_beside`), in `beside::accounts_beside`; `blind_early::lemma_rest_reset` gives
  `acts_reset` of the whole lives.
- `critic::table_close::lemma_beside_rest_rejects` takes `acts_reset` of the plain lives; `lemma_beside_reset_rejects` is new.
- `uses_held::lemma_none_offered`, `client_reset::lemma_reset_new`, `lemma_unit_reset`: proofs only.

Checked by module, seed 0 (`quick.sh`): quictls qsg::rans; shell over_why, client_reset, blind_early, blind_rest, moved_over, lifted, gone_pn, shut_ticks,
shut_silent, critic::clauses, road_upto, gone_tls, uses_held, plain, assembly, resets_left, act_ok, why_run, critic::client_reset, critic::table_close.
over_why, client_reset, blind_early, blind_rest, moved_over, beside pass on seeds 1-4 by `dev.sh`; uses_held too. `cargo test --workspace`, the cheap
gates. Not run: whole crates, ct-check, mutants, acceptance.

## Second handover: phase-land-paths aad2e4cfa

Seven fns split. Checked (seed 0): shell amps, critic::cut_short, critic::decided, home_lasting, paths_cc, paths_q, server.

## Third handover: phase-cl-shutrest f3cf4eff9

The merged tree needed: `gone_fits` to `since_drop(h, ..)` of the base's `master` (the acts left after a drop are not a suffix any more), with
`lemma_since_part` replaced by `lemma_since_unasked` and three lemmas under it; no statement changed. Roadmap row land-paths, which `carryovers` asks
for. Checked (seed 0): shell gone_fits, gone_idle, gone_lead, gone_past, gone_probed, gone_probed_room, gone_spaced, gone_still, gone_brought,
gone_lone, gone_first; `cargo test --workspace`; the cheap gates.
