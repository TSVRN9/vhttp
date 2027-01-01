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

## Fourth handover: phase-cl-pathact2 677e074ea, and what the asleep19 join had left unchecked

pathact2: `split_then_no_id`'s test calls `on_timeout_b` with the merged signature; roadmap row cl-pathact2; MAX_UNCALLED stays 89.

The first three handovers checked the modules they changed, not all that the asleep19 join (6057c121b..ee6fac7fe) had touched, and batch13 had
left those unchecked. A `dev.sh` run over all of them found what follows; none changes a statement.
- `quic::api::conn::sat_ConnApi_open` did not verify: the join passed the end of the closing period (3,072,000) as the PTO.
- `quictls::qsg::ops`: `lemma_run_flight` and `lemma_hello_from_open` took `qs_aead_close` where the glue's close is `qs_poll_close`;
  `transmit_run` over the cap (its end is `lemma_run_end`).
- shell: `gone_told::lemma_drain_gone` missed a case; `uses_ended::lemma_end_over` missed `ended_closed`'s bound (shutrest's `ended_for`);
  `sat`'s `lemma_sat_open_inv_c`, `noid_run::lemma_stayed`, `drain_told::lemma_reset_said`, `uses_took::lemma_took_close`,
  `flown::lemma_flown_one` over the line, split or without their hides.

Checked (seed 0): `quick.sh` on the modules named here; `dev.sh` on all modules of the join and of pathact2; `cargo test --workspace`; the gates.
`quic::Connection::poll_transmit` (8.55M, over the line) has a solver of its own: 7.54M.

## Fifth handover: phase-cl-gonemoved6 9c6e789d2

What needed a choice (the statement as merged is the one of each side; nothing further changed):
- MAX_UNCALLED 89 to 98: the lemmas of a moved client that gonemoved6 stages wait for the road induction (rows mm-path-act,
  cl-gonemoved-tls-road). gonemoved6 itself fails `proof-callers`.
- `gone_road`: this side's `held_close_at` asks `took_far`, which is wider than gonemoved6's `took_last`. The four staged road lemmas of held
  closes keep gonemoved6's scope (`took_last` in their premises). A history with `took_far` only is not covered by them; they have no caller.
- `critic::cut_short`: gonemoved6's two new rejecting lemmas restated with this side's case of the first read past the deadline.
- Over the limit in the merged tree, split with no contract change: `Paths::abandon_at`, `Connection::fresh_dcid`, `part_from`, `home_first`'s
  step (quic), `lemma_unfit_either`, `lemma_pump_room` (shell). gonemoved6 itself has `fresh_dcid` and `rewrite_active` over.
- Mutant patches BURST-M4, T1-M1, T1-M7 regenerated: stale since ee6fac7fe.

Checked: `quick.sh quic/conn::cids`, `quic/path`; `dev.sh` on the merge's modules, quic cids and path on seeds 1-4; `cargo test --workspace`; the
cheap gates. Not run: whole crates, ct-check, mutants.

## phase-cl-shutrest2 eb6302bb4

Its quic changes are not taken. They say (`held::hs_logged`, `shut_proved`) that a closed connection which took a Handshake packet has one
recorded or the handshake's path validated; this side's `hs_logged` already says that the path is validated for every Handshake packet received,
the last one too, which implies it. No shell proof of shutrest2 names them. Its shell and quictls changes are taken as they are, with `calm_acts`
in `born_shut`'s merged ensures.

## phase-cl-pathact3 and phase-cl-asleep23
- asleep23 said the failed handshake's lemmas of `gone_tls` of the acts judged (`jud`) and of a home address (`acts_home`). The join keeps the moved client's lemmas
  (`lemma_born_mild`, `lemma_born_prefix`, `lemma_newborn_tls`) without an address, now over `jud`; `quiet_end` takes the life here (`lone_last`), and
  `uses_tls` says it of the cut life (`lemma_cut_failed`).
- `lemma_tls_over` here asks where the connection was (`current_path`), so `uses_tls` shows it (`lemma_case_path`).
- Split for the rlimit: `lemma_newborn_floor`, `lemma_time_le`, `lemma_case_path`, `lemma_head_of`.
- pathact3's `stranded.rs` test calls `on_timeout_b` with our `ids` argument.

## phase-cl-asleep24
Merged as it stands (`lifted.rs` keeps its `pub(crate) lemma_lift_each`). `work_rest` of the server was over the cap after the earlier
merges; its transmit and closing proof are in `work_send`.

## phase-cl-joinlives 86f3125ad: not merged
It was built on main 73abe3cd5. This branch has main's later path proofs in its own form, so the two conflict in some 90 files outside
the mutants: over 300 places against git's own base, about 700 against 73abe3cd5, most in `paths_*`, `gone_paths*`, `road_units` and
`server.rs`. Nothing of it is here. The way in is its owner's port onto this branch's tip, as it was ported onto 73abe3cd5.
