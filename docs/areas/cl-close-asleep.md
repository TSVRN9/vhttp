# cl-close-asleep: removing `lives_asleep` from `assembly::unproved` (WIP, stopped by the usage limit)

The premise is not removed. What is left of it is `uses_rest::lives_asleep_rest`.

## Done

- 471ecfe36: every duty `master::lifted` names, of an open connection not queued, client not moved, at every clock read (`uses_rest::rested_duty`).
- Merged `phase-cl-lift2-moves` (8e1536404).
- af4d9dba9 (merged): of an open connection, queued or not, client not moved: 1-RTT probe, Handshake probe of `under_way`, challenge
  (not `owes_wide`'s), `Wake` of `timer_at` before its timer is due (`uses_rest::queued_duty`).

## Checked

- 8e1536404: the changed shell modules and their users on seeds 0 to 3 (seed 0: 627 verified; seeds 1 to 3: 648, 0 failed). Seed 4 stopped, not finished.
- 471ecfe36: shell and os tests; carryovers, requirements, rfc-quantity, duvet and the other gates run by hand, on the merged tree.
- af4d9dba9: its modules on seed 0, on its own tree. **The tree with it merged is not checked.** No `Ready:` line yet. No whole-crate run.

## Left, and the next step

1. Next: check the merged tip (`uses_rest`, `resting`, `settled` and their users, seeds 0 to 4), then hand it over.
2. Closed connections (`Tls`, `Read`, `Fin`, `Reply` with no end shown): WIP, `still.rs` and `shut_silent.rs`, proved but for one lemma over its cap;
   `uses_rest` narrowed there, not checked. Patch: `cl-close-asleep/closed.patch` on branch `claude/cl-close-asleep-proof-dq1pc6` (base 471ecfe36).
3. Queued connections with recovery's queue empty (`Settle`, `Done`, `Retire`, `Echo`, `Stop`, bytes and resets sent again, `under_way` CRYPTO):
   WIP, not checked. Patch: `cl-close-asleep/queued.patch`, same branch (base af4d9dba9).
4. Queued connections with recovery's queue not empty: read off the code, not shown: the premise is false there (docs/areas/cl-moves.md). It needs
   `keeps` to cover them with `moves` counting the pumps, or a pump step that takes more records.
5. Moved clients, and the duties `lifted` does not name.
