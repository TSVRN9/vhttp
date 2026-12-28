# cl-holeids: attribution by the exact place of an ID (RFC 9000 §8.1)

State when the usage limit stopped the work (2026-12-28). WIP, not `Ready`.

## Done
- Clause B: `master::id_made_at` and `id_drawn_by` ask `drawn_at` at exactly `l.ids[n]` (a47fa9ba9).
- Critic: `fixed::lemma_id_claimed_twice_rejects` (red before the change), `lemma_id_reused_rejects` without its no-spare premise, and the near case
  that is still accepted (9b79535dd).
- The server meets it (5c96646f3): `l.ids` records the offset used; two timers of a turn never take one spare (`draws::timers_apart`, `spares.rs`).
- A whole `scripts/quick.sh shell` passed on seed 0 (6640 verified, 0 errors), started after 5c96646f3; later commits are the textgate pin with one
  doubled cfg removed (09fbe6857) and the split of `critic::hello::lemma_hello_accounts` (fcc03ff3e; it was at 9.56M, over the cap).
- All critic modules passed on seed 0 before that split (1765 verified, 0 errors).
- RCA docs/rca/2026-12-28-any-offset-attributed.md, carryover rows.

## Left
1. `critic::hello` and `critic::fixed` on seeds 0-4. A run of the split passed with `lemma_hello_accounts` at 5.75M, but the seed set is not complete.
2. The changed modules and their users on seeds 1-4: draws, drawn, issued, spares, exact, wrote, story, unlucky, turn_lives, attributed, server,
   units_g::impl_units.
3. Every seed-0 module's rlimit under 8,000,000 (`server::Server::part` was 77.5% of the cap).
4. Whole `quick.sh shell` on the final commit, the cheap gates and `cargo test`. `scripts/carryovers.sh` failed here on roadmap's `phase 0-1` merge
   commit, probably because the clone is shallow.
5. Close row `cl-holeids` (evidence `fn:lemma_id_claimed_twice_rejects`), strike O9 from row `cl-witness-audit` and docs/areas/cl-witness.md, then
   branch-handover.

## Next step
Run item 1, then item 2.

## Open, found by reading, no critic lemma yet (rows cl-attr-*)
Replayed Initials give several lives one odcid; a Retry's SCID can be claimed; `came_for` has no upper end; the odcid arm outlasts the Initial keys;
one datagram can be counted and also answered statelessly.
