# CT-ASM: infer witnessed the seed against a premise other than the one the checker checks

## Defect

`gdom_cert::gseed_x` checks the root entry's facts against `seed_prem` (the seed's windows `p_bound` and its scaled
length links `p_link`). `infer_g::emit_seed` built its own premise from `p_bound` alone. Once infer seeded the link
facts (C5-FIX item 3), every root-entry fact that needs a link was uncoverable at the seed and dropped, so C5 stayed
unusable after D1 and D2 were fixed. The C5 witness fixture (`tests/witness.rs::c5_scaled_link`) found it.

This was an incompleteness, not unsoundness: the checker never accepted anything the premise does not give.

## How it escaped

The checker and infer each built the seed's premise inline. No fixture used `p_link` end to end, and C5 was vacuous
(docs/rca/2026-12-18-ctasm-c5-link-vacuous.md), so nothing exercised the mismatch.

## Class

An infer-side copy of a premise the checker builds: they drift apart, and infer's witnesses then miss facts the
checker would accept.

## Catch

- `gdom_cert::seed_prem_x` (`ensures p@ == seed_prem(seed)`) is the only builder of the seed's premise. `gseed_x`
  and both infer sites (the seeding in `run` and `emit_seed`) call it, so the copies cannot differ.
- The edges already share theirs: infer's `edge` and the checker both build the edge premise with `gprem_x`.
- `tests/witness.rs` gives every premise part and checker extension a fixture that must be accepted through gdom.
