# A declared-secret parameter's enum variant was silently public (2026-12-18, CTMIR-A1)

- **Defect**: ct-check's claim for a root (`ctmir::pipeline::root_ok`, `ct_mir`) relates two runs whose secret arguments
  agree on their shape (`shape_eq`, design D7: lengths, enum variants and `&mut` targets are public). A `ct::secret`
  parameter whose type has an enum of two or more variants (an `Option`, a multi-variant enum, anywhere inside the type)
  therefore had its variant taken as public, while the `checked ... secret=x` line read as if all of `x` were secret.
  A shipped root had one: `quic::pn::pn_len_sel(full, largest_acked: Option<u64>)`, whose `match` on
  `largest_acked` branches on the variant (whether any packet was acknowledged yet). The value under `Some` was proved
  CT; the variant was not, and nothing said so.
- **Escape**: D7 was stated for the checker's semantics, and the policy accepted `ct::secret` on any parameter type. No
  check compared what `shape_eq` leaves public with what the declaration names secret, and the report line printed the
  declaration, not the claim. Found by the adversarial review CTMIR-ATTACK (fixture `atk_secret_option`,
  tools/ct-fixtures/attack).
- **Class**: C1 DOC-OVERCLAIM: the report line claimed more secrecy than the proof covers.
- **Catch**: caught now, in the proof. `root_ok` (and so `report_sound`) requires `shapes_ok`: every declared-secret
  parameter's value type is `var_free` (no enum of two or more variants, no `&mut` target, through tuples, arrays,
  slices, shared refs, `Vec` elements and single-variant ADT fields) unless the declaration says
  `ct::secret_shape_public(x)`, which the `checked` line prints as its own label (`shape=x`), so the line states exactly
  what is proved. Lengths stay public by D7 and the line says so by the `checked` format's definition. `pn_len_sel` was
  restructured to take `(full, acked: bool, la: u64)`, selecting the distance with a mask, so `largest_acked` stays fully
  secret; `pn_encode_len` (outside the roots, as before) does the `match`. The attack tests in crates/ctmir/tests/attack.rs
  run as normal tests: an unmarked `Option`/enum secret is rejected, a marked one passes with its `shape=` label.
- **Evidence**: on f11db2d7 the attack run reported `root ctattack::fx::atk_secret_enum ok` and
  `root ctattack::fx::atk_secret_option ok`; with the fix both are rejected (`a1_secret_variant_needs_shape_public`). The
  shipped ct-check run rejects no other root (14/14 crypto roots, 25/25 glue roots ok); the one fixture with a secret
  `Option`, `pos_drop_secret_option`, now carries `ct::secret_shape_public(k)` and keeps its pinned verdict. The selftest
  steps of `pn_len_sel` were 32/32/32 (acked) and 29 (none); they are 31 on all four vectors now, so the variant no longer
  shows in the step count.
