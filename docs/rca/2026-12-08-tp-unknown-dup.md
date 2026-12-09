# A duplicated unknown transport parameter ID was accepted (carryover sc-cf-tp-dup)

- **Defect**: `rfc_tp_apply` kept a seen-mask for the known IDs (at most 0x10) only, so `1b00 1b00` (the reserved ID 27 twice)
  parsed. RFC 9000 §7.4: an endpoint SHOULD treat duplicate transport parameters as TRANSPORT_PARAMETER_ERROR; the rule has no
  exception for IDs the endpoint does not know.
- **Escape**: the limit sat in a comment on `rfc_tp_apply` ("duplicates of an unknown ID are not detected"), the template of
  docs/rca/2026-12-08-comment-deferral-template.md (C29). The acceptance predicate (`allowed_tp_err_from`) restricted its duplicate
  clause to `id <= 0x10`, so predicate and code agreed on the gap and the iff `lemma_tp_err_allowed` could not see it.
- **Class**: C29 (a gap recorded in prose), and a predicate written from the code's reach instead of the RFC sentence.
- **Fix**: `rfc_tp_from` threads the unknown IDs seen (`unk`) and a repeat is an Err at the end of the blob (`tp_dup`);
  `parse_transport_params` collects them in a `CapVec` of exact capacity `len / 2` and checks them with `h3::frame::ids_have_dup`
  (the verified merge sort of the SETTINGS duplicate check plus a neighbour pass, O(k log k) for k unknown IDs, no quadratic scan,
  no growth). The machine `tp_machine` carries the same list (`theorem_tp` still holds).
- **Catch**: `allowed_tp_err_from`'s clause is `ids.contains(id)` for every ID, and `lemma_tp_err_allowed` proves refusal iff
  `allowed_tp_err`; any parser that accepts a repeat fails that proof. Witness `lemma_allowed_tp_err_unknown_dup` (non-vacuity),
  mutant T4-M2 (drop the clause), test `tp_rejects` (sanity only).
