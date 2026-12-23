# infer_g `emit` dropped one target's facts per round (2026-12-18)

- **Defect**: `infer_g::emit` scanned the entries in order and restarted the scan after the first edge whose target
  had a fact the edge could not witness (`drop_at`), with a cap of 64 rounds. A fixpoint with more than 64 such
  drops failed with "gdom: witnesses did not settle". PTR-NARROW's direct narrows (phase-ctasm-ptrnar) keep more
  facts in loop states, and pem_shape_into crossed the cap. Fix: a round now visits every entry and drops every
  unwitnessed fact it meets; the cap now bounds the depth of the drop cascade, not the number of drops.
- **Escape**: the cap was sized for the facts of the roots of its time; no gate measures how many rounds a root
  needs. infer is search (check_cert re-checks every certificate), so the defect cost acceptance, not soundness.
- **Class**: C12 (a bound sized for current inputs silently caps a later, larger one).
- **Catch**: ct-check's pending list: pem_shape_into is not pending, so its "did not settle" reject failed ct-check
  (exit 1) on 6dce9b78's parent; with the fix it passes (ct-check exit 0).
