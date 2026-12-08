# The secret-reach check followed no pointer made from an exposed address (2026-12-08, CT-PROVE2)

- **Defect**: the taint run (crates/ctmir/src/taint.rs) tracks a secret per (fn instance, local): a pointer local's taint
  stands for its pointee's, the alias rule taints the base locals a tainted non-free place reads, and `sites_ok` fails a
  tainted pointer read from a static. A pointer made by `Cast(PointerWithExposedProvenance, ..)` (`with_exposed_provenance`,
  an integer turned back into a pointer) may alias any allocation whose address was exposed, so a secret written through one
  reaches memory no local names, and a later read of that memory in a reached fn carries no taint. `sites_ok` failed no such
  cast, so `taint_sound` held of a run that missed the flow. No dump the check reads holds the cast today (no fn reached a
  secret through one), so no shipped verdict was wrong.
- **Escape**: found by CT-PROVE2's review of the alias rule while narrowing it to base locals. The model's premise (every
  pointer is a local's borrow, a static's address or a callee's result) was stated only in prose; `stmt_flow_ok` fails the
  cast only when its integer operand is tainted (a cast that makes a pointer from a secret), not a cast of a public address
  that a secret is then written through, and no spec named the premise, so no proof obligation reached it.
- **Class**: C12 TRUSTED SEMANTICS / TRANSLATOR UNFAITHFUL (the checker's semantics omitted a construct of MIR it reads).
- **Catch**: `sites_ok` now requires `stmt_site_ok` of every statement of every analysed fn (every fn with a body in a
  dump the check reads that is no ct-check root, reached or not), which fails `Cast(PointerWithExposedProvenance, ..)`
  outright (`fail site-exposed-pointer`, taint_vd.rs `stmt_ok_x`, verified against the spec), so `taint_sound`'s premise
  covers the cast in all of them. Gate demo: scripts/gate-demos.sh "taint: a pointer made from an exposed address" (the
  canned dump with one cast's kind changed, since the fixture crate itself must pass).
- **Open half**: a bodiless callee or a ct-check root (neither analysed) can make such a pointer, and any callee with a
  body that no secret reaches can return a pointer into a static (the static rule fails only a tainted one): `call_closed`
  lets a call's result alias only its arguments, so a secret a reached fn writes through that result is followed no
  further. Closing it means a tainted non-free call destination makes its callee reached with
  its return local tainted (and a bodiless one a reviewed entry), a change to the reach's premise tracked as open row
  sc-ct-taint-alias with the address/pointee split it belongs to.
