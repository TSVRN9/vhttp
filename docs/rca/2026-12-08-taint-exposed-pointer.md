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
- **Second half (CT-PROVE3)**: a bodiless callee or a ct-check root (neither analysed) can make such a pointer, and any
  callee with a body that no secret reaches can return a pointer into a static (the static rule failed only a tainted
  read in the same fn): `call_closed` lets a call's result alias only its arguments, so a secret a reached fn wrote through
  that result was followed no further (fixture `ct_taint::leak_cell`, a `&'static mut` from an unreached fn, passed before).
  Caught now by the pointer-origin table (crates/ctmir/src/taint_org.rs, `g_closed`, computed over every fn with a body,
  roots and unreached fns included, before the verdict): a local is marked when it may hold a pointer into a static, a
  thread-local or exposed memory, or one a fn with no body hands out, unless a reviewed `fresh` entry vouches that fn's
  pointers point only into its arguments' memory or a fresh allocation (7 entries, ratchet pin `fresh 7`); marks follow
  assignments both ways (the alias rule), `copy_nonoverlapping`, call results and arguments both ways (into a callee's
  parameters and back from them) and drops. `sites_ok` fails a tainted local that is not free and is marked
  (`fail site-global-pointer`, taint_vd.rs `glob_free_x`). Gate demos: "a secret written through a pointer into a static
  an unanalysed fn returns" (`leak_cell`) and "... a pointer a fn with no body returns" (`leak_ext`, an `extern "C"` fn).
  Rows: the address/pointee and tag/payload splits stay open on their own rows (docs/carryovers.tsv).
