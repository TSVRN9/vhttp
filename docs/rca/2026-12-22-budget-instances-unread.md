# The bodies the server runs were roots of no cost run (2026-12-22, cl-costmaster)

- **Defect**: `budget_cover::budget_covered` ranged over a dump's items. A generic fn is an item with no body, and its
  instances are nobody's items, so ctmir gave them no verdict and named none of them. In the binary's dump (`os-bin`),
  which no run read, 248 bodies take the Budget, `shell::server::Server::turn`'s units, the whole of `QuicServerG` and
  `H3ServerG` among them; 201 were roots of no run. Another 346 were instances in the dumps of quic, h3, tls and byteq.
- **Escape**: the row `sc-budget-unticked` (3) said it ("read only through a root that reaches it"), as open work. No gate
  counted the bodies left out, and ct-check's line "N/768 budgeted fns paid" read as if 768 were all.
- **Fix**: coverage ranges over every instance with a body outside core, alloc, std, vstd and verus_builtin (`budget_inst`).
  A root may be an instance by its full name, type arguments and all (`rel::inst_root`): names are unique in every dump, a
  key is not. The binary's dump is a run. A closure's type names its signature as a fn pointer, which holds no value, so
  the walk no longer takes every closure for a budgeted one. `ghost_adt` knows `verus_builtin::Tracked`, the name rustc
  prints in a crate that names neither vstd nor vest_lib; before that no program of the binary could hold a `tick`.
- **Class**: C15, sub-class `sc-budget-unticked`.
- **Catch**: a verified checker: `pipeline` ensures that a report exists only if `budget_covered` holds of its dump, and a new
  body is refused by name. tools/ct-driver/expected-budget-inst.txt pins the 595 verdicts, by dump.
- **Not caught**: 563 of those are `none` (their MIR is outside ctmir's model). That the binary's dump is among the runs, and the
  comparison with the pins, are scripts/ct-check.sh's.
- **Evidence**: the run refused the old manifest, naming `byteq::capvec::CapVec::<u8>::with_slots_b` in byteq's dump. 24 of
  the binary's 249 bodies are `cost-rel`. The taint claim's roots keep the item meaning (`rel::item_root`).
