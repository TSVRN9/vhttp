# A write inside a union kept only the written value's kinds (2026-12-08, CT-PROVE7)

- **Defect**: the secret-reach check's kind tables (crates/ctmir/src/taint_kind.rs, `k_closed`, CT-PROVE4) write an
  assignment's bits into its place local through `kwrite`. Those bits are typed by the rvalue: a `u8` read gives no
  address bit and no tag bit (`krd` filters by `addr_ty`, `ptr_free`, `enum_free`). A write into a union field
  (`_u.a = x`, `x: u8` secret) set only `_u`'s own-byte bit. A later read of another field (`_u.b`, a pointer or an
  enum) took its address or tag bits from `_u`'s own tables, which the write never set. So a branch on a secret punned
  through the union's fields passed `kflow_ok`. CT-PROVE7's accept table (crates/ctmir/src/taint_acc.rs) copied the same
  rule, so a secret byte read back as the union's bool passed too. The model makes a third route of the same shape. In
  ctcore's semantics a `Downcast` keeps the stored variant's fields (`PE::Variant`), so a field written under one
  variant can be read under another variant's field type. The shipped verdict did not change with the fix: the same 28
  exclusions and no new failure. So no shipped verdict was wrong.
- **Escape**: CT-PROVE4 handled puns at the rvalue: casts and transmutes (`pun`), aggregates of a union or raw pointer
  (`agg_pun`) and `copy_nonoverlapping`. Each of those changes a value's type as it is computed. A field write keeps
  the value's type and changes the view: the place is typed differently from the storage it lands in. No rule looked at
  the destination's type path. `k_closed` and `a_closed` are statements of the rules, so a missing rule closes
  trivially. CT-PROVE7 found it while reviewing the accept table's bool-only read: the same union, written as `u8` and
  read as `bool`.
- **Class**: C12 TRUSTED SEMANTICS / TRANSLATOR UNFAITHFUL (the checker's rules typed a write by its value where the
  storage it lands in has other views).
- **Catch**: `wpun` holds of a place whose type path passes through a union, through a type the mirror does not know,
  or under a `Downcast`. `kwrite` now takes the bits through `wv`, which sets every bit when any is set and the write
  is a pun. `a_write` adds any kind bit of the write under `wpun`. Every write rule (assignment, `SetDiscriminant`, a
  call's destination) goes through these two definitions. `lemma_kwrite_pun` (taint_kx.rs) states the closure: a pun
  write that marks one table marks all of them. `kind_reach` and `acc_reach` are verified against the new rules.
  Gate demo: scripts/gate-demos.sh "taint: a secret byte written into a union's byte field and read as its bool, then
  branched on" (fixture `ct_taint::union_bool`). It fails after the fix, and it passed under the accept table before.
- **Class closure**: a write's kinds are now judged on the destination's side as well as the value's. A rule that types
  storage by the value written must route through `kwrite`/`a_write`, whose signatures carry the body and so the
  destination's type path. A rule that bypasses them shows up as a fixture demo that passes.
