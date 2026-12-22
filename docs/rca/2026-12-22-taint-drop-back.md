# The secret-reach check brought nothing back from a drop (2026-12-22, cl-taintsem)

- **Defect**: at a `Drop` in an analysed fn, the reach (crates/ctmir/src/taint.rs, `drop_closed`) only sent taint into the
  drop glue's parameter, and the tag table (crates/ctmir/src/taint_kind.rs, `k_drop`) only sent the tag bit into it. A
  `Drop` impl also writes: through the borrows the dropped value holds. Two flows were missed. (1) A secret the glue
  originates (`orig`) and writes through such a borrow left the borrowed local untainted, so a branch on it passed. (2) A
  secret word the glue puns into an enum behind such a borrow left the borrowed local's tag bit public, so a branch on its
  variant passed `kflow_ok`. A call has both routes (`call_closed`'s arguments, `kback_in`); a drop is a call of its glue
  and had neither.
- **Escape**: the drop rules were written as the entry into the glue, and their comments argue that direction only.
  `t_closed` and `k_closed` state the rules, so a missing one closes trivially, and nothing compares them with
  `sem::drop_step`, which runs the glue on `&mut place` and keeps the memory it wrote. Every drop fixture (`drop_ok`,
  `drop_tag`) looked at a leak inside the glue. Found by stating the noninterference theorem (taint_ni.rs) and reading each
  rule against `sem`'s step.
- **Class**: C12 SEMANTICS UNFAITHFUL (the checker's rules omit a flow of the semantics). Same shape as
  docs/rca/2026-12-08-taint-kind-args-back.md.
- **Catch**: `drop_closed` taints the dropped place's local when the place is tainted or the glue may originate taint
  (`drop_in`), and `k_drop` gives that local the glue parameter's tag bit (`kdrop_back`), unless the dropped value has a
  `ty_free` type (`dfree`): such a value holds no borrow, so its glue writes only the value itself, which the drop leaves
  uninitialized. The alias rules take both bits on to the borrowed local. `drop_pass` and `k_drop_pass` are verified against
  the rules. Gate demos: scripts/gate-demos.sh "taint: a secret a Drop impl originates ..." and "taint: a secret tag a Drop
  impl writes ..." (fixtures `ct_taint::drop_orig`, `ct_taint::drop_back`).
- **Class status**: open, carryover sc-ct-taint-sem. This instance is fixed; the two gate demos are tests of it, not a proof
  of the class: a rule missing from `t_closed` or `k_closed` still closes trivially. The noninterference theorem
  (taint_ni.rs) is to catch one. It is stated only. As first stated it left out a `&mut` inside a struct, as `sem` does, and
  so both fixtures, whose guards are such structs; its runs (taint_nr.rs) now follow one and keep what the glue writes. The
  drop rule's step (taint_ind.rs, `drop_rule`) is a hypothesis so far: removing the rule from the tables breaks no proof yet.
- **Evidence**: on one fixture dump, the checker before the fix exits 0 on both fixtures, and after it exits 3 with `fail
  unlisted` for each. On the shipped dumps the two checkers' reports are byte-identical (exit 0, the same
  tools/ct-driver/taint.txt), so no shipped verdict was wrong. A first cut of the fix without `dfree` failed 11 shipped
  fns, most of them enum drop glues that drop a borrow-free part through `*_1`: false alarms, hence the type test.
