# The tag table missed a write through a pointer a followed callee returned (2026-12-08, CT-PROVE5)

- **Defect**: the secret-reach check's tag table (crates/ctmir/src/taint_kind.rs, `k_closed`, CT-PROVE4) passes a tag bit
  back from a call to each argument's base local (`kback_in`). For a callee the reach does not follow, the rule fires
  whenever the call may write through the argument, including when the destination is tainted and not free (the result
  may point into what the argument reaches, `kcond`). For a followed callee it fired only from the callee's parameter's
  own tag bit. A followed callee that returns a pointer into its argument (`fn slot(o: &mut T) -> &mut T { o }`) leaves
  that bit unset when the caller, not the callee, writes a secret tag through the result. The caller's local then kept a
  public tag bit, and a branch on its variant passed `kflow_ok`. The reach `t` had no such gap: `call_closed` taints the
  arguments from a tainted, not-free destination for every callee. So `taint_sound` held of a run that missed a secret
  tag. The shipped dumps' verdict did not change with the fix (the same 35 exclusions and no new failure), so no shipped
  verdict was wrong.
- **Escape**: CT-PROVE4 wrote the followed case from the callee's side (what the callee writes through its parameter)
  and the unfollowed case from the call's side (`kcond`). The two were not checked against `t`'s argument rule, which
  covers the third route, a write after the call through the result. The kind tables are checked only for closure
  (`k_closed`), which is a statement of the rules, so a missing rule closes trivially. Found by CT-PROVE5 while tracing
  where an address bit enters the grow chain.
- **Class**: C12 TRUSTED SEMANTICS / TRANSLATOR UNFAITHFUL (the checker's rules omitted a flow its own reach `t`
  follows).
- **Catch**: `kback_in`'s followed case now also takes the destination's tag bit when the destination is not free and
  the base's type reaches an enum. That is `t`'s destination-to-arguments route, restricted to the tag. `k_closed`
  requires it of every call in every analysed fn, and `kind_reach` (taint_kx.rs, `k_call_pass`) is verified against it.
  Gate demo: scripts/gate-demos.sh "taint: a secret tag written through the pointer a followed callee returned"
  (fixture `ct_taint::back_tag`). The demo passed before the fix and fails after it.
- **Class closure**: every argument rule of the kind tables now has a counterpart for each of `t`'s three argument routes
  (into the callee, back from the callee, back from the destination). A later rule that drops one shows up as a fixture
  demo that passes.
