# Budgeted fns whose fills no tick paid, and entry points the cost run skipped (2026-12-22, cl-budget)

- **Defect**:
  1. 26 budgeted fns (byteq `take_front_b`, h3's string, line, frame and response writers, tls's `ser_*_b`,
     `concat4_b`, `hrr_msgs_b`) called `CapVec::new(n)`, which writes `n` slots and takes no Budget, with a
     `tick(n + 1)` of their own beside the call. The amounts were right, but only by hand: a deleted or smaller tick
     verified wherever the fn's cost ensures is an upper bound.
  2. ctmir's relative-cost run (`Mode::CostRel`) selected its roots by the prefix `<crate>::`, so a cost root that is
     a trait impl's fn (`<tls::hs_exec::ServerHandshake<'_> as tls::api::TlsApi<'_>>::on_crypto`) got no line and no
     error.
- **Escape**: Verus proves a cost ensures against the fn's own ticks and is silent about a callee that takes no Budget
  (docs/rca/2026-12-09-uncosted-entry-callee.md). `theorem_cost_rel_mir` sees that work, but the run read fixtures only.
  The second was hidden by the first: no shipped root was a trait impl's fn.
- **Fix**: `CapVec::with_slots_b` ticks the fill in the fn that does it; the callers' stated costs are unchanged. ctcore's
  symbolic relations carry a value through a cast between `u64` and `usize` (`rel_cast`, `pull_exact`), so `tick(c as u64)`
  pays a fill of `c`. The run also selects a root that is the key of one of the crate's own items (`own_key`).
- **Class**: C15, sub-class `sc-budget-unticked`.
- **Catch**: a verified checker. scripts/ct-check.sh runs `ct-front costrel` over the shipped dumps of byteq, wire, h3,
  quic, quictls, tls and shell. `ctmir::pipeline::pipeline` ensures that a report exists only if every item that takes the
  Budget is a cost root (`budget_cover::budget_covered`), so a new budgeted fn cannot be left out. A parameter
  takes the Budget if any type reachable from it in the dump's type table does (references, tuples, generic arguments,
  fields), or if the table does not say what a reached type is made of (`budget_ty`, fail closed; the first form saw one
  wrapper only and missed `&mut Tracked<&mut Budget>`, a tuple and a field). A `cost-rel` line is
  `cost_rel_mir`, proved: every completed run takes at most `k1 * ticks + k0` MIR steps. An unticked loop is `UnpaidCycle`
  and a budget-less callee's linear work `UnpaidLinear`. tools/ct-driver/expected-budget.txt pins each verdict, and the
  unpaid ones are capped.
- **Not caught**: a fn whose verdict is `none .. Unresolved` or `none .. Unsupported` (its MIR is outside ctmir's model), and
  a generic budgeted fn no covered root reaches. Both stay on `sc-budget-unticked` and `sc-budget-roots`. The
  comparison with expected-budget.txt and the cap are scripts/ct-check.sh's, not a proved claim.
- **Evidence**: tools/ct-fixtures/rel `rel_alloc` (paid) against `rel_alloc_beside` (the old form, `UnpaidLinear`), beside
  `rel_loop_no_tick` (`UnpaidCycle`); ct-check.sh's coverage control drops `rel_alloc`'s root and requires the refusal that
  names it, and does the same for `rel_held_ref`, `rel_held_tuple` and `rel_held_field`.
