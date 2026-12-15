# A signed window stopped `refine` from cutting a register (2026-12-15, CT-ASM NUM-W)

- **Defect**: NUM-W (c6369723) let 64-bit `Num` ranges hold signed windows (`lo < 0`, §15.2 N2) and guarded
  `fits` with `0 <= lo`, so `refine_imm`/`refine_reg`/`refine_slot`/`refine_test` left a register with a window
  unrefined. §15.2 N2 says the unsigned views "use the window only when it lies inside `[0, 2^64)`", that is, fall
  back to the full unsigned range and still cut it. In hmac_sha256_core (root `62330`, site `ac5fc`) infer's widening
  gave `rsi` `[33, 2^64)`; `inc` moved it to the window `[34 - 2^64, 0]`, the loop-head join gave `rdx`
  `[34 - 2^64, 36]`, and `cmp %rax,%rdx; jae` no longer cut `rdx` to `[0, 33]`: a new failing site
  `(%r9,%rdx,1)`. A precision loss, not a soundness one (every state still described the machine).
- **Fix**: `nvw` (judge_mem.rs, `nvw_x` in post_xm.rs) reads a width-8 `Num` whose window leaves `[0, 2^64)` as the
  full unsigned range, the view N2 names; `refine` cuts that.
- **Escape**: nothing states that `refine` applies to every 64-bit number. The per-root reject lines of ct-check did
  not change either (the root was already rejected at other sites), so only a per-site diff of the analyser's
  failing states (debug patch, every root, before and after) showed it.
- **Class**: a domain refinement that silently stops applying to a value shape a new representation introduces
  (precision regression behind an unchanged verdict).
- **Catch**: a proof obligation. `nvw_x` ensures `w == W8 && v.kind is Num ==> fits(W8, r)`, so any later change
  that makes a 64-bit number unrefinable at the width-8 view fails verification.
- **Evidence**: with the fix the failing-state set of every root equals the base's (b4188fc2) on the dom shipped
  build; without the `Kind::Num` arm of `nvw_x` the new ensures does not hold (`r == v`, `lo < 0`).
