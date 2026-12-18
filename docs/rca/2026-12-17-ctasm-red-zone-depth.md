# infer gave a frameless red-zone leaf stack depth 0 (2026-12-17, CT-ASM NUM-B4)

- **Defect**: `infer_call::stack_need` returned the current need unchanged when the deepest `rsp` offset was `>= 0`
  (`if lo >= 0 || lo < -MAX_STACK { return cur; }`). A leaf that never moves `rsp` therefore got depth 0. But the SysV
  ABI lets a leaf use the 128 bytes below `rsp` (the red zone), and LLVM does this. In `quic::cid::reset_scan`
  (`movdqa %xmm1,-0x18(%rsp)`) the certificate claimed 0 bytes, so the judge refused the store ("rule fails at
  93f04"). This was a completeness bug, not a soundness one: the judge checks every stack access against the
  certificate's depth, so it rejected rather than accepted.
- **Fix**: the 128-byte red zone counts at every depth, including offset 0
  (`d = max(-lo, 0) + 128`), so a frameless leaf needs 128 like any other.
- **Escape**: every root checked before had a frame (a `push` or `sub $k,%rsp`), so `lo < 0` held whenever a store
  below `rsp` occurred. No test had a frameless leaf, and the doc comment ("the deepest `rsp`, plus the 128-byte red
  zone") stated the rule the early return broke.
- **Class**: an untrusted producer (infer) that drops a case its own documented rule covers, so the verified judge
  rejects a correct program. It is a precision regression behind a sound verdict, like NUM-W's
  2026-12-15-ctasm-numw-uview.md.
- **Catch**: a test (rule 10 sanity check; infer is untrusted and carries no guarantee, so no proof obligation
  applies). `crates/ctasm/tests/infer.rs::red_zone_leaf_depth` runs infer and `judge::check_cert` on
  `mov %rdi,-0x8(%rsp); ret` and expects depth 128 and an accepted certificate.
- **Evidence**: with the old `stack_need` restored, `cargo test -p ctasm --test infer red_zone` fails (depth 0); with
  the fix it passes. The root `quic::cid::reset_scan` passes ct-front `asm=` (`ok stack=128`).
