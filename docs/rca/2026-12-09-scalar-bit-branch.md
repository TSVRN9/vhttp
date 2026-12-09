# A branch on the private scalar's bit in the shipped scalar_mult_ct (2026-12-09, AEAD-COST)

- **Defect**: from KX-COST (4fcc0b55, 2026-12-08) to phase-sc at 02ff7cf0, the shipped `crypto::p256::scalar_mult_ct`
  held a conditional jump on a bit of the secret scalar `k`. `sel_pt` computed its mask inline
  (`0u64.wrapping_sub(b)`), and once inlined into the bit loop LLVM lowered the `inf` select into
  `bt %rax,%r12; setb %al; jae a0`, where `%r12` is the scalar byte `k[j]`: bit 0 loads `q.inf` from the stack, bit 1
  takes `xor %edx,%edx; jmp a8`. That is one branch per scalar bit, 256 per ECDH or ECDSA signature or public-key
  derivation, on the TLS ephemeral key share and the ECDSA nonce. Both phase-sc's pinned digest (2690b17c...) and
  KX-COST's (3dd12800...) are this shape: 109 instructions, 4 conditional jumps, where SH-COST's build had 103 and 3.
  main is not affected (its scalar_mult_ct has another digest, 4cb88522..., and sc is not merged).
- **Escape**: the MIR checker (ct-check) sees `sel_pt`'s and/or data flow, which is constant time; the branch exists
  only in LLVM's output. ct-binary detects that a digest changed, but nothing checked the jumps of scalar_mult_ct:
  its structural rules pin `ct_mask`, `select_n`/`cond_sub`, the RSA exponent loop and `scalar_in_range`, not the
  P-256 ladder. KX-COST's update record (docs/crypto-binary-audit.md, 2026-12-08) read scalar_mult_ct as "3 jumps
  (window counter `jae`, byte counter `je`, k-length bound `je`) ... `jb` became `jae` on the same counter". The text
  it pinned had 4: the counter's `jb` did become `jae`, and a second `jae`, on `bt`, was taken for the same change.
  The record's counts were typed by hand and nothing compares them with the text. The audit doc's own warning (the
  `sext(i1)` select pattern in `select4` and `scalar_mult_ct` "kept their masks ... a property of this compiler at
  this CGU partition, not a guarantee") named the risk; RSA's `select_n` had already been moved behind `ct_mask` for
  the same reason, the P-256 select had not. AEAD-COST found it by building phase-sc's base and listing every
  conditional with its flag producer.
- **Class**: C14 BINARY vs MIR CT (a select on a secret that the compiler turns into a branch), with a C1 part (an
  audit record's hand-typed count that the text contradicts).
- **Fix**: `sel_pt` is `#[inline(never)]` and takes its mask from `crate::bignum::ct_mask`, the RSA select's
  out-of-line mask, and selects all nine words with that mask. `scalar_mult_ct` is `#[inline(never)]`. AEAD-COST's
  build has no conditional jump in scalar_mult_ct except its two loop counters and the k-length bound.
- **Catch**: ct-structure rules, so any build where the select is not the masked straight-line code fails ct-binary:
  `straight crypto::p256::sel_pt` (no jcc, cmov or setcc), `calls crypto::p256::sel_pt crypto::bignum::ct_mask 1 eq`,
  `calls crypto::p256::scalar_mult_ct crypto::p256::sel_pt 1 eq`, `callers crypto::p256::sel_pt
  crypto::p256::scalar_mult_ct`, and ct_mask's callers include sel_pt. ct-inline-lint requires `#[inline(never)]` on
  each fn the rules name. For the C1 part (carryover rca-scalar-bit-branch, closed by CT-SHAPE): `scripts/ct-binary.sh --update` writes `tools/ct-binary-shape.txt` (per fn the instruction count, the jump count, each conditional jump with its flag producer, targets masked); check mode fails unless it equals the build's and unless every shape line that changed since the previous digests commit appears verbatim in docs/crypto-binary-audit.md, so a record's counts come from the build; scripts/gate-demos.sh covers a hand-edited shape file, a retyped count and a missing listing line. This regime is to be replaced by CT-ASM's Verus-proved checker.
