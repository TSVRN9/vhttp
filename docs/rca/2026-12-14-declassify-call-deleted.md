# LLVM deleted p256_ecdsa_sign's calls to crypto::ct::declassify (2026-12-14, CT-ASM DECL-KEEP)

- **Defect**:
  - `crypto::ct::declassify` is the marker CT-ASM's judge reads: a call to a `<crate>::ct::declassify` symbol emits
    `Declass(rdi)` (CTASM-R13). Its body was `#[inline(never)]` identity code, `{ x }`.
  - LLVM's attribute inference (FunctionAttrs) marks such a body `readnone`, `willreturn` and `nounwind`, with its
    argument `returned`. A caller that sees the definition replaces the result by the argument. The call is then dead
    and LLVM deletes it. `#[inline(never)]` only stops inlining, not this.
  - Whether the caller sees the definition depends on the codegen-unit partition. In the shipped build
    `p256_ecdsa_sign`'s object code held none of its four calls (ecdsa.rs:162, 194, 201, 202). It branched straight
    on the limbs of r and s (`or %rdi,%rsi | jns`). `p256_ecdh`, `p256_public_key` and `tag_ne` kept theirs.
  - Effect: the judge rejects the root, because the branch is on a secret it never saw declassified. It fails closed,
    so no unsound verdict was possible. But the root could never pass, and the MIR's declassify accounting (the
    declassify gate's 10 sites) no longer matched the binary.
  - Fix (this commit): `declassify` also carries `#[optimize(none)]` (LLVM `optnone`). FunctionAttrs skips `optnone`
    functions and treats them like an indirect call, so nothing about the body is inferred. The call stays, and so
    does the use of its result. The bool shim's body becomes `mov %edi,%eax; and $0x1,%al; ret`, and the u64 shim's
    does not change. `p256_ecdsa_sign` now holds all four calls and branches on their results
    (`test %rax,%rax | jne`).
- **Escape**:
  - The MIR-level checks see the call, because ctmir reads MIR, where every call stays (`-Zinline-mir=no`).
  - ct-binary pins digests and shapes. It read `p256_ecdsa_sign`'s branches as public by the declassify rows, but did
    not ask where the calls had gone.
  - No check tied a declassify site in the MIR to a call in the object code. The marker's presence was assumed from
    the source.
  - Found by the CT-ASM NUM survey (docs/design/ct-asm.md §15.1, X2).
- **Class**: C14, binary-level constant time below the MIR proof. The subclass is a marker that a binary checker
  relies on and that the optimiser may remove: an identity, no-op or pure call whose only meaning is to the checker.
- **Catch**:
  - `scripts/declassify-binary.sh`, run by `scripts/ct-binary.sh` in every mode. A failure blocks `--update`.
  - It takes every `ct-declassify:` row of TRUSTED.md. `scripts/declassify-gate.sh` pins those rows to the MIR
    report's sites.
  - Each fn holding a site must carry `#[inline(never)]` (`scripts/ct-inline-lint.sh`), so its sites sit in its
    own symbol. This adds `tag_ne`, `fe_from_be` and `sec1_decode_exec`. The last two were inlined into
    `p256_ecdh`.
  - That symbol must exist once and hold exactly as many calls to a `crypto::ct::declassify` instance as the fn has
    rows. Crypto's object code may hold no other such call.
  - A deleted call, a call that moved into another fn's symbol, or an extra copy all fail and name the fn.
- **Evidence**:
  - On the pre-fix build (phase-sc-ctasm 6b3c65e9) the gate prints
    `crypto::ecdsa::p256_ecdsa_sign has 4 declassify sites but 0 calls to crypto::ct::declassify in its object code`.
  - On the fixed build it prints `declassify-binary: 10 declassify sites, each with its call`.
  - Gate demos in `scripts/gate-demos.sh`, `declassify-binary`, run on the real build's split:
    - one call deleted from `p256_ecdsa_sign` fails;
    - `fe_from_be` without `#[inline(never)]` fails;
    - an extra declassify call in a fn with no row fails.
- **Practice compared**:
  - BoringSSL's `value_barrier_w` is an empty `asm` with a `"+r"` operand. `subtle` uses `core::hint::black_box`
    (formerly a `read_volatile`). Each gives the optimiser an effect it must keep.
  - Verus 0.2026.10.04 has no model of `asm!`, `black_box` or `read_volatile`, and vstd specifies none of them. Each
    would need `assume_specification` or `external_body`, which rule 1 forbids.
  - `#[optimize(none)]` is an attribute. Verus verifies the same body (`ensures r == x`), so it adds nothing to
    TRUSTED.md. Unlike an `asm` barrier, its effect is LLVM's pass behaviour, not a semantic guarantee. If that
    behaviour changes, this catch fails, and the judge still fails closed.
