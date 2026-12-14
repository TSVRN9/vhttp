# ct-binary's audited structure depended on codegen-unit partitioning (2026-11-16, phase 9b4 Task 7a)

- **Defect**:
  - `scripts/ct-binary.sh`'s structural checks named a shape the source never asked for. Those checks are: `ct_mask`
    called at least 8 times from `rsa_pss_sha256_sign`, and once each from `cond_sub` and `select_n`, with `select_n`
    and `cond_sub` out of line.
  - The source has two `ct_mask` call sites, in `cond_sub` and `select_n` (bignum.rs). Only `ct_mask` and
    `scalar_in_range` carried `#[inline(never)]`.
  - The 8 calls the audit read in the signer were `select_n` inlined at its 8 unrolled exponent-bit sites, beside an
    out-of-line copy of `select_n`. Both held only because rustc happened to split the crate into 2 codegen units.
  - 9b4 Task 7a moved `gctr_append`, `aes128_gcm_seal` and `aes128_gcm_open` onto `byteq`'s `CapVec`. That made the
    crate 1 unit. `select_n` was then inlined everywhere and the signer's direct `ct_mask` calls fell to 3.
  - Adding `#[inline(never)]` to `select_n` alone gave 0 direct calls and 9 calls to `select_n`.
  - The barrier was never broken: every mask still went through an out-of-line `ct_mask`. But the gate described an
    accident of inlining, not the design.
- **Escape**:
  - The gate checked the read shape and nothing tied that shape to the source.
  - The 2026-11-03 read recorded the 8 call sites as structure. Under protocol step 2, a unit-count change only meant
    "re-read everything". No rule required that a fn the structural checks name be out of line by its own source.
  - The 5e final review had already seen the partition move (5 to 2 units, catalog `5e final I2`). That finding was
    fixed by documentation only.
- **Class**: C14, binary-level constant time below the MIR proof. This entry's subclass is a gate assertion whose
  truth depends on the compiler's partition heuristics.
- **Catch**:
  - `scripts/ct-inline-lint.sh`, run first by `scripts/ct-binary.sh` in every mode, fails unless every fn in
    ct-binary's `$outline` list carries `#[inline(never)]` right above its `fn` line, and is defined exactly once. The
    list covers `ct_mask`, `scalar_in_range`, `cond_sub`, `select_n`, the signer, `p256_public_key`, `p256_ecdh` and
    `p256_ecdsa_sign`.
  - ct-binary also fails if a structural row names a fn missing from `$outline`.
  - The owner's rule of 2026-11-16 replaces the signer's row: at least 8 calls to `select_n`. `select_n` and
    `cond_sub` each keep exactly one `ct_mask` call (an `eq` row), and `ct_mask` stays `mov/neg/ret`.
  - The structural check itself is a catch of this class. It did fire, on the 1-unit build, which is how this was
    found.
- **Evidence**:
  - ct-binary on the 1-unit build without the attributes printed:
    - `rsa_pss_sha256_sign has 3 PLT32 calls to crypto::bignum::ct_mask, the audit read 8`;
    - `crypto::bignum::select_n is not one out-of-line function`.
  - With the attributes and the new rule, the structural checks pass on the same 1-unit build.
  - Gate demos in `scripts/gate-demos.sh`, `ct-inline-lint`:
    - a copy of `crates/crypto/src` with `select_n`'s `#[inline(never)]` deleted fails with `crypto::bignum::select_n
      has no #[inline(never)]`;
    - a named fn that does not exist fails;
    - no PATH fails.
  - The re-read of all 38 functions is recorded in `docs/crypto-binary-audit.md`, Gate records, 2026-11-16.

## Follow-up: the replacement row counted dead code (2026-11-17, Task 7a fix round 1)

- **Defect**: the 2026-11-16 signer row, "at least 8 calls to `select_n`", passed on the 8 calls in LLVM's `nl == 0`
  clone of the exponent loop. That clone is dead under `rsasp1`'s `k >= 256`. The live loop called `select_n` once per
  bit, inside a loop with inlined `mont_mul_n`. A later build that turned the live mask into a branch would have kept
  the row green. The clone appeared because `mont_mul_n` was inlined into the signer, and its `nl` loops gave LLVM a
  reason to version on `nl == 0`.
- **Escape**: a whole-function relocation count cannot tell live code from dead code. The 2026-11-16 read named the
  clone, but nothing turned "the counted calls are live" into a check. The Task 7a review found it.
- **Class**: C14, the same subclass: a gate assertion whose truth depends on how LLVM shapes code, here on its loop
  versioning.
- **Catch**: the checked property moves to code where every instruction runs.
  - `pow_step_ct` and `mont_mul_n` carry `#[inline(never)]`. The signer now calls `pow_step_ct` exactly 8 times, one
    unrolled byte, and the clone is gone.
  - `scripts/ct-structure.sh` holds the rules, and its `--outline` list feeds `ct-inline-lint.sh`, so every named fn
    is out of line by its source:
    - `eq` call counts;
    - `straight pow_step_ct`: no conditional or indirect jump, no cmov, no setcc;
    - `callers`, dump-wide, for `pow_step_ct` (only the signer; fix round 2), `select_n`, `ct_mask` and
      `scalar_in_range`. A dead copy can only add a caller, which fails, and a live exponent loop moved into another
      fn shows up as a second caller of `pow_step_ct`;
    - `nojcc-between rsa_pss_sha256_sign pow_step_ct`: no conditional or indirect jump from the byte load (the last
      `movzbl` before the first call) to the last call, which covers the load, the 8 bits' extraction and the 8 calls
      (fix round 2; round 1 started the span at the first call, after bit 7's extraction).
  - A dead clone that calls `pow_step_ct` breaks the `eq 8` count. A dead clone that inlines `pow_step_ct` adds a
    caller of `select_n`.
- **Evidence**: gate demos in `scripts/gate-demos.sh`, each on a copy of the real build's split dump:
  - a branch on the bit, and a cmov, in `pow_step_ct` (`straight`);
  - `select_n` inlined into `pow_step_ct` (`calls`, `callers`);
  - a second `select_n` caller (`callers`);
  - a ninth `pow_step_ct` call in the signer (`eq`);
  - a jcc between the signer's `pow_step_ct` calls, and no such call at all (`nojcc-between`);
  - `pow_step_ct` without `#[inline(never)]` (`ct-inline-lint`).

  The read is in docs/crypto-binary-audit.md, Gate records, 2026-11-17.
