# CT-ASM: declassify call sites were bound to the reviewed MIR sites by an unproved script

## Defect

The judge releases a value at every direct call to a declassify shim (`theorem::decl_w`). Nothing in CT-ASM's
statement tied those calls to the MIR declassify sites that TRUSTED.md's `ct-declassify` rows review.

The tie was `scripts/declassify-binary.sh`, an unproved shell gate with no TRUSTED.md row. It read crypto's object
code and checked four things:
- each fn with rows is `#[inline(never)]`;
- each such fn is one symbol;
- each such fn holds as many relocated calls to `crypto::ct::declassify` as it has rows;
- crypto has no other such call.

A wrong or skipped run left the binary's releases unreviewed while ct-check still reported the roots ok.

## How it escaped

The script predates CT-ASM. It was written for the hand audit of crypto's object code (docs/crypto-binary-audit.md),
where an unproved check was the norm. When CT-ASM began releasing at shim calls (CTASM-R13), the binding was assumed
to be the script's job, and nobody asked whether the guarantee now rested on it. CTASM-ATTACK's gap-5 sweep found it
(docs/rca/2026-12-18-ctasm-stmt-root-ok-inline.md).

## Class

A guarantee that the verified claim needs, carried by an unproved script that has no TRUSTED.md row: rule 3's "every
Python or shell gate" is open work, and here it was not even recorded.

## Catch

- **`asm_report_sound` now includes `decl_bind::decl_bound(img, ms, pol)`.**
  - Every offset where `insn_at` decodes a direct call to a declassify shim of known width lies in `[value,
    value + size)` of the one symbol of a dumped instance whose MIR calls a policy `declassify` path.
  - Each such instance is `#[inline(never)]` and either has no symbol (and no clone) or one symbol (no clone).
  - A reviewed fn is an instance of the dump's own crate (`local`: the dump has its item, so its attributes). Each dump
    also holds other crates' fns its closure reaches (tls's has `crypto::p256::p256_ecdh`), with no attributes there;
    the first real-build run failed on those. Such a fn is reviewed in its own crate's dump, and if that crate had no
    dump its calls would bind to no range, so the check would still fail closed.
  - The script's per-fn call count is not carried over. The real build showed why it is no part of the guarantee:
    `gcm::tag_ne` tail-calls its shim (`jmp`), which the statement does not treat as a release, so the count was 0
    against 1 MIR site and the check failed closed for nothing. A duplicated call is the same site, and a lost call
    only costs precision.
- **The exec check is `decl_bound_x`.** It scans every covered image offset.
  - `decode_call::lemma_insn_call` proves that a direct call decodes only from `E8` and four code bytes, so a
    byte-level prefilter misses none.
  - The decoder fails closed on an `E8` it does not decode.
- **The non-vacuity witness `witness_decl_bound` feeds `witness_empty_report`.**
- **The script is deleted,** together with its call in `ct-binary.sh` and its gate-demos block.
  - `tests/attack.rs::declass_call_needs_a_reviewed_fn` covers the unbound case.
  - The real build exercises the bound case through ct-check's asm stage.
- **What stays open:** the link from each MIR site to its TRUSTED row, which is scripts/declassify-gate.sh.
- **Class sweep:** every script that ct-check or ct-binary runs, each checked for a guarantee CT-ASM's claim relies
  on. Two remain, and neither carries part of CT-ASM's claim:
  - `ct-structure.sh` and `ct-inline-lint.sh`, which serve the hand audit;
  - `declassify-gate.sh`, which is outside the binary.
