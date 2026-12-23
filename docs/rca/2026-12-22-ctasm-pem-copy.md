# RCA 2026-12-22: a copy's trip count was a chain of saturating subtractions (pem_text_into)

## Defect

pem_text_into was rejected at a store of its copy loop (5daf0). `pem::copy_range` reads `b[k]` and writes `v[o + (k - s)]`
with a bounds check on each. LLVM vectorised it, and the trip count became the least of three lengths, each a `sub` that a
`cmovb` sets to 0 on a borrow. That bound is a disjunction; CT-ASM keeps one conjunction of linear facts an entry.

## Class

A compiler's form for a source loop with two bounds. `pkcs8::copy_at_into` had it before (COORD-CT39).

## Fix

The source: the octet is read by `crypto::bytes::byte_at`, out of line, as `copy_at_into` does. The loop stays scalar, each
index with its own compare. No rule was added. The cost is one call an octet of a key file's text, at load only; the pinned
steps grow by 2 an octet.

## Catch

ct-check's asm gate: pem_text_into has left tools/ct-asm-pending.txt, so the gate fails if a build vectorises it again.
