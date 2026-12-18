# CT-ASM: `aff` had no 64-bit `add`/`sub` reg,reg, and the memset stop was blamed on L5's window check

## Defect

`rel_alu::aff` (the affine value an instruction writes, read by NUM's `gen_eq`/`gen_cong`/`upd` and by gdom's L5
`p_xfer` and L9 `wrap_cong`) covered `add`/`sub` with an immediate but not `add`/`sub` reg,reg. Every
`sub %rcx,%r8` was therefore opaque to both domains. memset and memcpy (`sub %rcx,%r8`, `sub %r8,%rdx` after the
`cmp`/`cmovb` head) lost the link between the bulk count and the length, and their `rep stos`/`rep movs` spans
failed: 7 roots stopped at memset's `rep stos %rax` (0xdfea9 in the current os build).

The cutover report attributed the stop to L5's no-wrap check ("not exact by windows; needs `ex` by entailment").
The instruction was never an `Aff`, so `ex` was never asked.

This was an incompleteness, not unsoundness: nothing unproved was accepted.

## How it escaped

The rejection names only a pc ("rule fails at pc"). No tool printed the abstract state there, so the cause was
inferred from the disassembly. The inference picked the wrong one of two missing pieces (the affine form, or the
no-wrap bound).

## Class

A precision stop diagnosed without the abstract state at the stop.

## Catch

- `aff`/`aff_x` now cover `add`/`sub` reg,reg (W8). `sound_rel_alu::lemma_fv_alu` proves the new cases of
  `val_alu` (`wrap(d ± z)`). Every reader of `aff` is generic over it, so the whole crate re-verified unchanged.
- The §16 L5 entailment path that the misdiagnosis asked for now exists as well:
  - `rel_alu::exr` is `ex2` with each no-wrap bound taken from the windows or from a NUM fact of the entry.
  - `sound_rel_alu::lemma_exr` proves it.
  - `gdom_eff::lemma_x1` calls it.
  - `infer_g::mirror_aff` adds the fact when the entry's rows entail it.
- Diagnosis tool: `asmdbg.sh WORKTREE HEXPC OUT` (in the session's sdd directory; it injects a state dump into a
  plain build of ct-front and prints rcx/rdx/rsi/rdi/r8/r9 and the NUM facts at each worklist pop near a pc and at
  every "rule fails"). Each next-stop cause in the L5-ENT report was read off this dump.
