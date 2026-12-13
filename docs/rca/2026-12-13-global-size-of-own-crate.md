# `global size_of usize == 8` in ctasm: "external_body/assume_specification not allowed with --no-cheating"

Defect: ctasm fails `--no-cheating` when it declares `global size_of usize == 8`, while ctmir and crypto pass.
Cause (checked by adding `vstd::prelude::verus! { global size_of usize == 8; }` to ctasm/src/lib.rs and running
`quick.sh ctasm/elf`): Verus lowers a `global size_of` to an axiom item that `--no-cheating` rejects in the crate that
declares it. ctmir and crypto declare none; the only one in the tree is vest_lib's (length.rs:63), which reaches
dependents' proofs but is not checked in their `--no-cheating` run (TRUSTED.md vest_lib row). So it is not an argument
difference: the same flag, an own-crate item against a dependency's.
Not fixable in one line, and not to be fixed: the rejection is the rule (CLAUDE.local.md 1, 3: no assumption in the base).
A ctasm proof that needs `usize` at 64 bits must bound its quantities explicitly (`x <= usize::MAX`, from `s.len()`)
instead of assuming the width. How it escaped: the width was assumed from the habit of vest-dependent crates. Class: an
assumed platform width; closed by the `--no-cheating` gate itself, which rejects it in any own crate.
