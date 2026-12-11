# 2026-12-11: the startup loader's proofs were seed-unstable in the shell crate

Defect: on the merged tree `vcache seeds shell 5` failed. `shell::load::pkcs8::lay_rsa` reached 13.0M on seed 4 and
`shell::load::pratt::check_nodes` 9.94M on seed 3; both were under 8M on seeds 0-2 and neither file was edited. UNITS-2 had
the same with `lemma_lucas_bound` and `lemma_c_rsa_arith_ok`.

How it escaped: Z3's search depends on the whole crate's context (every spec fn, axiom and lemma in scope, in declaration
order), so a seed that was cheap before is expensive after unrelated code is added. The loader's proofs (14k lines, heavy
nonlinear arithmetic in `big`, `pratt`, `rsakey`) shared a crate with the shell theorem and units_g, which keep growing; each
shell merge re-rolled the loader's seeds, and only the 5-seed run at the end saw it.

Class: a proof whose cost depends on unrelated code in the same crate. Closed structurally: the loader is its own crate
(`crates/loader`), so its context is its own, and `vcache` caches it on its own; a change in the shell cannot re-roll it. The
class is caught mechanically by `scripts/rlimit-gate.sh` and `vcache seeds loader 5` (every fn under 8M on every seed).
Moving the code also exposed three proofs that had passed only by context luck (`check_node`'s `u64 as usize` casts,
`lemma_ints_ord`, `certs_x`'s final extensional equality); each was restated with its facts stated (step lemma, explicit
bridging asserts) and no ensures changed.
