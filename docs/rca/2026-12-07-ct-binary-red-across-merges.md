# ct-binary.sh failed on phase-sc for two more reasons than its stale digests (phase sc; found by CT-BIN)

Status: both fixed on phase-sc-ctbin: the structural rules name `rsasp1`, and tls's RSA key fields have tls-local
types, so no `D` line is left (the gate itself unchanged). ct-binary.sh is in verify.sh, so nothing reached main. C4.

- **Defect 1, structural rules**: F-SHL (merged 1a80ba3) moved RSA's exponent loop from `rsa_pss_sha256_sign` into the
  new `crypto::rsa::rsasp1`, which the signer calls and the shell's Pratt certificates also use.
  `scripts/ct-structure.sh` still named the signer in its `eq`, `callers` and `nojcc-between` rows, so all three failed
  (`0 PLT32 calls`, callers `{ rsasp1 }`, `no call at all`). The rows now name `rsasp1` with the same strength (exactly
  8 calls, the caller set exactly `{rsasp1}`, the straight span from d's byte load to the eighth call), `rsasp1` carries
  `#[inline(never)]` for the inline lint, and `out rsa_pss_sha256_sign` keeps the signer in the lint's list.
- **Defect 2, dependents' `D` check**: since the L-QB merge 7e8b451 (bisected over phase-sc's first-parent history from
  7321404), tls's units define `verus_builtin::get_variant_field::<tls::config::SigningKey, crypto::rsa::RsaPrivateKey>`
  and `<.., tls::config::SpecSigningKey, crypto::rsa::RsaKeySpec>`. They are Verus Erase-mode stubs of a builtin (panic
  at entry; the first drops its owned argument on unwind), never called, and not crypto code; the check matches
  `crypto::` anywhere in a demangled name, type arguments included, so it fails on them. `--update` refuses while it
  fails. Source: `verus!` gives every enum variant field a spec accessor (`arrow_<Variant>_<i>`, from
  verus_builtin_macros' enum_synthesize, used or not) whose shipped-build body calls `get_variant_field::<Enum,
  FieldTy>`. In 7321404 tls had two codegen units and the instantiation was inlined into its accessor (the 44 `arrow_`
  symbols were there, no `get_variant_field`); L-QB's transcript.rs grew tls to four units, and the instantiations
  became global definitions of their own. Fix: `SigningKey::Rsa` holds `RsaKey(pub RsaPrivateKey)` and
  `SpecSigningKey::Rsa` holds `SpecRsaKey(pub RsaKeySpec)`, both tls structs (structs get no accessors); every contract
  reads the same through `.0`.
- **Escape**: ct-binary.sh passed on phase-sc's first-parent history up to bb95a4e (`ok (144 fns)`, the digests of
  7321404). The L-QB merge 7e8b451 turned it red with the two `D` lines alone (no digest diff), and nobody ran it there:
  the sc briefs leave ct-binary.sh to the integrator's verify.sh, and the lane did not run it. Once red it stayed red,
  and later failures piled up behind it: F-QR's siphash and F-CT's gcm_sel moved digests, F-SHL moved the exponent loop
  out from under the structural rules. F-CT, the first task to run it after L-QB, attributed the whole failure to
  digests and deferred it.
- **Class**: C4, a gate a change depends on but does not run (tls's units and crypto's object are ct-binary's inputs).
  Defect 1 is C4 compounded by masking: it arrived while the gate was already red, and a gate accepted red stops
  reporting anything new.
- **Catch**: for defect 1, ct-binary.sh itself (it fails closed on the moved loop), now green on this build, with gate
  demos for every moved row and for `rsasp1` losing `#[inline(never)]`. For defect 2, the `D` check itself: it reads the
  object code, and a crypto-typed accessor stub that is inlined defines nothing there, so whenever the property breaks
  the check fails. The proposal to list Erase-mode stubs as `G` lines was refused by the permission checker
  ("[Undermining Oversight]") and is withdrawn; the source fix leaves the gate as it was. For the masking: proposed, not
  made, a red gate accepted across a merge pins its exact error lines, and any line beyond the pin fails the merge.
- **Evidence**: on 86c5d66, `ct-binary.sh` printed the two `tls verus_builtin::get_variant_field::<..>` lines, the three
  `ct-structure:` lines and the digest diff. On this branch the `ct-structure:` lines and the `D` lines are gone (tls's
  units define no `crypto::` symbol); the digest diff remains for `--update`. Bisect (each a Recipe build of the
  commit): 36fd209, b63ad33, 9191c98 and bb95a4e `ok (144 fns)`; 7e8b451 and d392b7f fail with the 2 `D` lines and
  nothing else.
- **Defect 3, a doc overclaim found by the read (C1)**: `crates/shell/src/load/big.rs`'s module doc (F-SHL) said
  "Each fn's control flow depends only on its inputs' lengths". `is_one` returns at the first nonzero octet, `eqv`
  short-circuits, and `sub_w`'s borrow is an `if` on the octets; the callers in `load::pratt` branch on values derived
  from the secret primes (carryover sc-load-ct). Escape: nothing checks a module doc's CT claim, and shell had no CT
  root. Class: C1, a stated property no gate checks. Fix: the doc states what holds now and cites sc-load-ct. Catch:
  sc-load-ct's close, load's key checks as ct-check roots (fill SH-CT); the doc claim then rests on that proof.
  In place since SH-CT (2026-12-07): `rsa_arith_ok`, `check_nodes` and `prime_listed` are roots of ct-check's shell
  run, and the module doc states what that run proves. Making them pass found more instances of the class than the
  read listed, each now a reject the roots would raise: `prod_eq`'s inner loop ran once per unit of each factor's
  exponent and `strip` scanned to the first nonzero octet (then left early once the product passed q - 1);
  `add_w` and `mul_small` divided secret sums by 256 (a `DivOps` leak in the MIR model; LLVM emits shifts);
  `check_node`, `factor_cheap_x` and `rsa_arith_ok` short-circuited `||`/`&&` chains on secret clauses, and `q`'s
  parity was a `%`; `check_nodes` returned at the first failing node.
