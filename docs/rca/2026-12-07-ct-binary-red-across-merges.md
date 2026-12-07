# ct-binary.sh failed on phase-sc for two more reasons than its stale digests (phase sc; found by CT-BIN)

Status: the structural rules are fixed on phase-sc-ctbin; the dependents' `D` check is still red, its fix pending the
coordinator (below). ct-binary.sh is in verify.sh, so nothing reached main. C4.

- **Defect 1, structural rules**: F-SHL (merged 1a80ba3) moved RSA's exponent loop from `rsa_pss_sha256_sign` into the
  new `crypto::rsa::rsasp1`, which the signer calls and the shell's Pratt certificates also use. `scripts/ct-structure.sh`
  still named the signer in its `eq`, `callers` and `nojcc-between` rows, so all three failed (`0 PLT32 calls`,
  callers `{ rsasp1 }`, `no call at all`). The rows now name `rsasp1` with the same strength (exactly 8 calls, the caller
  set exactly `{rsasp1}`, the straight span from d's byte load to the eighth call), `rsasp1` carries `#[inline(never)]`
  for the inline lint, and `out rsa_pss_sha256_sign` keeps the signer in the lint's list.
- **Defect 2, dependents' `D` check**: since the L-QB merge 7e8b451 (bisected over phase-sc's first-parent history from
  7321404), tls's units define `verus_builtin::get_variant_field::<tls::config::SigningKey, crypto::rsa::RsaPrivateKey>`
  and `<.., tls::config::SpecSigningKey, crypto::rsa::RsaKeySpec>`. They are Verus Erase-mode stubs of a builtin (panic at
  entry; the first drops its owned argument on unwind), never called, and not crypto code; the check matches `crypto::`
  anywhere in a demangled name, type arguments included, so it fails on them. `--update` refuses while it fails.
- **Escape**: ct-binary.sh had been red on phase-sc since the first merge that changed crypto's object code after the
  last digest write (7321404), for a known reason (digests needing a read, deferred to a later task). F-SHL and L-QB did
  not run it (the sc briefs leave it to the integrator), and the integrator's verify.sh saw a gate that was already red.
  A red gate accepted for one reason hid two new ones. F-CT's report attributed the failure to digests alone.
- **Class**: C4, a gate a change depends on but does not run (crypto's object and tls's units are ct-binary's inputs);
  here compounded by masking: a gate accepted red stops reporting anything new.
- **Catch**: for defect 1, ct-binary.sh itself (it fails closed on the moved loop), now green on this build, with gate
  demos for every moved row and for `rsasp1` losing `#[inline(never)]`. For defect 2, proposed, not made (the permission
  checker refused the script change as weakening a gate, so the coordinator decides): a `D` symbol whose normalised body
  is exactly the Erase-mode ghost-stub template the audit already uses for crypto's own stubs (or that template with an
  owned argument dropped by a landing pad that calls only a non-crypto `drop_glue` and `_Unwind_Resume`) is listed as a
  `G <crate> <symbol>` line of the digests file instead of failing; any other body still fails, and a demo plants a
  non-stub body. For the masking: proposed, not made, a red gate accepted across a merge pins its exact error lines, and
  any line beyond the pin fails the merge.
- **Evidence**: on 86c5d66, `ct-binary.sh` printed the two `tls verus_builtin::get_variant_field::<..>` lines, the three
  `ct-structure:` lines and the digest diff. On this branch the `ct-structure:` lines are gone; the `D` lines and the
  digest diff remain. Bisect: 36fd209 0, bb95a4e 0, 9191c98 0, b63ad33 0, 7e8b451 2, d392b7f 2 `D` lines.
