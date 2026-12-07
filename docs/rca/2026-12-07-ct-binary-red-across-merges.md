# ct-binary.sh failed on phase-sc for two more reasons than its stale digests (phase sc; found by CT-BIN)

Status: the structural rules are fixed on phase-sc-ctbin; the dependents' `D` check is still red, its fix pending the
coordinator (below). ct-binary.sh is in verify.sh, so nothing reached main. C4.

- **Defect 1, structural rules**: F-SHL (merged 1a80ba3) moved RSA's exponent loop from `rsa_pss_sha256_sign` into the
  new `crypto::rsa::rsasp1`, which the signer calls and the shell's Pratt certificates also use.
  `scripts/ct-structure.sh` still named the signer in its `eq`, `callers` and `nojcc-between` rows, so all three
  failed (`0 PLT32 calls`, callers `{ rsasp1 }`, `no call at all`). The rows now name `rsasp1` with the same strength
  (exactly 8 calls, the caller set exactly `{rsasp1}`, the straight span from d's byte load to the eighth call),
  `rsasp1` carries `#[inline(never)]` for the inline lint, and `out rsa_pss_sha256_sign` keeps the signer in the
  lint's list.
- **Defect 2, dependents' `D` check**: since the L-QB merge 7e8b451 (bisected over phase-sc's first-parent history
  from 7321404), tls's units define `verus_builtin::get_variant_field::<tls::config::SigningKey,
  crypto::rsa::RsaPrivateKey>` and `<.., tls::config::SpecSigningKey, crypto::rsa::RsaKeySpec>`. They are Verus
  Erase-mode stubs of a builtin (panic at entry; the first drops its owned argument on unwind), never called, and not
  crypto code; the check matches `crypto::` anywhere in a demangled name, type arguments included, so it fails on
  them. `--update` refuses while it fails.
- **Escape**: ct-binary.sh passed on phase-sc's first-parent history up to bb95a4e (`ok (144 fns)`, the digests of
  7321404). The L-QB merge 7e8b451 turned it red with the two `D` lines alone (no digest diff), and nobody ran it
  there: the sc briefs leave ct-binary.sh to the integrator's verify.sh, and the lane did not run it. Once red it
  stayed red, and later failures piled up behind it: F-QR's siphash and F-CT's gcm_sel moved digests, F-SHL moved the
  exponent loop out from under the structural rules. F-CT, the first task to run it after L-QB, attributed the whole
  failure to digests and deferred it.
- **Class**: C4, a gate a change depends on but does not run (tls's units and crypto's object are ct-binary's inputs).
  Defect 1 is C4 compounded by masking: it arrived while the gate was already red, and a gate accepted red stops
  reporting anything new.
- **Catch**: for defect 1, ct-binary.sh itself (it fails closed on the moved loop), now green on this build, with gate
  demos for every moved row and for `rsasp1` losing `#[inline(never)]`. For defect 2, proposed, not made (the
  permission checker refused the script change with the reason "[Undermining Oversight]", so the coordinator decides):
  a `D` symbol whose normalised body is exactly the Erase-mode ghost-stub template the audit already uses for crypto's
  own stubs (or that template with an owned argument dropped by a landing pad that calls only a non-crypto `drop_glue`
  and `_Unwind_Resume`) is listed as a `G <crate> <symbol>` line of the digests file instead of failing; any other
  body still fails, and a demo plants a non-stub body. For the masking: proposed, not made, a red gate accepted across
  a merge pins its exact error lines, and any line beyond the pin fails the merge.
- **Evidence**: on 86c5d66, `ct-binary.sh` printed the two `tls verus_builtin::get_variant_field::<..>` lines, the
  three `ct-structure:` lines and the digest diff. On this branch the `ct-structure:` lines are gone; the `D` lines
  and the digest diff remain. Bisect (each a Recipe build of the commit): 36fd209, b63ad33, 9191c98 and bb95a4e `ok
  (144 fns)`; 7e8b451 and d392b7f fail with the 2 `D` lines and nothing else.
