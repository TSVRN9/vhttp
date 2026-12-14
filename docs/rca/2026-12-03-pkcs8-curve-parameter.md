# PKCS#8 P-256 curve parameter transcribed as a wrapped element

- **Defect**: `shell::load::pkcs8`'s first draft (F-SHL SH-6, fixed before its commit 944bb22) read the
  AlgorithmIdentifier's `parameters` for id-ecPublicKey as a constructed element around the OID prime256v1. RFC 5480
  §2.1.1 makes it `ECParameters ::= CHOICE { namedCurve OBJECT IDENTIFIER, .. }`, a bare OID (`06 08 2a 86 48 ce 3d 03 01
  07`). The spec and the exec parser agreed, so Verus proved them equal and every real P-256 key was refused.
- **Escape**: the proof checks the code against the spec. It cannot check the spec against the RFC: that is the fixed
  premise "the specs as the claim's statement" (TRUSTED.md). Nothing ran the parser on a real key until the module's
  sanity test did.
- **Class**: C26 SPEC GRAMMAR MISTRANSCRIBED (new). A wire-format spec that disagrees with the RFC's ASN.1 or ABNF
  while code and spec agree.
- **Catch**: every `shell::load` parser runs on artifacts other tools produced: `load::pkcs8`'s tests and
  `load::tests::loads_p256_and_rsa` load the OpenSSL-made P-256 key and certificate (`crates/server/tests/data`) and an
  RSA key from `scripts/rsa-keygen.py` with an `openssl req -x509` certificate (`crates/loader/tests/data`). Each refusal
  names its reason (`LoadErr`), so a mistranscribed field shows up as the wrong reason, not as a silent refusal. This is a
  test, the lowest catch in the README's order. No higher catch exists: a spec's fidelity to the RFC is the premise
  itself, and only review and use against independent implementations bear on it.
- **Evidence**: the SH-6 implementer's sanity test failed on the OpenSSL P-256 key with the wrapped reading, and passes
  with the bare OID (its report to F-SHL). With the wrapped reading, `pkcs8` returns `None`, so `load` returns `KeyFormat`.
