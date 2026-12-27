# A key rollover certificate at the end of the chain was taken for a trust anchor (dq-self-issued-anchor, 2026-12-27)

- **Defect**: fixed; in the server. `load::covered` left a last certificate out of `chain_schemes` when its issuer and subject were one name. That says self-issued. RFC 8446 §4.4.2.2 frees certificates that are self-signed.
- **Effect**: a CA that changes its key certifies the old one with the new, under one name (RFC 5280 §3.2). With such a certificate last, the client's signature_algorithms_cert was not compared with that certificate's scheme, so one signed with SHA-1 went
  to a client that had not offered SHA-1, and a scheme with no SignatureScheme passed the loader.
- **Escape**: the comment quoted the RFC's word (self-signed) over a test of another (self-issued). `spec_cert` read no field that tells them apart, so no proof could ask.
- **Class**: C20 RFC SCOPE: an exemption applied outside the scope its text gives it.
- **Catch**: `load::self_signed` also wants the authorityKeyIdentifier's keyIdentifier to be the certificate's own subjectKeyIdentifier, or absent, which RFC 5280 §4.2.1.1 allows a self-signed certificate alone (`x509::own_key`). `chain_schemes` is proved
  to be `schemes` over `covered`; `lemma_covered_rejects` has the rollover certificate covered, and the self-signed one, with and without the extension, free. An exemption lives in a spec fn named by the RFC's word, with a witness on
  each side of it.
- **Left**: the signature itself is not verified: a certificate whose issuer wrote a wrong key identifier is taken at its word (said at `self_signed`).
- **Evidence**: `rollover_certificate_is_no_anchor` (crates/loader): openssl's chain with a rollover certificate gives two schemes, one before.
