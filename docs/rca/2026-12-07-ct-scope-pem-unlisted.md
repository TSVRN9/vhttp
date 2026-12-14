# TRUSTED's CT check scope row did not list the key file's PEM decode (2026-12-07, SH-LOAD)

- **Defect**: TRUSTED.md's "CT check scope" row named what runs on shell's secrets outside its ct-check roots. It listed
  two things: the DER parse of the key file and certificate (sc-load-parse-ct), and `key_x`'s branch on the verdict. It
  did not list the PEM decode that comes before the parse. `pem::pem` scans the PRIVATE KEY and RSA KEY CERTIFICATE
  blocks, and `b64::b64` decodes them; `b64::val` branches on each character's range. The characters encode p, q, d and
  the certificate's integers, so they are secret. The code is unchanged here: carryover sc-load-pem-ct now records the
  gap.
- **Escape**: SH-CT found the secret paths by reading the key checks and the DER parse, working downstream from the
  values the checks take. Nothing follows the secret bytes forward from where they enter, the key file's contents in
  `load`. ct-check checks the roots it is given and says nothing about code no root reaches. The row is prose, and no
  gate reads it for completeness.
- **Class**: C1 DOC-OVERCLAIM: a trust document claims more coverage than holds.
- **Catch**: open, as for C1's other prose claims. The instance is carryover sc-load-pem-ct. Its close makes the decode
  a root, so the row no longer needs the exclusion.
  - The class catch would be a source-side check. A secret source would be declared (the key file's bytes in `load`),
    and the check would fail unless every fn those bytes reach is a ct-check root or a listed exclusion.
  - That check is a ct-front extension, a taint reachability check over the shipped dump, written and proved in Verus
    like the rest of ctmir. It is out of SH-LOAD's scope: SH-LOAD changes no ct-front code.
  - It is proposed for the coordinator, to sit with carryover sc-load-pem-ct.
- **Evidence**: the row's text before SH-LOAD (git show 56f18099:TRUSTED.md, "Outside shell's roots: its DER parse of
  the key file and certificate (carryover sc-load-parse-ct) and `key_x`'s branch on the returned verdict."). The
  branches themselves are in crates/shell/src/load/b64.rs `val`.
