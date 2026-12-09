# A second ClientHello that changed an unknown extension was accepted (found 2026-12-07 by the comment audit)

- **Defect**:
  - `crates/tls/src/server.rs` `spec_same_except_shares` stated RFC 8446 §4.1.2 ("the client MUST send the same
    ClientHello without modification, except as follows") as equality of the parsed ClientHello's typed fields
    (random, session id, cipher suites, versions, groups, signature algorithms, ALPN, server name, transport
    parameters). The parse keeps only the extensions the server reads, so a CH2 that added, removed, reordered or
    changed any other extension was equal under the projection and was accepted.
  - The exec compare (`ch_parser`) mirrored the projection exactly, so spec and code agreed and the proof passed.
  - Fixed in 290bc3b5: `spec_ch2_same` adds the raw extension list less the five types §4.1.2 (and RFC 7685 for
    padding) lets change (`ch2_kept`), the parser keeps CH1's repeated-extension bytes and compares CH2's byte by
    byte (O(1) per byte), and the refusal carries `ch2_allowed_err`.
- **Escape**:
  - The refusal's acceptance clause was `allowed_step_err`, which is `spec_step` itself; rule 5 checks that an error
    is one the spec allows, not that the spec refuses everything the RFC requires refused.
  - No witness ranged over extension types: the compare's spec named the fields the server happened to parse.
  - The gap was written in a comment with no tracker (C29, docs/rca/2026-12-08-comment-deferral-template.md), so no
    gate read it until the audit filed `sc-cf-ch2-unknown-ext`.
- **Class**: C26 (a spec that disagrees with the RFC while code and spec agree): here an RFC "same message"
  requirement transcribed as equality over a projection that drops part of the message.
- **Catch**:
  - Proof obligation `lemma_ch2_allowed_err_rejects` (crates/tls/src/server.rs): for every extension entry, appending
    it to CH1's list is refused with illegal_parameter exactly when its type is not one of the five, and never with
    another alert. A spec that compares a projection which drops any extension type fails its second ensures.
  - `ch2_check` (crates/tls/src/hs_exec.rs) ensures `r is Ok <==> spec_ch2_same(..)`, the converse included, and
    `theorem_ch2` ties the parser's flag to `!spec_ch2_same` for every pair of accepted ClientHellos.
  - Mutant TLSCF-V1 (`ch2_allowed_err` body `true`) is killed by the witness.
  - Class-wide: C26 stays partial. An RFC requirement transcribed over a projection is caught only where a witness
    quantifies over what the projection drops; the premise "the specs as the claim's statement" (TRUSTED.md) bounds
    the rest.
- **Evidence**: replacing `spec_ch2_same`'s body with the old `spec_same_except_shares(c1, c2)` fails
  `lemma_ch2_allowed_err_rejects` (postcondition `!ch2_may_change(ent.ty) ==> ch2_allowed_err(..)`); TLSCF-V1 killed
  (`mutants.sh run TLSCF-V1`); crates/tls/tests/server.rs `ch2_rules_more_fields` refuses a CH2 that adds an unknown
  extension or reorders two, and `ch2_padding_may_change` accepts one that adds padding.
