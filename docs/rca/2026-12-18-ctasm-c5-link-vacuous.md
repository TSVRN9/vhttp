# gdom's C5 seed link can never reach a fact (2026-12-18, CT-ASM ELEM)

- **Defect**: C5 (GDOM-X, L8) adds the seed premise `z·r - L(k) == 0`: view `k`'s byte length is `z` times its element
  count `r`. That premise never produces a fact usable by any root, for two independent reasons.
  - (D1) `gdom_prem::link_k` states the link over `Pre` variables. The seed's targets are `Post` facts (`lpost`,
    `tgt_cov_x`), and the seed premise `p_bound(s0, s0)` has windows on `Pre` and on `Post` but no `Pre == Post`
    equality. No Farkas witness can carry the link to a target. In addition, `infer_g::run` builds its seed facts from
    `p_bound_x` alone, without `p_link_x`. Seen in a debug build: with the shipped link, pem_text_into's seed has no
    facts at all. With the link over `Post`, the seed has `16·G1 - L1 == 0`.
  - (D2) The first branch that narrows the count register's window drops the link. The frame (`p_frame` through
    `keep_v` and `compat`, which is `rel::win_le`) keeps a variable only when the successor's window contains the
    predecessor's. After `test %rcx,%rcx; je`, rcx's window goes from `[0, 2^64)` to `[1, 2^64)`, so `G1` gets no frame
    equality and `16·G1 - L1` is lost. Seen in a debug build: the fact is present up to 5d89e and gone at 5d8a4.
  - Effect: C5 roots still reject at the element reads it was meant to admit: pem_text_into 5d8c9, check_nodes 562d9,
    prime_listed 58000 and key_cert_fill_into 581f0. Their counts are all in registers, so the stack-count limitation
    (R6) is not what stops them. No soundness issue, because the premise is true; it is only unusable.
- **Escape**:
  - GDOM-X proved the premise true (`lemma_links`), but no certificate exercised it.
  - The ct-check count stayed at "6 ok, 29 pending" (asm counts only), so "no regression" was read as success.
  - No root was shown to pass because of C5.
- **Class**: C-new: a checker rule proved sound but never shown to be usable. The soundness lemma holds for a vacuous
  premise, so the asm counts do not move. It is the checker-side twin of rule 5's non-vacuity requirement for
  `allowed_*err`.
- **Catch (proposed, for the task that fixes D1 and D2)**: a non-vacuity witness per gdom premise part. This is a
  proved lemma that, for a concrete seed or edge, the part plus the frame entails a stated `Post` fact (a Farkas witness
  `farkas_ok` exhibited in the proof). For C5: a seed `At(Reg rcx, 16)` whose `gseed_ok` covers `16·G1 - L1 <= 0` and
  `-16·G1 + L1 <= 0`. Plus an asm fixture root whose only admission path is the rule.
  - Until then, any new rule needs a named root that passes because of it before the rule merges.
