# Area: crypto and TLS secrets at machine level

Goal: every root that touches a secret is constant time in the shipped binary, proved by `crates/ctasm`'s judge; the list
of roots is derived; the check runs in `verify.sh` in a sensible time; TRUSTED.md's rows on binary constant time go.
Two sessions: `phase-ctasmpath` has the analyser (inference, path-sensitivity), `phase-ctasmmerge` (this file) the roots,
the merge with the stage and the judge's lanes. The design is `docs/design/ct-asm.md`.

## How a root gets through

1. **Simpler source first.** The judge trusts nothing, so the cheapest proof is code that needs no relation: loops with a
   constant bound, or octets read and written out of line by a function with its own bounds compare (`crypto::bytes`).
   quiche (BoringSSL) and ngtcp2 rely on hand-written assembly and quinn on ring's; none of them checks its binary, so
   there is no shape of theirs to keep. A source change keeps its contracts and its MIR-level check.
2. **A judge rule** only where the source cannot avoid the instruction; proved, with a witness and a control.
3. **The inference** last: it is unverified, so it may be as clever as we like, but it costs CPU on every run.

## Steps, in order

| | Step | State |
|-|------|-------|
| 1 | Merge the stage; Verus, step pins, labels, digests, gates | merged and pushed; `ct-check.sh` in full and the object digests are left |
| 2 | The key schedule on fixed blocks: every HKDF label and MAC in TLS and QUIC keys is one `hmac_1` (four compressions) | done; the multi-block HKDF-Expand had no caller left and is deleted with its three roots |
| 3 | `seal_ct_into`, `open_ct_into`: GHASH and GCTR octet loops | both ok on the last build |
| 4 | `p256_ecdsa_sign` (RFC 6979 on fixed HMAC blocks), `rsa_pss_sign_inner_into`, `rsa_arith_ok`, `check_nodes` (with ctasmpath) | `p256_ecdsa_sign` ok; `rsa_pss_sign_inner_into` refused on the newest build (see below); `rsa_arith_ok` runs out of fuel (see below); `check_nodes` stops in `sel_into`, called from `lucas_one` |
| 5 | Lanes: judge the roots side by side in `ct-check.sh`, CPU under 1000 s in all | open |
| 6 | Roots derived: from the `ct::secret` labels and the call graph, every shipped function a secret reaches is a root or below one; the hand-written lists go | `ctmir::reach_cover` finds every labelled fn outside the roots; `ct-check.sh` calls it and refuses any; none is left; the lists stay until `ct-check.sh` passes in full |
| 7 | TRUSTED.md: the "Compiler and CPU preserve" row's compiler half goes, with ct-binary's digests, once 0 roots are pending | open |
| 8 | One machine model with `crates/x86`: compare the decoder, step and leakage relation, keep one | open |

## Found on the way

- `seal_ct_into` branched on the secret packet number length in the shipped code (docs/rca/2026-12-22-pn-len-unswitched.md).
- SHA-256's schedule left a copy on the stack (docs/rca/2026-12-22-schedule-copy-unwiped.md).
- Most of the inference's time is the Fourier-Motzkin search at joins (`join_facts` in `infer_g.rs`): 4.5 G of
  `rsa_arith_ok`'s fuel, against 57 M on edges. Trial: no search once an entry has joined N times (`CT_X=B<N>`, to be
  replaced by a constant or a retry; `infer_g.rs` does not verify with it). User seconds, runs side by side:

  | N | `rsa_arith_ok` | `open_ct_into` | `rsa_pss_sign_inner_into` |
  |---|---|---|---|
  | 4 | ok, 243 | ok, 128 | rejected |
  | 8 | rejected, 393 | ok, 182 | rejected |
  | 12 | rejected, 364 | ok, 194 | rejected |
  | 16 | rejected, 519 | ok, 185 | rejected |
  | none | rejected (fuel) | ok, 326 wall | rejected |

  N = 4 is the only one that serves `rsa_arith_ok`. `rsa_pss_sign_inner_into` stops at the same place with and without
  the trial, `rsasp1`'s `k - len` after a `jae` on `len - k`: the build changed under it (it passed on an older one), so
  the trial is not the cause. The other large roots have not been run with it.
- The coverage step's first run on the stage's newer server found labelled functions that ran outside every root: byteq's
  wipes (called by the drops and the forgets of four crates), HMAC under the Retry token's key, AES-GCM over the Retry
  packet, and `first_byte_pn_len` on an opened packet's first byte. The wipes are roots now, with a check and a selftest
  of byteq's own dump in `ctmir::claim`; the Retry token's MAC is `hmac_fix::hmac_pub` and its tag `gcm::aes128_gcm_tag`,
  both allocation-free roots; an opened packet's byte is public and goes to `opened_pn_len`.
- `fe_from_be` returned an `Option` whose payload stays unwritten on the refusal path. The judge takes unwritten stack for
  secret, so the join of the two paths made the peer's public point secret and `p256_ecdh` was refused. It returns a flag
  and an element that both paths write. The pattern: no `Option` of an array from a function whose caller goes on.
- The relative step bounds (`ct-check.sh`'s `budget` step) lost 11 functions that hash: the constant-time forms write
  through a `&mut` inside their loops, and `ctcore::cost_sym` dropped every local at such a write, the counter too. `plc`
  now also says that a `&mut`'s target is a local the body borrows, so `writer_rels` keeps the others; witness and
  control are the fixtures `ct_rel::rel_loop_out` and `rel_counter_lent`. All 11 are paid again and no pin changed.
