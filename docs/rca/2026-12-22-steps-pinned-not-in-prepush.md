# Two exec splits in crypto passed prepush and failed the step pins (C4)

- **Defect**: to lower rlimit, 2e3fe9d7 moved `sha256_cat`'s last blocks into a fn of their own, `sha256_tail`, and b2cc5af44 gave
  `expand_key` an exec helper (`g_word`), which `aes128_encrypt_block` runs through. Both kept every contract, and both took more steps than `tools/ct-driver/expected-steps.txt` pins:
  9635 for `crypto::sha256::sha256` against 9626, and 80 more for the AES block. Neither reached the stage. The AES split was found by a
  hand-run `ct-check.sh`; the SHA-256 one stood on phase-cl-incr for two hours.
- **Escape**: `scripts/prepush.sh`, the check run before an offer, did not run `ct-check.sh`; only `verify.sh` does. And the hand-run that
  followed was read wrongly: its wrapper logged `"$(date) rc=$?"`, where `$?` is `date`'s exit, so a failed run was noted as `rc=0`.
- **Class**: C4, a gate that is not wired where the claim is made. For crypto: the proofs do not see a step count, so a split that is free
  for the proof is not free for the pins.
- **Catch**: `prepush.sh` runs `ct-check.sh` after the tests, keyed on `crates`, `tools` and `scripts`, so an unchanged tree skips it.
- **Fix**: `sha256.rs`'s exec code is the stage's again; the cost went into proof fns (`lemma_tail_lay`: 7.4M to 4.6M on five seeds), as for
  AES. No pin moved.
- **Limits**: `ct-binary.sh`, the object code's digests and shape, stays with `verify.sh`: its digests name one objdump version, which a
  development machine may not have. A change of shape alone is still found only there.
- **Evidence**: `ct-check.sh` at exit 1 on a3f833c9, naming `crypto::sha256::sha256 steps=9635`.
