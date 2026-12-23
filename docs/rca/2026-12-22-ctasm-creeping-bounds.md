# CT-ASM: bounds that creep up one loop step at a time

- **Seen.** After the merge with `phase-cl-base8`, `quictls::keys::initial_keys`, accepted before, ended in `gdom fuel`
  (300 M), and `handshake_secrets` needed 220 M and over six minutes.
- **Cause.** `run` walked each entry five to six times. In `hkdf_extract` 63 % of all visits were in
  `sha256::compress`, and there one walk took 2,310 visits for 172 instructions: ten rounds of the round loop, though the
  loop is a plain counter. Two bounds of that counter crept:
  - the fact `rax <= L0 + c` held after each join with `c` larger by the loop's step, so the entry changed, until `GW` = 6
    joins dropped the fact;
  - the range went 12, 60, 64, 252: the widening takes the nearest constant of any `cmp` in the function, and 60 and 64
    are other loops' bounds.

  A round at a caller's loop costs a walk of every callee below, so the rounds multiply.
- **Fix.** `GW` is 2, so a fact a second join loosens is dropped. Over a backward jump a register's upper bound goes to
  the nearest constant that a `cmp` *of that register inside the loop* names (`infer::loop_consts`, `loop_pull`); other
  bounds are widened as before. Inference only: the judge is unchanged.
- **Measured.** `sha256_block` 798 visits to 608 and 762 k fuel to 260 k; `hkdf_extract` 18,414 visits to 16,240 and
  37.8 M to 31.3 M; `pem_text_into` 2.06 M to 0.91 M; `prime_listed` 12.0 M to 5.0 M.
- **Not taken.** Widening ranges at the second join too (`>= 2` for `>= 3`): `hkdf_extract`'s facts then lean on a window
  the witnesses do not see ("uncovered successor"), and the fixpoint runs twice. `GW` = 1 loses `b64_dec_into`.
