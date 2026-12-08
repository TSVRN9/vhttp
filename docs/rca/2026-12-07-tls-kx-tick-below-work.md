# tls's budget ticks for P-256 and RSA signing are below the work the callees now state (2026-12-07, SH-COST)

- **Defect**: `tls::flight_s` charges a fixed tick before each public-key operation. It charges `K_P256 = 0x1_0000` before
  `p256_public_key` and `p256_ecdh`, and `K_SIGN = 0x4_0000` before the CertificateVerify signature. None of those
  callees stated a cost, so nothing related the constant to the work done. SH-COST made the crypto callees state
  their work in the unit byteq's ticks use, one unit per loop iteration:
  - `p256_public_key` is `c_p256_public_key() = 147,776` for a valid scalar: 256 bits, two affine point additions
    each, and one 288-step Fermat inversion per addition.
  - `p256_ecdh` runs the same `scalar_mult_ct`, 147,744.
  - `rsasp1` at k = 256 (RSA-2048) is about 13.2 million units (`c_rsasp1`: 2048 always-multiply steps of two
    32-limb Montgomery products each).

  So the handshake's budget under-charges a P-256 operation by about 2.3x and an RSA-2048 signature by about 50x. The
  per-call bound `x_flight` that `Server::turn` relies on is short by the difference. It is still a constant per
  handshake, so the O(d + log n) shape holds and only the constant is wrong.
- **Escape**: the ticks were set when the crypto callees had no cost ensures (carryover sc-budget-unticked: a budgeted
  fn that reaches a budget-less callee verifies whatever constant it ticks). Nothing could compare the constant
  with the work.
- **Class**: C23 CONTRACT CONSTANT DOES NOT COMPOSE. A cost constant in a contract is not tied to the callee's stated
  cost.
- **Catch**: the callees' costs are now stated and proved: `rsasp1` and `p256_public_key` exactly, with
  `lemma_c_rsasp1_cubic` for RSA's shape. The catch is to bind each callee's returned cost in `flight_s` and
  `assert(w <= K_..)` at the tick. Verus then fails while the constant is too small. That needs:
  - the constants raised: `K_P256 >= 147,776`, and `K_SIGN >=` the RSA-4096 signer's cost, which is the largest key
    `rsa_key_wf` admits;
  - `p256_ecdh` and `rsa_pss_sha256_sign` (with `emsa_pss_encode_exec`) to return their costs;
  - `x_flight` and the shell's per-turn sums to absorb the larger constants.

  These touch tls's handshake budget and the shell's T8 sums, outside SH-COST's brief, which covers the loader's
  callees. They were owned by carryover sc-tls-kx-cost.
- **Closed (KX-COST, 2026-12-08)**: `p256_ecdh`, `p256_ecdsa_sign`, `rsa_pss_sha256_sign` (with `rsa_pss_sign_inner`,
  `emsa_pss_encode_exec`, `mgf1_exec`, `modulus_bits`) and `tls::sign::sign_cv` return their work as `Ghost<nat>`.
  `flight_s` binds each at its tick and asserts it covered (`assert(w1 <= K_P256)`, `assert(w <= K_SIGN)`), so a
  constant below the work fails Verus. `K_P256` is 0x2_4140 (`c_p256_public_key()`), `K_SIGN` is 0x680_0104
  (`c_sign_pk()` = `c_cv_content()` 260 + `c_rsa_sign_max()` 0x680_0000, the RSA-4096 signer; SIGN-COST closed the hashing,
  `cv_content` and DER work that KX-COST left to a 0x4_0000 allowance). `x_flight`, `c_tls_flight`, `c_qs_unit` and the shell's `lemma_turn_cost` rose
  with them.
- **Evidence**: crates/tls/src/flight_s.rs `K_P256`, `K_SIGN` and the `tick(Tracked(b), K_P256)` before
  `p256_public_key(d)`; crates/crypto/src/p256.rs `c_p256_public_key`; crates/crypto/src/rsa.rs `c_rsasp1`.
