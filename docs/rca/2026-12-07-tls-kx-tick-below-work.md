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
  callees. They are owned by carryover sc-tls-kx-cost.
- **Evidence**: crates/tls/src/flight_s.rs `K_P256`, `K_SIGN` and the `tick(Tracked(b), K_P256)` before
  `p256_public_key(d)`; crates/crypto/src/p256.rs `c_p256_public_key`; crates/crypto/src/rsa.rs `c_rsasp1`.
