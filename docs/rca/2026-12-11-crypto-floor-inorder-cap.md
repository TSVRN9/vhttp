# CMEM-R2b's absolute cap refuses one datagram's in-order CRYPTO bytes (found 2026-12-11 by FLOOR)

- **Defect**:
  - `crypto_allowed_err` (crates/quic/src/crypto_stream.rs) refuses a frame when `held_after > MAX_CRYPTO_BUFFER`,
    which counts unread in-order positions as well as out-of-order ones (CMEM-R2b, 2026-12-09).
  - Under the composition, TLS reads a level only after the whole pipeline pass of a datagram
    (`receive_mid`: `h3s_step_receive`, then `qs_ensures_tls_step`). Every in-order CRYPTO byte of one datagram is
    therefore unread when the next frame of that datagram arrives.
  - One Initial datagram (up to `MAX_UDP_PAYLOAD` = 65535; `MAX_RECV` is the same) whose ClientHello carries more
    than 16384 in-order CRYPTO bytes is closed with CRYPTO_BUFFER_EXCEEDED while no byte is held out of order.
    TLS accepts that ClientHello (`MAX_HS_BODY` = 64 KiB). With 4096 out-of-order bytes held, 12289 in-order bytes
    are enough.
  - `lemma_crypto_allowed_err_held` is this refusal's own witness, written as allowed.
  - RFC 9000 §7.5's floor counts only data received in out-of-order frames, so this is stricter than the RFC
    (rule 5).
- **Escape**:
  - CMEM-R2b bounded the store from `wf` alone (RCA 2026-12-09-crypto-held-bound). It pushed the floor's obligation
    into `lemma_crypto_floor_held`'s precondition (`held + len + 4096 <= MAX_CRYPTO_BUFFER`) and left the discharge
    to carryover sc-crypto-floor-composed.
  - The carryover's argument ("each call's read takes at least the datagram's CRYPTO bytes") covers accumulation
    across calls only. It does not cover a single call, where TLS reads after every frame has been taken.
  - No gate ties a precondition left to a carryover to a reachability check.
- **Class**: C29's sibling, a refusal threshold whose RFC-correctness rests on a deferred composition argument; the
  rule-5 kind (stricter than the RFC).
- **Catch**: the composed floor lemma on QuicServerG (carryover sc-crypto-floor-composed): refusal implies more than
  4096 positions past the contiguous end, in the RFC set itself. It cannot be proved on the current code, which is
  how FLOOR found the bug.
- **Fix** (proposed, FLOOR report; coordinator to rule):
  - Raise the all-positions cap to `MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD`, keeping the out-of-order cap at
    `MAX_CRYPTO_BUFFER`. One datagram's in-order bytes then never count against the floor. This is the
    store-side equivalent of quinn, quiche and ngtcp2, which hand in-order CRYPTO data to TLS per frame.
  - `qs_inv`'s `v_crypto_held_ok` keeps the 16384 bound at call boundaries. `CRX_STORE_BYTES` and the memory sums
    that use it rise.
