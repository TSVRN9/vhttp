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
- **Fix** (rulings FLOOR-R2 and FLOOR-R3, coordinator 2026-12-11):
  - **R2: the cap.** All positions held are capped at `MAX_CRYPTO_HELD = MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD`
    (81919). The out-of-order cap stays `MAX_CRYPTO_BUFFER`.
    - `CryptoStream::core`, `lemma_wf`, `Connection::lemma_held_facts` and `conn_inv` now state the new cap.
    - This is not rule 1's forbidden weakening. The old bound made the code refuse what RFC 9000 §7.5 requires
      the server to accept, which is a rule 5 bug, and correcting a spec that encodes an RFC violation is
      required.
    - `qs_inv`'s `v_crypto_held_ok` still states and proves 16384 at every call boundary.
    - `CRX_STORE_BYTES` rises from 286,784 to 385,023 (`lemma_crx_store_bytes`). `conn_mem_sum` rises to
      5,973,477, still within `conn_mem_cap` (7,340,032), so `mem_qs` and the shell's slot reservation do not
      move.
  - **R3: the composition, by contract.**
    - Every function on the budgeted receive chain requires room for its packets' CRYPTO bytes:
      `Connection::on_datagram_b` down to `on_crypto_frame_b`, then `ConnApi::on_datagram`, and the
      receive, refeed and on_datagram methods of `H3ServerApi`.
    - Room is the `Connection::crypto_room` / `v_crypto_room` precondition: while open, each level's held
      positions plus those bytes are within `MAX_CRYPTO_HELD`.
    - Under room, `lemma_crypto_floor_held` proves that a refusal holds more than 4096 positions past the
      contiguous end (`crypto_floor_exceeded`, the RFC set itself). `on_crypto_frame_b` ensures exactly that.
    - QuicServerG discharges room from `qs_inv` before the pipeline pass, and from `qs_ensures_tls_step`'s
      `v_crypto_held_ok` before the refeed (`lemma_v_room_held_ok`). Accept discharges it on a fresh
      connection (`lemma_v_room_fresh`).
    - A close-cause clause on `conn_step_on_datagram` (report §2) was not used: it would need every other
      close path's code pinned, and `ConnApi::on_datagram`'s `error` argument accepts any code. Tying every
      close's code to its cause is cat-C5's open work.
- **Catch**: `on_crypto_frame_b`'s ensures `r is Err ==> crypto_floor_exceeded(..)`. Any refusal below the floor on
  the composed chain now fails its proof. Mutant T3-M4b restores CMEM-R2b's count (every held position against
  `MAX_CRYPTO_BUFFER`); it fails `on_ooo`'s `Err <==> crypto_allowed_err` and test `crypto_window_from_contiguous`.
- **Evidence**: crates/quic/src/crypto_stream.rs `lemma_crypto_floor_held`, `crypto_floor_exceeded`,
  `MAX_CRYPTO_HELD`; crates/quic/src/conn/rx_frames.rs `on_crypto_frame_b`; crates/quictls/src/qsg/receive.rs
  `rx_pipe`, `refeed`.
