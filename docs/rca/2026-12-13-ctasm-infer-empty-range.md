# ctasm `infer` recorded states with empty ranges: "ill-formed state" rejects

Defect: `ct-front asm=` rejected crypto::hmac::hmac_sha256, crypto::hkdf::hkdf_extract (pc 0xb6200) and
tls::schedule::handshake_secrets (pc 0xb6240) with `ill-formed state`. The state at the loop head in
`hmac_sha256_core` (printed with a temporary dump in `infer::run`) held `rax` with range [2, 0] and `rsi` with [1, -1]:
a branch refinement (`judge_post`, on a compare against the key length) of an arm no run takes leaves `lo > hi`. That is
sound (the state describes no run), but `infer` recorded it as it was, and its own `ranges_ok` check refused it.

Fix: `infer_norm::points_x` (called in `infer::absorb` before a state is recorded) makes every empty register or
stack-slot range a point range above it under `taint_ops::le_range` (`[lo, lo]`, or `[hi, hi]` where `lo` is no 64-bit
number). The successor stays covered (`le`), the entry is well formed, and `judge::check_cert` still decides; no spec
changed. The three roots now stop at their real blockers (a domain gap: view-length lower bounds, and shift ranges).

How it escaped: the stub-stage fixtures had no refinement that empties a range; `infer` is unproved beyond safety by
design, so only a run on the shipped build could show it.

Class: an unverified analyser stage that records a state its own well-formedness check refuses. Catch: `infer::run`
checks `wf_x` and `ranges_ok_x` on every state it pops and rejects with the pc (that is how this was found); the
normalisers (`norm_x`, `points_x`) run at the one place states are recorded.
