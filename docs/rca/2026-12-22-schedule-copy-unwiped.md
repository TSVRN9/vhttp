# Copies of secret state left on the stack by crypto's SHA-256 and HMAC

- **Defect**: two buffers derived from keys were not wiped.
  - `sha256::schedule` returned its `[u32; 64]` message schedule by value. The compiled code built it in the callee's
    result slot and copied it with `memcpy` to the variable the caller later wiped, so the first copy stayed on the stack.
    For HMAC the first block is the padded key, so the schedule's first 16 words are the key.
  - `hmac` wiped its inner and outer pads and not `kb`, the key block padded to 64 bytes that both are made from.
  - Fix: `schedule` writes into a buffer the caller owns and wipes. `hmac` calls `wipe64(&mut kb)`.
- **Escape**: the wipes are proved for the variable they are called on. No spec speaks of a value's other copies: Verus
  has no model of a move that leaves bytes behind, and MIR shows the return as one place. The missing `kb` wipe is a plain
  omission that no check lists.
- **Class**: C14 for the copy (the compiled code does what the source does not say). C1 for `kb`.
- **Catch**: none of the whole class yet. The CT-ASM judge stopped at the `memcpy`'s bounds, which is how the copy was
  found, but it checks constant time, not wiping. A check that every secret stack byte is overwritten before `ret` would
  need the judge to carry secrecy past the frame's end. Open.
- **Evidence**: the shipped `compress` code no longer calls `memcpy` for the schedule, and `hmac_sha256_core` calls `wipe64` three times and `wipe32` twice.
