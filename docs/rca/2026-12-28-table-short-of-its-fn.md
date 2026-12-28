# A table of allocator bytes short of what its fn asks (2026-12-28, cl-memsizes)

- **Defect**: the start-up meter counted `4k + 14` bytes for `crypto::rsa::rsasp1` at a modulus of `k` bytes (its pads and its result). The fn asks for
  `24 ceil(k/8) + 2k` (2,560 at `k` = 512): `limbs_to_be_n` makes a buffer of `8 nl` before the one it returns, three times. `BOOT_MEM` was proved of
  the meter, so of less than the server holds.
- **Escape**: `rsasp1` took no `Budget` (ct-check pins its signature), so its caller counted its bytes from a table read off the code. Nothing tied
  the table to the buffers, and no test counted this one (tls's tests counted the signature, not the start-up check of the key).
- **Class**: C1. A term of a memory sum that is not the size of the buffers made: the constants and tables by which a caller counts for a fn that takes
  no `Budget`.
- **Catch**: such a fn takes a `byteq::budget::Room` (ghost: its signature's code is unchanged), which only `Budget::room(k)` makes and counts, and
  makes its buffers with constructors that take from it (`byteq::room::zeros_in`, `zeros64_in`, `to_vec_in`, `CapVec::new_in`). A table short of the
  buffers does not verify. A parser that copies takes a `Meter` and counts each copy (`copy_counted`).
- **Class status**: closed for the fns of rows mem-crypto-sizes and mem-crypto-table: each constant they named is now a precondition. A buffer made
  by another constructor in such a fn is a new line of tools/ct-driver/expected-asks.txt, except byteq's `CapVec::new`, which the check does not see
  (row mem-ask-sites). The rest of the hand reports are that row's too.
