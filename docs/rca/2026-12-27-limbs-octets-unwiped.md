# An integer's octets left in a freed block by the loader's primality check (2026-12-27, cl-wipes)

- **Defect**: crates/crypto/src/bignum.rs `limbs_to_be_n` made a buffer of all 8 nl octets of its limbs, copied the low k into its
  result and freed the first unwiped. Called by `rsasp1` from `loader::load::pratt::modpow_is_one`, the number is one the key's
  check computes from p or q, and freed blocks held 16 octets of p and of q after the loader's own integers were wiped.
- **Escape**: in signing the number is the signature, which is public, and the fn was read as the signer's. Row sc-wipe-rsa-ints
  named the integers of `load::big` and `load::fixw` only, and its counts did not say which fn freed each block.
- **Class**: C17 SECRET HYGIENE: an intermediate buffer of a shared callee that one caller's secret passes through.
- **Catch**: crates/loader/tests/freed.rs asks for no freed block at all, over a start and the refusals, so any callee that frees
  such a buffer on this path fails it. The fn's cost spec counts the wipe.
- **Class status**: closed for what the loader reaches, by that test, not by proof. A callee reached by no test run keeps the gap of
  row sc-wipe-owners.
- **Evidence**: freed.rs on the tree with `load::big`, `fixw`, `pratt` and `rsakey` wiped and `limbs_to_be_n` as before: one block
  each for p and q, both freed inside `limbs_to_be_n`.
