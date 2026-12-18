# A dangling empty-slice pointer reaches a load on an infeasible path (2026-12-18, CT-ASM INF-2)

- **Defect**: `sha256_work` called `sha256_cat(&[], msg)`. An empty `&[u8]` literal's pointer is the dangling `1`.
  `sha256_cat` (shared by sha256, hmac and every root that reaches them) begins with
  `if prefix.len() == 64 { load_block(prefix, 0) }`, which compiles to `cmp $0x40,%rdx; jne`. In the sha256
  context `rdx` is exactly 0, so the fall-through edge is infeasible. The checker still follows it:
  - the NUM judge's `post` gives both `jcc` edges;
  - gdom's L7 (`gdom_prem::edge_pi`) gives no fact for a compare against an immediate (`cmp_vars` takes register and
    slot operands only), so the edge cannot be proved dead.

  On that edge `load_block` indexes from `rsi = 1 + 0 + 3`, a number (`Num [4,4]`), not a pointer. Every root that
  hashes through `sha256` then rejects at b2a2d: sha256, hmac_sha256, hkdf_extract, rsa_pss_sign_inner_into,
  p256_ecdsa_sign, handshake_secrets and master_secret.
- **Fix (source, CT39)**: the empty prefix is now `slice_subrange(NO_PREFIX.as_slice(), 0, 0)`, an empty slice of a
  64-byte constant block. The infeasible edge then reads mapped image bytes, and the root's functional ensures are
  unchanged.
- **Escape**: Rust's empty-slice pointer is a valid dangling pointer, and the source proof never reads through it. The
  binary checker, which analyses every syntactic edge, is the first to see the read. It rejected the roots, so nothing
  unsound passed.
- **Class**: a pointer that is valid only because its length is 0, reaching a load on a path the checker cannot prove
  dead. **Catch**: CT-ASM itself, which rejects any such load: a pointer of kind `Num` fails the memory rule. A checker
  rule that proves `cmp reg, imm; jcc` edges dead (an L7 extension: `x - k` facts for immediate compares) would close
  the class in the checker. That is a checker change, so it is proposed to the coordinator and not made here.
