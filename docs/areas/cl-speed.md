# cl-speed: the crypto left in a loaded server's profile

## Done
- **GHASH** (`crypto::clmul`): the product in GF(2^128) by carry-less products of 64-bit words, each sixteen integer multiplications of operands with holes, one Karatsuba level, the bit order and the reduction of SP 800-38D by shifts.
  `clmul::gmul` ensures `== gf128_mul(x, y)`, the definition by Algorithm 1; straight-line, no index, no call.
- **P-256** (`scalar_mult_ct`): a fixed window of four bits over a table of sixteen multiples, read by fifteen selects (every entry, whatever the window). 512 additions are 334, and an addition's cross terms take one product each
  (17 field multiplications to 14). `c_scalar_mult()` went from 576 to 334. `window_ct`, `lookup_ct` and `table_ct` have no conditional jump (scripts/ct-structure.sh).
No ensures of a public fn changed otherwise.

## Measured
The primitives (release build, one core):

| | before | after |
|---|---|---|
| GHASH over 19,200 bytes | 271 us (226 ns a block) | 47 to 61 us (about 50 ns a block) |
| AES-128-GCM seal of 1,200 bytes | 69.6 us | 55 to 58 us |
| P-256 public key / ECDH | 278 / 273 us | 179 / 179 us |

The server, by instruction (callgrind; 20 connections of one GET, 4 of 500 GETs at 20 at a time, 4 uploads of 1 MB; quic-go v0.67.0 client; phase-srv-int's head 22cd726 against this branch):

| | before | after |
|---|---|---|
| the whole process | 5.29 G | 4.46 G (-16%) |
| GHASH (`ghash_padded`, `gcm_tag_exec`, `gf128_mul_exec`) | 861 M (16.3%) | 160 M (3.6%) |
| `mont_mul`, `add_mod`, `sub_mod` | 333 M (6.3%) | 189 M (4.2%) |
| `sha256::compress` | 892 M (16.9%) | 916 M (20.6%) |
| `encrypt_rk`, `sbox16` | 1,010 M (19.1%) | 973 M (21.8%) |
| `memcpy` | 1,360 M (25.7%) | 1,401 M (31.4%) |

A wall-clock comparison of the whole server was not made: the machine ran the gates beside it.

## Left
- Row clio-crypto-speed: SHA-256, which is `next_pair` deriving the next key phase's keys on every datagram (203,000 blocks here, 24 handshakes), and AES's ShiftRows and MixColumns, byte by byte.
- Row clsp-copies: the copies in `shell::units_g`, the largest item of all, no crypto.
- `ct-binary.sh --update` was not run: this machine's objdump is 2.42 and its cargo home is another. The read and the new shape lines are in docs/crypto-binary-audit.md, 2026-12-27; the digests and tools/ct-binary-shape.txt wait for the machine that records them.

## Checked, at ee4b46f2f (merged with phase-srv-int)
ct-check exit 0; crypto's Verus on 5 seeds (most: `ghash_padded` 4,671,927); the text gates. Before the merge, which touched none of these crates: `loader` and `tls` verified, `cargo test --release --no-fail-fast` green but for
`quic`'s `counters_catch_quadratic`, which counts instructions of a debug build and passes there.
