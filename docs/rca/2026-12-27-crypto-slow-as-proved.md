# The crypto was proved, and too slow to serve a crowd (C10, C15)

**Defect.** Two primitives did far more work than their function needs, both reachable by anyone who sends an Initial.
- `scalar_mult_ct` (p256.rs) added points in affine coordinates: 512 additions, each with a Fermat inversion. A handshake (three scalar multiplications)
  took 25 ms of CPU.
- `sbox_ct` (aes.rs) computed each S-box by an inversion in GF(2^8), one byte at a time: about 18 us per block, 73% of the CPU of small requests and 87% of an upload's.

With real clients (h2load, quic-go, ngtcp2; docs/areas/cl-interop.md): 100 clients that connect at once waited 5.3 s in all; the kernel dropped 293 to 930 of
their datagrams because the server did not read its socket in time; a 10 MB upload took 13 s of CPU. Every request was answered in the end: slowness, not a wrong answer.

**How the theorem missed it.** The master theorem speaks of the datagrams that `recvmsg` returned. One that the kernel dropped, since the server was busy, is in no
log, so nothing is owed for it. What the theorem says of cost was true: `c_scalar_mult` (147,744) and the literal 36,289 for an AES block were proved, and ticked in
the Budget. But a bound in units says nothing until somebody compares it with what the job needs. Both were bounds on the code as written, and the code was the first one that
could be proved. The inversion-free formula had been proved equal to SEC 1's rules long since (`p256_group::group::lemma_rcb_correct`), only for the group law's
sake; a comment at `point_add_ct` said that exec should use it, and rows bind-retry and cat-C10 named the 15 ms per signature. No row had the fix as its subject.

**Class.** C10 (unauthenticated resource exhaustion) through C15 (cost): a proved cost that nobody holds against the least the job needs.

**Fix.**
- `point_add_ct` computes `rcb`, the complete projective formula, for every pair of points; `scalar_mult_ct` inverts once, at the end, and wipes the projective
  accumulator. 3.1 ms per handshake.
- `aes_sbox::sbox16` puts 16 bytes at a time through one bitsliced circuit, proved equal to `spec_sbox` on every byte (a lane lemma, and all 256 values by computation).
- The kernel's own room was the other half: the socket had the default receive buffer, 212,992 bytes, about 90 full datagrams. Start-up asks for 4 MiB (SO_RCVBUF,
  `option_calls`: proved to be set, and the kernel clamps it to `net.core.rmem_max`).
- No contract changed. Both stay free of secret branches and indices (ct-check, ct-binary).

**Catch.** The cost is part of the contract, so the bound is now what the work is, with no allowance, and code that goes back to the old amount does not verify:
- `scalar_mult_ct` ensures `== c_scalar_mult()`, 576 (was 147,744), in which `mont_pow`'s 288 stands once. An inversion per addition cannot meet it.
- `aes128_encrypt_block_work`, `hp_mask` and `apply_hp` ensure at most 865 (was 36,289); `tls::flight_s::K_P256`, which the handshake pays, is 608 (was 147,776).
What this does not catch: more limb multiplications within one unit (a unit is a loop iteration), and another primitive that is slow. GHASH is next in the
profile (19% under a mixed load, bit by bit), then `mont_mul`: row clio-crypto-speed.

**Evidence.** The same burst (h2load, 100 clients, one request each): 2,490 ms of server CPU before, 310 ms after; 5.28 s before, 1.37 s after; 546 dropped datagrams
before, 178 after, none with the larger buffer (1,165 against 0 over three bursts and 3,200 requests). One connection of quic-go with 100 requests in parallel: about 1,900 requests/s before the S-box change, 6,839 after. RFC and NIST vectors and
the group's own (`point_add_ladder`, `group_mul_vectors`) pass.
