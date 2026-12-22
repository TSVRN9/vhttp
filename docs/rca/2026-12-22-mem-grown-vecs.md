# Memory charged at twice a length, or at a flag nothing sets right (2026-12-22, cl-membound2)

- **Defect**: two parts of the server's memory theorem rested on how a `Vec` grows, which nothing proves. (1) The
  certificate names' trie (`loader::load::trie::Trie`) charged 12 bytes a node when a ghost flag `exact` was set and twice
  that otherwise. `fit` set the flag after copying into `Vec::with_capacity`, but no clause tied it to the buffer, so
  6,291,468 of `MEM_TOTAL`'s bytes were a reading of the code. (2) The TLS configuration (`tls::config`) charged each of its
  `Vec`s `(2 n + 8) z` bytes for `n` elements of `z` bytes (`grown`), std's doubling as remembered.
- **Escape**: vstd models a `Vec`'s length, not its capacity, so neither statement can be checked against the buffer; each
  was written as a spec fn and read like a proved one. A reviewer found the flag. The factor 2 is the same claim, written
  as arithmetic.
- **Class**: C1. A term of a memory sum that is not the size of a buffer made at that size. The premise the project does take
  (TRUSTED.md, the allocator's byte accounting) covers `vec![x; n]`, whose length is its capacity by std's documentation,
  and not a buffer that grew.
- **Catch**: the buffers are made once at their size and written in place, so the length Verus proves is the capacity.
  - The trie's nodes are one `CapVec` made with the room the certificate's length bounds; `mem` is that capacity, and the
    copy and the flag are gone.
  - The configuration keeps what a flight reads, and no more. The RSA key is n and d (e, p and q are zeroed once the
    loader has checked them), the scheme table is its index, each chain has its Certificate message, and the DER is freed at
    boot. Each buffer is a `byteq::octets::Octets`: `vec![0; n]`, no push and no way to grow, so its capacity is its length;
    unlike `CapVec` it has no count of filled slots, which the secret-reach check would have to be told is a length. The
    lists of chains are arrays of `MAX_CHAINS`. `grown` is gone and `CFG_MEM` falls from 1,048,576 to 132,104.
- **Class status**: open, carryover mem-with-cap. No memory spec uses a growth factor, and quic's small lists that grew by pushes and were
  charged at their length (`RecvPns.ranges`, `LocalCids.active` and `ever`, `PeerCids.retire_unacked`, `EvictedCids`' two
  lists, `Paths.paths`, `Connection.tokens_registered`) are now `CapVec`s made at their cap and charged by the slot (row
  mem-pushed-len). What is left is made at its size by `Vec::with_capacity(n)` or by copying a slice, where std promises a
  capacity of at least n and not of n.
- **Evidence**: `octets::tests::exact` reads the allocated capacity at nine sizes, 0 to 65,544.
