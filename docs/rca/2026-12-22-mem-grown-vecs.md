# Memory charged at a length the buffer may exceed (2026-12-22, cl-membound2; landed by cl-memturn)

- **Defect**: parts of the server's memory theorem rested on how a `Vec` grows, which nothing proves. (1) The certificate names' trie
  (`loader::load::trie::Trie`) charges 12 bytes a node when a ghost flag `exact` is set and twice that otherwise; no clause ties the flag to the buffer.
  (2) The TLS configuration (`tls::config`) charges each of its `Vec`s `(2 n + 8) z` bytes, std's doubling as remembered. (3) quic's small lists grew by
  pushes and were charged at their length.
- **Escape**: vstd models a `Vec`'s length, not its capacity, so no such statement can be checked against the buffer; each was written as a spec fn and
  read like a proved one. A reviewer found the flag.
- **Class**: C1. A term of a memory sum that is not the size of a buffer made at that size. The premise the project does take (TRUSTED.md, the
  allocator's byte accounting) covers a buffer made at its length, and not one that grew.
- **Catch**: a buffer in a sum is made once at its size and written in place, so the length Verus proves is the capacity. For (3): `RecvPns.ranges`,
  `LocalCids.active` and `ever`, `PeerCids.retire_unacked`, `EvictedCids`' two lists, `Paths.paths` and `Connection.tokens_registered` are `CapVec`s made at
  their cap, `SmallQ` makes its slots by `vec!`, and the connection IDs kept are copied by `exact_copy`.
- **Class status**: open. (1) is closed: the trie's nodes are one `CapVec` made with its room. (2) is carryover mem-exact-flag. Three queues made by `Vec::with_capacity(n)`, where std promises a capacity of at least n,
  are carryover mem-with-cap.
- **Again, the other way** (review of cl-peak, 2026-12-25): that branch made `ServerConfig`'s messages, its scheme table and the certificates' list with a
  fixed room, larger than the length they are charged at. Charged at the room now, or made with no more than the blocks there are. Row mem-exact-flag stays open.
