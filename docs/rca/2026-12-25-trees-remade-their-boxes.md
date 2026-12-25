# byteq's trees made a new box for every node they passed (2026-12-25, cl-mem0)

- **Defect**: `split_b`, `join_b`, `pop_min_b`, `insert_b` and the rotations of `byteq::avl` moved each node on their path out of its box
  and into a new one. A range of an ACK frame is two bytes and does two splits, a pop and two joins on nodes of 104 bytes, so the
  proved bounds let one datagram ask the allocator for about 7 GB. Measured: 8,000 CRYPTO frames of one byte each, apart, asked for
  392 bytes a byte received in falling order, 258 in rising order. No proof was wrong: each box was reported.
- **Escape**: the clause `owed(final, z) <= owed(old, z)` allows a node's bytes for every unit spent, so a box a step satisfies it.
  Nobody had put the clauses of a whole datagram together; the first caps on a call (`mem_ask`) did.
- **Class**: C10 (resources a peer makes us spend), found by C15's kind of reading: a bound that is true and far too high.
- **Catch**: ensures. `join_b` and `insert_b` ask for at most `node_bytes::<V>()` in the whole call; `split_b`, the pops, `join2_b`,
  `contains_b`, `get_le_b`, `drain_cap_b` and `free_b` ask for nothing. A step that makes a box again does not prove. The caps of
  `mem_ask` hold the sum, once the crates ensure them (briefs M1 to M7).
- **Evidence**: the proofs (commit 9b5264969); the same test now asks for 113 bytes a byte in either order, the packet's own copies in it.
