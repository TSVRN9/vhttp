# A byteq test pinned the old line cap (2026-12-08, MEM-H3 merge)

- **Defect**: crates/byteq/tests/alloc.rs `chunks_push_get` asserted 64 outer slots and one chunk per 32 lines as
  literals. MEM-H3 (319d292d) halved `byteq::chunks::MAX_CHUNKS` (64 to 32) and `MAX_LINES` (2048 to 1024) with the
  advertised field-section size, so the test failed ("exact capacities": 9216 against 10240). The code and its proofs
  were right.
- **Escape**: the test restated constants it should have read. MEM-H3 ran cargo test for h3, quic, quictls and server, the
  crates its brief named, not for byteq, the crate whose constants it changed. The coordinator's workspace test run at
  merge caught it.
- **Class**: C2 STALE-TEXT (a value copied into a check outlives the change of its source).
- **Catch**: the test reads `byteq::chunks::{MAX_CHUNKS, CHUNK, MAX_LINES}`, so a cap change cannot strand it. Merges run
  `cargo test --workspace`, not only the crates a brief names.
