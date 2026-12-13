# T7's memory sum was typed by hand and missed allocations, hidden behind 1 MiB of "tables" (found 2026-12-09, CONN-MEM)

- **Defect**:
  - `quic::api::cost::lemma_conn_mem_parts` proved that a sum of constants is at most `conn_mem_cap()`
    (0x70_0000). Its terms were typed by hand and not derived from the fields:
    - The receive rings' pages were counted at 256 bytes each. A page is a `Box<Page>` (72 bytes) plus its 256-byte
      buffer, and until CONN-MEM it also had a 256-byte flags buffer: 584 bytes in all.
    - Each CRYPTO level was counted at 64 KiB, while its store was not bounded at all (docs/rca/2026-12-09-crypto-held-bound.md).
    - The stream entries' tree nodes (568 bytes each), the send parts' range-set nodes (40 bytes per range), the CRYPTO
      store's chunk nodes, the paths, the CID tables and the ACK ranges had no term. They were left to "1 MiB for the
      CID, path, ACK and stream tables", a number no proof tied to anything.
  - Recounted with rustc's sizes, the 9b3 sum came to about 7.45 MB against the 7.34 MB cap.
- **Escape**:
  - The memory claim was a lemma about numbers, not about a connection: no spec function mapped a state to its bytes,
    so nothing compared a term with the allocations behind it. A wrong size or a missing allocation verified.
  - The sizes were read off by hand once (TRUSTED.md's "`CapVec::new(256)` twice per page"); the 1 MiB headroom
    absorbed whatever the hand count missed, so the sum never failed.
  - tools/heap_fields.py (CONN-EVCAP2) checked that a heap-owning field has a phrase in the lemma's doc comment, not
    that the lemma counts it at the right size.
- **Class**: C1 (hand-typed numbers presented as proved), C23 (a bound set with headroom, not proved against its
  parts), and C10 through the memory theorem being the DoS bound.
- **Fix** (CONN-MEM, rulings CMEM-R1, CMEM-R3):
  - `Connection::mem_len` (crates/quic/src/conn/mem.rs) is the connection's size plus each field's byte measure, and
    `lemma_mem` proves it within `conn_mem_cap()` from `wf && budgeted`, one component lemma per term. Every size it
    uses is a constant that rustc checks against the type's layout at compile time.
  - The page's flags became a 32-byte inline bitmap (`crate::bits::Bits256`), so a page is 72 + 256 bytes.
  - `lemma_conn_mem_parts` and its fudge are gone.
- **Catch**: CMEM-R1. `mem_len` destructures `Connection` with every field named and no `..`, so a field added later
  fails to compile (E0027) until it has a term or an explicit `_`. Each term is bounded by the component's own `wf`
  lemma, so a term that does not match the component's allocations has nothing to prove it from. The same pattern
  covers `Streams`, its entries and their parts. tools/heap_fields.py is retired: rustc now enforces what it checked
  syntactically.
