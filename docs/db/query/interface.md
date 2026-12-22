# Query layer: interface

Crate `crates/db-query`. Verus-checked, no trusted item of its own (no `assume`, `admit`, `external_body`,
`assume_specification`), depends on `vstd` only.

## What it needs from below: `map::OrderedMap`

One open transaction, seen as a `Map<Seq<u8>, Seq<u8>>` ordered lexicographically by byte (`val::bytes_cmp`: a proper
prefix comes first). Operations: `get`, `seek` (first entry at or after a key), `put`, `delete`. The exact contract is the
trait in `crates/db-query/src/map.rs`; the points an implementer must know:

- `view` includes the transaction's own writes.
- A failed operation is final: `failed()` holds afterwards, the view is unspecified, and the transaction must be aborted.
  `failed()` holds only after an `Err`. Size limits, I/O errors and serialization conflicts are all failures.
- Reads take `&mut self` (read sets, cursors, caches) and leave `view` unchanged.
- The query layer owns the whole key space of the map it is given. An implementation that wants other data in the same
  store must put it behind its own prefix.
- `refmap::RefMap` is a verified in-memory implementation, for tests and to show that the contract is satisfiable.
