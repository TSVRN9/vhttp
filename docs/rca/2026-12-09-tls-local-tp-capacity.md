# The handshake counted our transport parameters by length, not by the allocation it held (found 2026-12-09 by TLS-IMPL)

- **Defect**: `tls::ServerHandshake::new` took the caller's transport parameters (`local_tp: Vec<u8>`) by move and
  kept that `Vec`. `mem_len` counted `local_tp@.len()` bytes. A `Vec` holds its capacity, which can be more than its
  length. quictls builds the parameters with `Vec::new` and pushes (`serialize_server_params`), so their capacity is
  whatever doubling left. `TlsApi`'s `mem_len() <= mem_tls()` was then a bound on the wrong quantity, and the memory
  claim the QUIC server composes (`mem_qs`, T7) did not cover what the handshake really holds.
- **Escape**:
  - vstd models a `Vec`'s length, not its capacity (TRUSTED.md, premise (vi)). Premise (vi) covers a `Vec` made at an
    exact requested length (`vec![x; n]`, `with_capacity(n)` then filled). A `Vec` the caller built and moved in is
    outside it. No proof can see the gap, and the `mem_len` term looked right.
  - `mem_len` was a hand-written sum over the fields its author thought held memory. Nothing tied its terms to the
    struct's fields or to how each field's buffer was made. tools/heap_fields.py, the syntactic field check, covered
    quic's `Connection` and `Streams` only.
- **Class**: C10 (memory bound on the wrong quantity), the same class as the T7 sum gaps
  (docs/rca/2026-12-08-conn-events-capacity.md): a `Vec` whose capacity Verus cannot see, in a memory theorem not
  derived from the fields.
- **Fix** (TLS-IMPL, rulings TLSI-R1/R2):
  - `new` copies the parameters into `CapVec::new(len)` and keeps `into_vec()` at full length, an allocation made at
    the exact length (BoringSSL's `SSL_set_quic_transport_params` copies the same way). Every method's ensures keep
    `local_tp` unchanged, so the length stays the allocation's. The copy is charged per byte inside `new`'s budget.
- **Catch** (CMEM-R1, the coordinator's ruling; no script carries it, rule 4):
  - `ServerHandshake::mem_len`, `ChParser::mem_len`, `XChS::heap_bytes` and `XExt::heap_bytes` are structural. Each
    destructures its struct exhaustively (no `..`), so rustc refuses a new field until the author writes its term.
    Each heap term is sized by how its buffer was made: a `CapVec`'s capacity (`kept.cap()`), or an exact-built
    `Vec` that is never resized, counted by length: `local_tp` (exact copy, frame-kept) and the extension bitmap
    `seen` (`vec![0u64; 1024]`, only `set`).
  - A field counted as owning no heap carries a compile-time `!core::mem::needs_drop::<T>()` assert. A type with no
    drop glue holds no allocation, so a `Vec` added inside such a component also fails the build.
    `ServerHandshake`'s own bytes are its 0x1000 term, with `size_of` checked against it at compile time.
  - Row sc-mem-parts-fields is widened to tls: quic's `Connection` gets the same structural `mem_len` (CONN-MEM).
