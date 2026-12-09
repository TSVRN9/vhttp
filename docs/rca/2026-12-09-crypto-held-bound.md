# A CRYPTO stream's unread in-order bytes were bounded only by quictls, not by `Connection::wf` (found 2026-12-09, CONN-MEM)

- **Defect**:
  - `CryptoStream` (crates/quic/src/crypto_stream.rs) has kept a level's in-order bytes in its store until
    `CryptoStream::read` takes them since 9b2 D6. `CryptoStream::wf` bounded only the out-of-order bytes (at most
    `MAX_CRYPTO_BUFFER` = 16384 past the contiguous point, in at most `MAX_CRYPTO_RANGES` runs).
  - The bytes held below the contiguous point and not yet read had no bound in `CryptoStream::wf` or in
    `Connection::wf`. quictls's `crypto_held_ok` bounded them, because quictls reads after every datagram, but
    `ConnApi` is a contract of its own. A `ConnApi` caller that does not read (any caller other than quictls) could
    let the peer grow a level's store without limit, 16 KiB of new in-order bytes per frame.
  - T7's memory theorem counted 64 KiB per CRYPTO level (`3 * 0x1_0000` in `lemma_conn_mem_parts`). That number was
    typed in, not derived from any bound on the store.
- **Escape**:
  - The bound lived in the only caller (quictls), so every test and proof that ran through quictls held. Nothing
    asked `Connection::wf` alone for a memory bound: `ConnApi::lemma_wf`'s `mem_len <= conn_mem_cap()` had no body
    yet, and the numeric sum (`lemma_conn_mem_parts`) was not a function of the state.
  - D6 changed what the store holds (in-order bytes as well as out-of-order ones) without revisiting what bounds it.
- **Class**: C10 (memory driven by peer input), through C9 (the bound was a property of one caller's composition,
  not of the component's contract).
- **Fix** (CONN-MEM, ruling CMEM-R2b):
  - Every position a level holds counts against `MAX_CRYPTO_BUFFER`, unread in-order ones included:
    `CryptoStream::core` carries `held_spec() <= MAX_CRYPTO_BUFFER`, and `on_crypto` refuses with
    CRYPTO_BUFFER_EXCEEDED a frame after which the level would hold more (`held_after`, a disjunct of
    `crypto_allowed_err`, with the witness `lemma_crypto_allowed_err_held`).
  - RFC 9000 §7.5 lets an endpoint refuse once more than its buffer is held, and requires a floor of 4096
    out-of-order bytes. `lemma_crypto_floor` and `lemma_crypto_floor_held` prove that floor whenever the unread
    in-order bytes leave 4096 bytes of room. quictls reads every in-order byte before the next datagram, so under
    QuicServerG the floor is unconditional. Carryover `sc-crypto-floor-composed` states that end-to-end and is a
    main-merge blocker.
  - The store's bytes are a real measure (`crate::mem::chunk_bytes`: a node and the chunk buffer's capacity per
    chunk, the node's size checked by rustc). `lemma_store_bytes` bounds a store by `CRX_STORE_BYTES` = 286,784 from
    `wf` alone (`64 · (4096 + 1 + 16384/128) + 16384`), and `crx_ok` (a non-empty teardown slot means an empty store)
    gives each level one store's worth.
- **Catch**: `Connection::mem_len` (crates/quic/src/conn/mem.rs) is the sum of every field's byte measure, and
  `Connection::lemma_mem` proves it within `conn_mem_cap()` from `Connection::wf` alone (CMEM-R1). A component whose
  bytes rest on a caller's habit has no `wf` fact to bound its term, so that proof fails.
