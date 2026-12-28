# The key file's bytes left in memory by a refused start-up (2026-12-23, landing of cl-taintjoin)

- **Defect**: crates/shell/src/host.rs `read_file` returned from a read error, and from a file over `MAX_FILE`, with the bytes
  read so far still in its two buffers; `start` returned from a failed socket or a failed signal set-up with the whole key file
  in its `Vec`. Each buffer was freed unwiped. The process ends soon after with exit code 1, so the bytes lay in freed memory
  for that time. Older than cl-taintjoin: found by the review of that branch, which moved the key file into a buffer of its own.
- **Escape**: the wipe was written for the path that serves. A comment in `read_file` waved the others through ("every other way
  out of here ends the process"), and no contract speaks of a buffer that a fn frees: the `ensures` of `start` and `read_file`
  say what an error means and which calls were made, so an unwiped return verifies.
- **Class**: C17 SECRET HYGIENE, its part on zeroing: a secret buffer freed on an error path.
- **Found by the sweep** (cl-wipeerr, 2026-12-24), each the same shape and fixed:
  1. `loader::load::load_end` freed the signing key unwiped when it refused the chain's size (ChainSize) or the certificate's
     name (CertName).
  2. `tls::config::build_config` dropped the keys it had been given by value on each of its four refusals, out of the caller's reach.
  3. `crypto::p256::p256_ecdh` returned None for an invalid scalar or P = O with the shared point still in its frame.
  4. `tls::config::p256_signing_key` took d by value and dropped that copy when it refused it; it borrows d now.
- **Found by the review of that sweep** (2026-12-24), fixed in cl-wipeerr2:
  5. The first fix of 1 and 2 did not hold for a P-256 key, and made the start that succeeds worse. `build_config` took the chains by
     `chains.split_off(0)`, which allocates a second buffer, copies the elements and frees the first; the scalar was `[u8; 32]` inside
     `CertChain`, so it stayed in the block that was freed. Counted by an allocator that reads each freed block: a start 0 before the sweep
     and 1 after it, the CertName refusal 1 and 1.
  6. quic opened every datagram with a copy of the packet keys (`gate_keys`, `one_rtt_only`), never wiped, on any path.
  7. `shell::server::boot_keys` returned the route, Retry and reset keys by value: more frames that may keep a copy.
- **Escape of 5**: Verus sees a `Vec` as its elements. After `split_off(0)` the old one's view is empty, so `wiped` holds of it; the
  block behind it is in no view, and no `ensures` can speak of it. The same is true of every operation that moves elements within or out of
  a heap buffer (`split_off`, `remove`, `append`, a push that grows). The sweep checked contracts, and nothing ran the loader and looked.
- **Escape of 6**: `KeyPair` is `Copy`, so a copy is an ordinary expression, and the sweep read for early returns: a copy that no path wipes
  has no path that differs.
- **Catch of 5**: representation. A signing key holds every secret octet in a buffer of its own that nothing grows
  (`tls::config::SigningKey`: d as RSA's d, p and q), so moving a chain moves pointers. `build_config` borrows the chains and gives their
  tables; `ServerConfig::new` cannot fail and takes the `Vec` by value once nothing can refuse it. crates/loader/tests/freed.rs counts, over
  a start and nine refusals: no freed block holds a part of the P-256 key; it fails on the tree the review measured.
- **Catch of 6 and 7**: no copy is made. Who opens a datagram holds `[Option<&KeyPair>; 3]` (`quic::protect::lend_keys`), and `boot`
  owns the three arrays and lends them.
- **Catch**: contracts. No fn that can fail owns a secret buffer: the owner makes it and at once hands `&mut` to one worker, whose
  `ensures` say it is zeroed in every outcome, `Err` included (`wiped`, `held_wiped`, `chains_wiped`, `cert_forgotten`, or `== zeroed(n)`).
  A new early return that forgets the wipe fails that `ensures`. What a refusal does not zero it leaves with
  the caller unchanged, by contract (`build_config`), and the caller, a worker itself, zeroes it. The key file: `program` owns it, `serve_keyed` ensures it zeroed however the process
  ends. The full list, fn by fn, is docs/areas/cl-wipeerr.md. Critic lemmas (`lemma_wiped_rejects`, `lemma_held_wiped_rejects`,
  `lemma_blocks_wiped_rejects`, `lemma_chains_wiped_rejects`) show that one nonzero octet anywhere is refused.
- **Class status**: closed by proof for a worker's paths (`quictls` `accept`, the last, by cl-zeroise3: `accept_keyed` ensures `pair_zeroed`). The form does not reach:
  - copies the compiler makes: registers, spills, the slot a value was moved from, a value returned by value (TRUSTED.md, "Secret lifetime");
  - elements that hold a secret inline and are moved out of a heap buffer, or that a growing buffer leaves behind: closed by representation
    for the signing key; the other such buffers are listed in docs/areas/cl-wipeerr2.md, none is grown or freed with a secret in it that is
    not wiped, and nothing but reading holds that;
  - an owner's own body: a return written between the maker and the worker, or into one of the owners that cannot fail today
    (listed in the area doc), still verifies;
  - a buffer overwritten, cleared or replaced while it holds a secret: the contract speaks of what the slot holds at the end;
  - a secret in a fn that nobody listed: the list was made by reading, no gate makes it.
- **Evidence**: `start` and `read_file` as they were verified with no wipe on those four paths (merge fb76ca43a's crates/shell/src/host.rs).
