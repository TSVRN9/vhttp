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
- **Catch**: contracts. No fn that can fail owns a secret buffer: the owner makes it and at once hands `&mut` to one worker, whose
  `ensures` say it is zeroed in every outcome, `Err` included (`wiped`, `held_wiped`, `chains_wiped`, `cert_forgotten`, or `== zeroed(n)`).
  A new early return that forgets the wipe fails that `ensures`. What a refusal does not zero it leaves with
  the caller unchanged, by contract (`build_config`), and the caller, a worker itself, zeroes it. The key file: `program` owns it, `serve_keyed` ensures it zeroed however the process
  ends. The full list, fn by fn, is docs/areas/cl-wipeerr.md. Critic lemmas (`lemma_wiped_rejects`, `lemma_held_wiped_rejects`,
  `lemma_blocks_wiped_rejects`, `lemma_chains_wiped_rejects`) show that one nonzero octet anywhere is refused.
- **Class status**: closed by proof for a worker's paths, but for `quictls` `accept` (carryover sc-wipe-accept). The form does not reach:
  - copies the compiler makes: registers, spills, the slot a value was moved from, a value returned by value (TRUSTED.md, "Secret lifetime");
  - an owner's own body: a return written between the maker and the worker, or into one of the owners that cannot fail today
    (listed in the area doc), still verifies;
  - a buffer overwritten, cleared or replaced while it holds a secret: the contract speaks of what the slot holds at the end;
  - a secret in a fn that nobody listed: the list was made by reading, no gate makes it.
- **Evidence**: `start` and `read_file` as they were verified with no wipe on those four paths (merge fb76ca43a's crates/shell/src/host.rs).
