# The key file's bytes left in memory by a refused start-up (2026-12-23, landing of cl-taintjoin)

- **Defect**: crates/shell/src/host.rs `read_file` returned from a read error, and from a file over `MAX_FILE`, with the bytes
  read so far still in its two buffers; `start` returned from a failed socket or a failed signal set-up with the whole key file
  in its `Vec`. Each buffer was freed unwiped. The process ends soon after with exit code 1, so the bytes lay in freed memory
  for that time. Older than cl-taintjoin: found by the review of that branch, which moved the key file into a buffer of its own.
- **Escape**: the wipe was written for the path that serves. A comment in `read_file` waved the others through ("every other way
  out of here ends the process"), and no contract speaks of a buffer that a fn frees: the `ensures` of `start` and `read_file`
  say what an error means and which calls were made, so an unwiped return verifies.
- **Class**: C17 SECRET HYGIENE, its part on zeroing: a secret buffer freed on an error path.
- **Catch**: at every place in `shell::host` that frees the key file's bytes (`read_file`'s three returns after a read, `start`'s
  two refusals after it, `program` once `boot` is done with them, whatever `boot` answered) the buffer is wiped (`load::pem::forget`,
  `wipe4096`) and an assert says it is zero, so deleting one of these wipes fails Verus. A failed getrandom in `boot` exits the
  process and frees nothing.
- **Class status**: open, carryover sc-wipe-error-path. Nothing mechanical catches a new error path that forgets the wipe: with no
  wipe there is no assert either, and the fn verifies.
- **Evidence**: `start` and `read_file` as they were verified with no wipe on those four paths (merge fb76ca43a's crates/shell/src/host.rs).
