# The end of a write that found no room was not marked to go (owes-lift, 2026-12-26)

- **Defect**: a piece of less than 256 bytes leaves only up to the stream's flush point (`SendStream::flush`), so that a run of small writes does
  not become a run of small packets. `Streams::write` set the point only when it took all of its data. When the stream's queue had room for
  a part, the bytes taken stayed behind the old point, and their last piece, if short, could not go: not by the window, the credit
  or the queue, but until the next write, which itself waits for room.
- **Effect**: up to 255 bytes at the end of what the queue took wait for an acknowledgement that other bytes bring. Nothing was lost, since a full queue
  has bytes in flight; the client had the piece a round trip late.
- **What the spec let through**: `Streams::tx_due` read the flush point as the code set it, so "nothing is due" was true and said nothing of these bytes.
- **Escape**: `quic/tests/streams_tx.rs` had the case and flushed by hand after the write. It was found when `Duty::Stream` was to be proved of bytes never
  sent: the statement excuses a short piece only behind a byte on its way in the ruled numbers, and no such reason was there.
- **Class**: C9, composition: a step that ends early leaves a flag for its caller to set, and no clause says so.
- **Fix**: each write that takes a byte ends in a flush point (`write_at`, `write_new`).
- **Catch**: `Streams::wf` has every sending part `flushed` (all that was written may go, unless the part was reset), so every op keeps it, and
  `master::rests` has a new byte wait only for a reason named in `held_up`.
