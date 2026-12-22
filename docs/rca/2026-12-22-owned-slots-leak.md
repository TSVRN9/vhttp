# A buffer of owned values, dropped, freed the buffer and not the values (2026-12-22)

- **Defect**: `byteq::capvec::Slot` holds its value in a `ManuallyDrop`, so that a buffer of slots is dropped by one free and an
  unpaid drop of many values cannot hide in drop glue. The buffer's own `Drop` calls `budget::unpaid`, which releases nothing.
  Where such a buffer was still dropped, its values leaked:
  - h3's `Section`, `ReqIndex`, `SecRequest` and `SectionDec` (their `discard` ticked, and let the value drop): the chunks of
    every request's header section, 1,664 bytes for a section of one line;
  - the shell's `Response` (its header lines), the CID updates and the event list of a turn;
  - quic's frame lists, ACK ranges, h3 output lists and stream state (cl-costcid);
  - quictls's `feed_tls`: the TLS events. `TlsEvent`'s own `Drop` wipes the traffic secrets an event carries (RFC 8446 section 6),
    and a leaked slot never ran it, so the secrets went back to the allocator as they were.

  With all of them the server kept over 2 KB for each request, for as long as it ran. Found before any merge to the stage.
- **Escape**: Verus proves the ticks and the values, and says nothing of a drop: a `ManuallyDrop` that is never taken is legal. The
  check that names such drops, `ctmir::paid_drops`, had a `dropped` line for each `discard`, written when the drop did free the
  value ("a tick beside it pays"). The lines stayed true of the cost and hid that the drop had stopped freeing.
- **Class**: a check's exception outlives its reason. The exception named a place, and what it excused changed under it.
- **Fix**: an owner of a buffer of owned values takes it apart: `Arena::free`, `Chunks::free`, `CapVec::free` and `List::free`, a tick
  a value; `gone` where the contract says it is empty. h3's trailers cross the API as `Trailers`, whose type invariant is what
  `free` requires, so no contract between h3 and the shell changed.
- **Peers**: quiche, quinn and ngtcp2 free by Rust's drop glue or by hand; none has a buffer that refuses to.
- **Catch**: `unpaid` loops, so the glue that reaches it never passes `paid_drops` by itself: only a `dropped` line can let it by. The
  lines are being deleted with the drops they excused; when none is left the grammar for them goes too, and a drop that leaks
  is then refused wherever it is. Carryover sc-budget-drops is open until then.
- **Evidence**: `crates/h3/tests/section_free.rs` (a section gives back every byte, whole, refused or cut short) and shell respond_g's
  `requests_give_their_memory_back` (what `Server::turn` allocates less what it frees does not grow with requests). Both failed
  before; the second fails until quic's part is done.
