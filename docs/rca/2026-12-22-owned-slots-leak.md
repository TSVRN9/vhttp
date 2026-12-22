# A buffer of owned values, dropped, freed the buffer and not the values (2026-12-22)

- **Defect**: `byteq::capvec::Slot` holds its value in a `ManuallyDrop`, so that a buffer of slots is dropped by one free and an
  unpaid drop of many values cannot hide in drop glue. The buffer's own `Drop` calls `budget::unpaid`, which releases nothing.
  Where such a buffer was still dropped, its values leaked:
  - h3's `Section`, `ReqIndex`, `SecRequest` and `SectionDec` (their `discard` ticked, and let the value drop): the chunks of
    every request's header section, 1,664 bytes for a section of one line;
  - the shell's `Response` (its header lines), the CID updates and the event list of a turn;
  - quic's frame lists, ACK ranges, packets, h3 output lists and event batches: 859 bytes a request;
  - quic's stream state: the pages of a stream that ended or was reset (up to its window, which the peer fills: 3,272 bytes
    a stream in the test), its ACK sets and its write queue;
  - quic's connection, when it closed: its streams, CIDs, sent packets, the request heads it still held, the client's
    transport parameter ID set (4,185 bytes a connection in the test);
  - quictls's `feed_tls`: the TLS events. `TlsEvent`'s own `Drop` wipes the traffic secrets an event carries (RFC 8446 section 6),
    and a leaked slot never ran it, so the secrets went back to the allocator as they were.

  With all of them the server kept over 2 KB for each request, for as long as it ran, and a client that opened and reset
  streams, or connections, could make it keep as much as it liked. Found before any merge to the stage.
- **Escape**: Verus proves the ticks and the values, and says nothing of a drop: a `ManuallyDrop` that is never taken is legal. The
  check that named such drops, `ctmir::paid_drops` (since replaced by `ctmir::cost_ctl`), had a `dropped` line for each `discard`, written when the drop did free the
  value ("a tick beside it pays"). The lines stayed true of the cost and hid that the drop had stopped freeing.
- **Class**: a check's exception outlives its reason. The exception named a place, and what it excused changed under it.
- **Fix**: an owner of a buffer of owned values takes it apart: `Arena::free`, `Chunks::free`, `CapVec::free` and `List::free`, a tick
  a value; `gone` where the contract says it is empty. h3's trailers cross the API as `Trailers`, whose type invariant is what
  `free` requires, so no contract between h3 and the shell changed. In quic `Connection::free` takes a connection apart, and
  `OutDatagram`, `Rx`, `RecvStream`, `Ring`, `Reassembly` and `Entry` each have their own; the specs that priced a drop on
  paper with one tick (`drop_work`) are gone. CIDs and owed PATH_RESPONSEs are held inline (`quic::inline`), so their owners
  have nothing to free. `CapVec::items` hands a batch out from its front and ends empty.
- **Peers**: quiche, quinn and ngtcp2 free by Rust's drop glue or by hand; none has a buffer that refuses to.
- **Catch**: `unpaid` loops, so `ctmir::cost_ctl` refuses the glue that reaches it, in every body of the server's turn, and no row
  can excuse glue: the `dropped` lines, their file and their grammar are gone. Fixture `ct_rel_flat::flat_owners`. In the shipped
  binary's dump no drop is refused any more; library copies are carryover cat-C15-semantic-cost.
- **Evidence**: `crates/h3/tests/section_free.rs` (a section gives back every byte, whole, refused or cut short) and, over the
  whole server in shell respond_g (what `Server::turn` allocates less what it frees), `requests_give_their_memory_back`,
  `reset_streams_give_their_memory_back` and `connections_give_their_memory_back`. All failed at 59147aae and pass now.
