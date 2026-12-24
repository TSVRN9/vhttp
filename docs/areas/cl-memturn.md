# Area: memory a reader can use (cl-memturn)

Follows cl-membound.md, which says what a connection's cap is made of. The work comes from phase-cl-membound2 and phase-cl-costmaster, taken
apart into slices that each stand alone. Row ids are those of docs/carryovers.tsv; F and G are rows of docs/master-theorem.md.

| Slice | What | Rows | State |
|---|---|---|---|
| 1a | quic's lists and rings are made once, at the size that is charged | mem-pushed-len, mem-with-cap | done; what is left of mem-with-cap is below |
| 1b | What clients that have proved nothing can hold, at every view of the run (`share_ok`) | mem-unproven-share | to do |
| 1c | The certificate names' trie and the TLS configuration at their proved size | mem-exact-flag | waits for phase-cl-wipeerr2, which rewrites the same fns |
| 2 | The peak of a turn and of start-up, ensured by `Server::turn` and `Server::boot` | mem-turn-peak | to do |
| 3 | Bounds for the per-call costs that have none, and constants that say something, leaf crates first | MC-7 | to do |

## The numbers

| Number | Was | Is | Made of |
|---|---|---|---|
| `conn_mem_sum`, a QUIC connection's bytes as summed | 4,299,209 | 4,299,257 | one more range in each of three packet number spaces (3 x 16): the list has room for the range that is put in before the lowest is dropped |
| `conn_mem_cap`, its published cap | 4,325,376 | the same | the sum, rounded up |

## Choices

- **A tuple of numbers is its own slot** (`byteq::capvec::Flat2`, `Flat3`). phase-cl-membound2 held quic's lists in `Slot`s, an `Option` each: 24 bytes for
  a range of 16, 1,024 bytes a connection. A tuple owns nothing, so no slot has to be marked empty; the lists take the bytes they took.
- **The retired ranges are moved up in place** (`EvictedCids::retire`, `prune`). They were rebuilt in a new list each time. No allocation now, and
  `c_retire` stays what it was (that branch had doubled it, for filling the new list).
- **`exact_copy` for the connection IDs a connection keeps**: `slice_to_vec` may take more than it copies.
- **Left in mem-with-cap**: `Connection.events`, `Connection.cid_updates` and the shell's slots. They are made by `with_capacity` at the size charged. A
  `CapVec` there changes the signature of about 25 fns of quic's streams and of the shell's units, which sessions quicens2, owes and recov are editing.
