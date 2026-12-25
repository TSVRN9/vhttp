# Area: memory a reader can use (cl-memturn)

Follows cl-membound.md, which says what a connection's cap is made of. The work comes from phase-cl-membound2 and phase-cl-costmaster, taken
apart into slices that each stand alone. Row ids are those of docs/carryovers.tsv; F and G are rows of docs/master-theorem.md.

| Slice | What | Rows | State |
|---|---|---|---|
| 1a | quic's lists and rings are made once, at the size that is charged | mem-pushed-len, mem-with-cap | done; what is left of mem-with-cap is below |
| 1b | What clients that have proved nothing can hold, at every view of the run (`share_ok`) | mem-unproven-share | done |
| 1c | The certificate names' trie at its proved size; the TLS configuration is left | mem-exact-flag | trie done; the row is open for `ServerConfig`, see Choices |
| 2a | A meter of the bytes asked of the allocator beside the Budget (`asked`, `owed`): byteq and quic's receive path | mem-turn-peak, mem-ask-sites | done; mem-ask-sites is open: only text checks (a script, and textgate's list of places that allocate) find a buffer nobody reports |
| 2b | The same clause on every budgeted fn of h3, up to `H3Api` | mem-turn-peak | done |
| 2c | The rest of quic, then quictls and shell, up to `Server::turn` and `Server::boot` | mem-turn-peak | to do |
| 3 | Bounds for the per-call costs that have none, and constants that say something | cost-parser-none, cost-turn-constant | not begun: neither can be cut by leaf crate, see below |

## The numbers

| Number | Was | Is | Made of |
|---|---|---|---|
| `conn_mem_sum`, a QUIC connection's bytes as summed | 4,299,209 | 4,299,257 | one more range in each of three packet number spaces (3 x 16): the list has room for the range that is put in before the lowest is dropped |
| `conn_mem_cap`, its published cap | 4,325,376 | the same | the sum, rounded up |
| Slots of clients still in their handshake (`share_at`) | not stated of a view | 881,590,272 | 64 of the 102 slots (`RETRY_THRESHOLD`) x 13,774,848, a connection's cap |
| Slots of clients that have shown no address (`unproven`) | not stated of a view | 110,198,784 | 8 (`retry_hs_at`) x 13,774,848 |

## Choices

- **A tuple of numbers is its own slot.** phase-cl-membound2 held quic's lists in `Slot`s, an `Option` each: 24 bytes for a range of 16, 1,024 bytes a
  connection, and `ctmir`, which reads an index into a `Vec<(u64, u64)>` and not into a `Vec` of slots, lost its step bound of `RecvPns::is_duplicate` and
  `EvictedCids::is_gone`. A tuple owns nothing, so no slot has to be marked empty. Verus knows no `Clone` of a tuple where a trait asks for one, so
  `Elem::S` no longer asks: the constructors do, with the slot type as a parameter of their own (`CapVec::new`, `with_slots_b`).
- **The retired ranges are moved up in place** (`EvictedCids::retire`, `prune`). They were rebuilt in a new list each time. No allocation now, and
  `c_retire` stays what it was (that branch had doubled it, for filling the new list).
- **`exact_copy` for the connection IDs a connection keeps**: `slice_to_vec` may take more than it copies.
- **The names' trie is one `CapVec` made with its room** (`Trie::new`), 12 octets a slot, so `NAMES_MEM` (6,291,468) is proved. It was copied at the end into a buffer
  of its length, under a ghost flag that no proof tied to the capacity. The ticks are the same: filling the room costs what the copy did.
- **The TLS configuration is not ported.** phase-cl-membound2 made the chains ghost and swapped the keys out of the chains' `Vec` inside `build_config`.
  cl-wipeerr2 has since settled that `build_config` borrows the chains and `ServerConfig::new` cannot fail, so that a refused key is wiped where it lies. The old
  commits undo that, to take 851,968 of 1,416,241,152 bytes off the server's cap. The buffers can be made exact under `ConfigTables` instead: row mem-exact-flag.
- **Left in mem-with-cap**: `Connection.events`, `Connection.cid_updates` and the shell's slots. They are made by `with_capacity` at the size charged. A
  `CapVec` there changes the signature of about 25 fns of quic's streams and of the shell's units, which sessions quicens2, owes and recov are editing.

## What a client that has proved nothing holds

`shell::share::share_ok`, a conjunct of `server_ok_run`, holds at every view of the run, whatever the network sent. At most 64 slots are in their handshake,
so 38 are out of reach of a client that finishes none. At most 8 of those were created without a valid Retry token: a sender of forged addresses never sees
a token, so 110,198,784 bytes of the slots' memory is all it can hold, each slot until the handshake's deadline. The bytes are stated where
each slot is within its cap (`mem_ok`), which boot and every turn ensure of the view they end at (`mem_shipped`); the counts hold at every view. `unproven` is a fold over the run and its units, not a set some
history explains, so nothing in it can be chosen.

It adds no code. Each step was limited already (`admitted_ok`, `initial_adm`); what was missing is that a complete handshake stays complete, which
`accept_kept` now says of every call of a connection (`quictls::latch`). Two relations gained that clause: `qs_ensures_pump_backlog` and
`qs_ensures_retire_closed`.

**Not limited: one validated address** (row mem-per-address, which needs a ruling). quinn-proto 0.11.19 limits what waits in total and tells the application
whether the address is validated; quiche 0.30.2 leaves accepting to the application; ngtcp2 1.26.0 has no endpoint. None has a limit per address.

## The meter of slice 2

`Server::turn` is to ensure `peak <= held before + TURN_MEM`, with `TURN_MEM` every byte the turn asks the allocator for, freed before its end or not. A count
of the live bytes would need each drop tied to its allocation; the bytes asked bound them from above with no fact about drops.

`Budget::asked()` counts them, and only a fn that allocates raises it, by slots times `size_of` of a slot. `owed(b, z)` is `asked + z * units left`. A fn
that asks at most `z` bytes for each unit it spends ensures `owed(final, z) <= owed(old, z)`, which chains over calls and loops as a comparison. A fn that says
nothing of the bytes leaves them unknown, so nothing can be claimed at the top before every callee has its clause.

- **No size is trusted.** Verus knows no number for `size_of` of these types, and a `global size_of` would be an axiom. `ask_z()` of each crate is the
  largest of them or 1,024, and `const` assertions, which rustc checks, say that each is within 1,024.
- **What is not proved**: that each buffer is reported, and at its size. `scripts/ask-sites.sh`, an unproved script, and textgate's list of the places that allocate (asks.rs) look for the first, over the text; the second is for review (docs/rca/2026-12-22-ask-not-reported.md).

## What slice 3 turned out to be

Read on 2026-12-24 against phase-cl-costmaster (d0ea5c6d2):

- **The list without bounds** is `tools/ct-driver/expected-cost.txt`: 19 `bounded`, 18 `none` (row cost-parser-none). The fns have Verus bounds already, by
  the Budget; the `none` says that `ctmir` cannot read their MIR. No change of a leaf crate adds a line, and costmaster leaves the file as it is.
- **The turn's constant** (MC-7, row cost-turn-constant) is 1026 polls, each charged as the dearest unit. That branch brings 1.4e17 down to 2.8e9 with a
  constant for each kind of call in `quictls::api`, and new terms in `x_turn`. Those are contracts of quictls, quic and shell (213 files there).
- **Its leaf crates hold something else**: every buffer's free is charged, by a `CapVec` that no longer frees its elements when dropped. A caller that is not
  changed with it leaks, so byteq cannot land without the crates above.

Slice 2 does not need it. This said that it does, because at `ask_z` bytes for each of today's 1.4e17 units the peak of a turn is a number without
meaning; but the peak need not be taken from the units. It is a sum of caps in bytes, one for each call (docs/areas/cl-mem0.md). The clauses of 2a and
2b hold whatever the constant is.

## The branch was rewritten once

The first push of slice 1a (0c67a7120) had a merge marker line in docs/carryovers.tsv and lacked the row sc-input-cost-retired. `ratchet_walk.py` reads every
commit of a branch, so a later commit cannot mend that. On 2026-12-24, before anything was offered, the six commits were made again with that file right in the
first and pushed over the old ones (old tip 97836677b). Their code is the same but for one import in the two files `sc_conn_view.py` writes.
