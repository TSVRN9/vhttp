# Area: memory, second part (cl-membound2)

Follows docs/areas/cl-membound.md, which says what one connection's cap is made of. Rows are ids of docs/carryovers.tsv.

| # | What | Rows | State |
|---|---|---|---|
| 0 | Every buffer in a memory sum is made once at its proved size; no growth factor | mem-exact-flag | done |
| 0b | The same for quic's small lists, charged at their length while they grow by pushes | mem-pushed-len | done |
| 0c | The buffers made by `Vec::with_capacity`, whose capacity std bounds from below only | mem-with-cap | open |
| 1 | What a turn, and start-up, hold at their peak: the statement, the list of allocation sites, then a byte bound per function, composed upwards | mem-turn-peak | statement and list below; started; the reports are checked |
| 2 | Nothing not yet validated holds more than its share | mem-unproven-share | done |
| 2b | No address holds more than its share | mem-per-address, bind-maxconns | open |
| 3 | Tables that grow on a gated packet only; a smaller number a connection without narrowing a contract | cat-C10 | the shell's address table and the connection's tables done; the route's statement open |

## Choices

- 0: the configuration keeps what a flight reads. Holding the chains' DER beside the Certificate messages kept each
  certificate twice, and an RSA key's e, p and q were read by nothing after the load. Dropping them takes 916,472 bytes off
  the cap and zeroes two secrets at boot.
- 0: `Octets` and not `CapVec` for the configuration. The secret-reach check follows the key into its holder, and a
  `CapVec`'s count would need a new `length` entry in tools/ct-driver/taint.txt, whose numbers may only fall.
- 0: chains in arrays of `MAX_CHAINS`, so the lists have no buffer to bound.

## Item 2: what a client that has proved nothing holds

`shell::share::share_ok`, a conjunct of `server_ok_run`, holds at every view of the run, whatever the network sent:

- at most 64 of the 102 slots are in their handshake: 881,590,272 bytes of slots, and 38 slots no such client reaches;
- at most 8 of those were created without a valid Retry token: 110,198,784 bytes. A sender of forged addresses never sees
  a token, so this is all it can hold, each slot until the handshake's deadline.

It adds no code. Each step was limited already (`admitted_ok`, `initial_adm`); what was missing is that a complete handshake
stays complete, which every call of a connection now says (`hs_dl_kept`, proved in `quictls::latch`).

**Not limited: one validated address** (row mem-per-address). quinn-proto 0.11.19 limits what waits in total
(`max_incoming` 65,536, 100 MiB of buffers) and tells the application whether the address is validated; quiche 0.30.2 leaves
accepting to the application. A text search of their endpoint, configuration and connection code finds no limit per
address. ngtcp2 1.26.0 has no endpoint: `ngtcp2_accept` judges one packet, and which connections to hold is the
application's.

## Item 1: what a turn holds at its peak

**Statement.** `Server::turn` ensures `peak <= mem_before + TURN_MEM()`, and `Server::boot` ensures `peak <= BOOT_MEM()`:
`mem_before` is the held memory the server's memory clause already bounds, and `TURN_MEM` is every byte the turn asks the
allocator for, whether or not it gives it back before it ends. The bytes asked for are counted by a second meter of
`byteq::budget::Budget`, lowered only by the fns that allocate; a buffer of `n` slots of `z` bytes takes `n * z`.

**Why requests and not the live bytes.** A live count needs each drop tied to its allocation, so a linear token in every
buffer. The bytes asked for in one turn bound the live ones from above with no fact about drops, and a turn's work is
bounded already (a fixed number of datagrams in and out), so the sum stays finite. If the number is too large to
be useful, one fn at a time can hand back what it freed (its own buffers, which it owns by value at its end).

**Why the Budget.** It goes through every costed fn already, so no exec signature changes and an ensures about units stays as
it is. A fn that says nothing about the bytes leaves them unknown, so the work can go in leaf by leaf, and nothing can be claimed at the
top before every callee has its clause. `X_TURN` itself bounds the bytes too, but it is near 10^12, which says nothing.

**How a clause is written.** `Budget::asked()` is the bytes asked since the budget was made. `ask_slots` raises it by a buffer's
slots times their size, as `size_of` gives it: Verus knows no number for it (`global size_of` would be an axiom), and rustc
checks that each is within `ask_z`. `owed(b, z)` is `asked + z * units left`: a fn that asks
at most `z` bytes for each unit it spends ensures `owed(final, z) <= owed(old, z)`, and that chains over calls and loops as
plain comparisons. At a call of an API, `owed`'s definition turns it into bytes. Used so far: byteq's budgeted fns, quic's receive path and all of h3.

**What is not proved.** The meter counts what a fn reports. That each buffer has its report is checked by a script
(`scripts/ask-sites.sh`), not by Verus; the first run found eight fns that reported nothing (docs/rca/2026-12-22-ask-not-reported.md).

**Order of the work.** Done: byteq, quic's receive path (`ring`, `ranges`, `frags`) at `quic::ask::ask_z` bytes a unit, and h3 up to
`H3Api` at `h3::ask::ask_z`. The
rest of quic takes the same line in 632 fns and 73 loops of 76 files (tried on 2026-12-22 with a script: one clause after `ensures`,
one line per `invariant`, and `lemma_ask_sizes` where a tree or a list is made; not checked, not kept). `phase-cl-costmaster`
rewrites those files, so the lines go in after it merges: writing them again costs minutes, merging them would not. It
rewrites the loader's `pratt`, `pem` and `mod` too, so start-up's bytes wait with it. One part
does not: a unit count for the fns that allocate that leaves out crypto's units.

**Why not from `X_TURN`.** It is set by hand with headroom (`c_turn_unit` is 2^47 units), so any bound of so many bytes a unit
over a whole turn is far above the machine's memory. The bytes need bounds of their own at the calls of quic's API, taken from
the leaves with each fn's own unit bound.

**Allocation sites** (2026-12-22, a text search of exec fns outside the tests; crypto and loader included). B: the fn takes
the Budget, so its clause can be added in place. The rest need the Budget, or a stated size that their caller charges.

| Crate | Sites, B | Sites, no Budget | Where most are |
|---|---|---|---|
| byteq | 11 | 14 | capvec, chunks, arena, queue: the leaves every other clause rests on |
| crypto | 0 | 44 | rsa, bignum, ecdsa: fixed sizes; one handshake's signature |
| tls | 9 | 63 | server_msgs, ch_ext, flight: one handshake; `build_config` at boot only |
| quictls | 7 | 1 | accept, seal, stash |
| quic | 66 | 155 | cid, frame, datagram, protect, conn/tx_*: per packet; route: per server |
| h3 | 42 | 31 | message, field_section, frame: per request |
| shell | 10 | 28 | handler, dgram; host and timers at boot only |
| os | 0 | 1 | arguments, at boot |
| loader | 4 | 106 | at boot only |

Twins count twice: many fns have a form without the Budget (`x`) beside the one the server runs (`x_b`).

## Where it stopped (2026-12-23): the merge with costmaster is not ready

The last offered commit is `36edc4d8f`, before the merge. The merge has `phase-cl-stage` (70de892bd) and `phase-cl-costmaster` (d0ea5c6d2).
On `08d71d4d0` `scripts/quick.sh` passes for byteq, crypto, tls, loader, h3, quic, quictls and shell (seed 0). To do before it is offered:

- `scripts/ct-check.sh` stops at the shipped claims: "no vector completes for cost root quic::frame::parse_frame_fields". Not looked into.
- After that, the pins of tools/ct-driver (budget, steps, labels) hold costmaster's values, not the merged tree's: review the difference, then write them.
- `scripts/ct-binary.sh`: the digests and shapes are costmaster's too. The changed symbols are to be read and recorded in
  docs/crypto-binary-audit.md; `tools/doclint.py` fails until its dump digest there is the new one.
- `cargo test`: ctmir's `row_beside_body` (tests/lower.rs) fails; crates/ctmir is costmaster's, unchanged.
- Row ct-capvec-index: costmaster pins `RecvPns::is_duplicate` and `EvictedCids::is_gone` as paid; close the row if the merged run agrees.
- Not run on it: five seeds, ready.sh, prepush.sh, the full quick.sh. `QuicServerG::accept` was at 7,923,810 on seed 1 before the merge.
