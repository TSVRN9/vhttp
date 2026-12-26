# cl-peak: the memory bound as part of the theorem

Rows: mem-turn-peak, mem-ask-sites. Base: `phase-srv-int`, with `phase-cl-batch13`.

## Turns: `peak_ok` is a conjunct of `master`

`Server::boot`, `turn`, `part` and `stop` ensure `peak_ok(hist, res.asked)` with no premise. Before, it held under `U::capped()`, which said
`sized()` of the shipped server: that each type a cap counts is no larger than the bytes written down for it.

**How the premise went, with nothing new trusted.** vstd specifies `core::mem::size_of`: its answer is the spec `size_of` that `sized()`
speaks of. So an exec fn can ask.

- `sizes_ok() -> r`, `ensures r ==> sized()`, in tls, h3, quic and quictls (`api_spec/mem_ask.rs`). It compares each `size_of` with the
  number in `sized()`. After rustc's folding it is a constant.
- `host::serve_keyed` calls it before `Server::boot` and stops with a line to the operator if it says no. It cannot in a
  build that exists: rustc's `const` assertions in the same files check the same numbers.
- `Server::boot requires sized()`. Its one caller has it.
- `lemma_capped` on `ConnApi`, `H3ServerApi`, `RouteApi`, `AdmissionApi`, `QuicServerApi` and `Units`: `sized() ==> Self::capped()`. An
  implementation that has not proved its caps can no longer be plugged in and claim nothing.
- `critic::peak::lemma_dear_turn_in_master_rejects`: `master` refuses a run with one turn over `TURN_MEM`.

## Start-up: `Res.boot <= BOOT_MEM` is a conjunct of `master`

`Res.boot` is the most bytes held at any moment from the first file read to the first turn. `Server::boot` ensures the bound whether it
boots or refuses. `BOOT_MEM` is below `MEM_TOTAL + TURN_MEM` (`peak::lemma_boot_below`), so one number holds for the whole life.

**Why not the sum of all requests, as for a turn.** The checks of an RSA key make and drop buffers for each octet of each product. Their sum
is far above what is ever held. So a start is counted on another meter, `byteq::live::Live`: the bytes held now, and the most so far.

- `byteq::live`'s constructors (`zeros`, `octets`, `room`, `copy`, `marks`, `words`, `longs`) raise it, each by its own size. `free` and
  `free_list` take the buffer, drop it, and lower it. Nothing else lowers it, so a buffer dropped without them still counts as held.
- A fn says `within(old, new, keep, top)`: it leaves at most `keep` more bytes held, and never had more than `top` more.
- The meter begins at 0 in `host::serve_keyed`, before the two files are read (`meter()`, feature `root`, as `mint`).
- `loader::load::boot_mem` has the loader's bound, `m_load`, in the two files' lengths. `mem_ask::m_units_boot` adds the slot table, the
  timers and the rings.
- Two fns report their bytes another way: crypto's `rsasp1` by a table (`Live::passed`, as in row mem-crypto-table), and `names` on the
  Budget (`names_on` moves them over).
- The sizes are the compiler's (`loader::load::boot_mem::sizes_ok`, `Units::lays`), asked before boot with the turns' ones.
- The PEM reader, the DER layouts and the configuration now make each list once, with room for all it will hold. What the configuration
  keeps is charged at that room (`ServerConfig::mem_len`), and the certificates' list has as much as there are blocks.
- The two files' buffers (1 MiB each) are freed before the first turn: a turn's bound does not count them.

## Who asks the allocator: decided on the MIR, by a proved check

`ctmir::asks`, run by `ct-front claim` in scripts/ct-check.sh over the MIR of the shipped build. `asks_sound` is a conjunct of
`claim::claim_ok`.

- A **site** is a block of a workspace fn that runs something which may reach the allocator through code of other crates (std, vstd,
  vest_lib). The check follows calls and drop glue. A call that the dump does not resolve is a site. A fn of another crate with no body in the dump
  counts as one that asks, unless a `quiet` line names it.
- The sites are exactly the `ask` lines of tools/ct-driver/expected-asks.txt, with the number of blocks for each fn and callee. A buffer made
  in a fn that has no line, or one more in a fn that has, fails the build. So does a line that is stale.
- `theorem_asks`: whatever a workspace fn runs that reaches the allocator in any number of calls has its line.
- The body of each workspace fn is read in some dump, or the check stops (`held`).
- Tests: crates/ctmir/tests/asks.rs (a line missing, a block more, a stale line, an unresolved call, a fn with no body). A second program,
  written apart and unproved, gave the same fns and callees on the same dumps.

It sees what the two older checks miss by their own account: a derived `Clone`, an alias, a push on a `Vec` declared in another file. Those are
the token rule of textgate, which stays because it needs no build, and scripts/ask-sites.sh, which stays because it asks for a report beside
each step.

## Constructors that a report must stand before

`Budget::room(k)` counts `k` bytes and gives a tracked `Room` of them; nothing else makes one, and it cannot be copied. `byteq::room::copy_in`,
`box_in` and `quic::mem::exact_copy_in` take a `Room` of at least their buffer's size. So a copy or a box made by them with no report, or
with one too small, does not verify. The 16 places of the token rule's list that were a copy or a box in a fn with the Budget at hand use them now
(quic's connection ids and close reason, the handler's header and body, the Retry's id, the handshake's traffic keys).
A constructor holds one step that may allocate (scripts/ask-sites.sh, unproved, and the `ask` lines).

## What stays unproved

`master` says: the bytes **reported** in each turn are at most `m_turn`, and those reported held during start-up at most `BOOT_MEM`. From
there to what the process has from the allocator, these steps are not proved:

1. **That a site has its report, and of the right size** (row mem-ask-sites). The check says who asks. For the constructors that take a `Room` the report
   and its size are proved. At every other site (the `ask` lines) the report is an `ask` that a person puts beside the step.
2. **The tables** for crypto and the fns whose signatures ct-check pins (rows mem-crypto-sizes, mem-crypto-table): read off the code, counted
   by tests under an allocator that adds up.
3. **The capacity std gives**: that `Vec::with_capacity(n)` and `from_elem` ask for `n` entries, and that a push below the capacity asks for nothing
   (row mem-with-cap for the long-lived ones). vstd says nothing of a capacity.
4. **The `quiet` lines**: std's panics, `__rust_dealloc`, `process::exit`, `CStr::from_bytes_with_nul` and libc's calls are taken not to ask.
   A panic's own allocations are not counted. No other claim uses these lines.
5. **`Io`**: what an implementation allocates (os: the arguments, a path at `open`, the text of an OS error), and the few lines
   `host::program` makes itself.
6. **The allocator's own overhead**, and memory that is not from it: the stack, the binary, the kernel's socket buffers.
7. The premises of every ct-front claim: that the dump is the MIR rustc compiled (TRUSTED.md, `ct-dump`), and the statements in `asks.rs`.
