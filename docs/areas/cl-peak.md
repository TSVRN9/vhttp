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
- The PEM reader, the DER layouts and the configuration now make each list once, with room for all it will hold.
