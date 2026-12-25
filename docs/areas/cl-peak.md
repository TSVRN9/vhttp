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
