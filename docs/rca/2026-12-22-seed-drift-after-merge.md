# Three batches red on a seed after a merge (C11)

- **Defect**: batches 12, 14 and 15 failed the seed gate in fns that none of the merged branches had edited: `quictls::lemma_accept_state`
  (8.06M), `quic::lemma_header_pn` (11.8M under seed 2), `quictls::feed_tls_ok` (4.48M under seed 0, above 12M under seeds 1 and 4), and
  quic's route-table token drain and `lemma_tbc_take`.
  Same root as `2026-11-16-smt-order-fragility.md`: declarations added by a merge change the text of every query in the crate, and Z3 takes another path.
- **Escape**: each branch was green on 5 seeds by itself. The gate said only whether a fn was over the cap, so a fn at 7.7M of 8M, or one
  that took 2.8 times as much under one seed as under another, looked like any other until a merge moved it.
- **Class**: C11.
- **What makes a proof drift**, measured on quictls, quic, tls, h3 and shell:
  1. Its cost is near the cap. Over the 5 seeds a sound proof stays within 1.10 of its least; above 5M a merge can finish it.
  2. Its spread is wide. `lemma_accept_state` and `feed_tls_ok` were cheap under seed 0; so seed 0 alone hides them.
  3. `hide`. Any `hide` in a body gives its query an axiom quantified over every spec fn of the crate, instantiated again on each case split.
     `add_built_b` took 5.4M with its hides and 2.4M without; cl-halfrtt met three lemmas over 12M that fell under 1.2M. But other
     bodies need them (h3's `RequestStream::on_data_b`: 4.9M with, 21.6M without). So each is measured.
  4. Large records passed whole. In the shell every ghost `SpecServer { .. }` update makes Z3 build some 67 terms per connection view.
     A state predicate behind `#[verifier::opaque]`, opened by the one lemma that reads it, took `put_back` from 5.4M to 1.8M.
- **Catch**: `scripts/rlimit-seeds.sh` prints a line `near: FN takes N under seed S, M under its best seed` for each fn above 5M, or above 3M with a worst
  seed 1.25 times its best (`tools/rlseeds.py`). A report and not a limit: whoever offers a branch splits those fns first. The cap on
  5 seeds stays the gate.
- **Fix**: the fns it named are split, contracts unchanged; the state is in `docs/areas/cl-incr.md`.
- **Limits**: 5 seeds are a sample. A proof within both bounds can still drift; nothing proves a query stable.
- **Evidence**: `scripts/gate-demos.sh`, the two demos of the `near` line (one fn near the cap, one with a wide spread; a steady one is not named).
