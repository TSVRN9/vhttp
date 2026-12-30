# A batch pushed nine quic proofs over the cap (cl-quicseeds)

Status: fixed for the fns below; the class is open in one point (Residual).

- **Defect**: `scripts/rlimit-seeds.sh quic 5` of 751e4b047 (batch 13) failed, where 79e8efa70 passed: `Streams::gc_b` out of
  rlimit on seed 1, the cost ensures of `PieceSet::take_piece` and `RangeSet::take_first` on seed 3, and six fns over 8,000,000
  on some seed (`poll_transmit_b` 9.37M, `timeout_ends` 9.16M, `on_datagram_body_b` 8.61M, `serialize_payload_c` 8.36M,
  `on_arrived_b` 8.25M, `lemma_recv_anchor` 8.23M).
- **What did not cause it**: the new module `route::owners`. No query of these fns holds a symbol of it (Verus prunes by
  reachability). The SMT text of `conn::tx_build` grew by 13 declarations and 28 asserts in 5.8 MB, so no broadcast or newly
  open spec reaches it either.
- **Causes**, measured by the same seeds on both trees and by `assume(false)` probes:
  1. An exec fn whose contract is its callees' contracts passed on, unfolded again at its return. New clauses in the batch
     (`dry_quiet`, the clauses of `recv_stream`, the teardown's) raised the price of each. `timeout_ends`: 0.27M up to its last
     call, 9.16M whole. `on_datagram_body_b`: 0.33M before its closing lemma, which carried 6 of about 30 clauses across the
     one field `arm_redraw` writes.
  2. A cost ensures with a product of two names (`(n - m) * c_gc()`, `c_rs() * (ht + 1)`) left to the main query: the solver
     finds the step on most paths and not on all. 2.3M to 3M on four seeds of `gc_b`, over 12M on one, with 30,000
     instantiations: no quantifier at fault.
  3. A fn in its module's shared solver, whose neighbours grew (`lemma_recv_anchor`, 2.3M on 79e8efa70 to 3.9M to 8.2M).
- **Fix**, no contract changed: the closing clauses in a proof fn over the old and new states (`lemma_timeout_ended`,
  `lemma_armed`, `lemma_arrived_moved`, `lemma_poll_dry`); each cost product as a step of its own (`lemma_gc_cost`; in
  `take_piece` and `take_first`, which do not ship, an `assert .. by (nonlinear_arith)` in the body); a loop's step in two
  lemmas (`serialize_payload_c`); `spinoff_prover` on `poll_transmit_b` and, for `lemma_recv_anchor`, on the neighbour
  `lemma_polled_split`: the anchor's text is pinned by the RFC quantity gate, and an attribute on it asks for a re-review.
- **Why it got through**: a branch is handed over with its modules checked on seed 0; the five seeds run once, on the merged
  batch. A fn at 6M to 7M on the branch's base gives no sign there, and the merge of two branches' clauses takes it over.
- **Residual**: `rlimit-seeds: near:` lines list what the next batch may push over. Split those before the next merge of
  several branches (move in `.claude/skills/verus-proof-techniques`, "An exec fn's closing clauses").
