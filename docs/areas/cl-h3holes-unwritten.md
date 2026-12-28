# h3holes-rejected-unwritten: state of the work

Verified and committed: `h3::api_spec::h3_rejected` (a request h3 rejects by itself had no response begun, the call writes nothing, our sending part is shut).
In `cl-h3holes-unwritten.wip.patch` (`git apply` it), not all checked: the ghost set `Emitted::rej`, its invariant `quic::h3s_rej::rej_ok` in `H3ServerG::ans_at`, the
ground `Grounds::blank` in `h3s_why::reset_why`, and `h3s_whyrun::reset_reason` reading what was written, with `lemma_rejected_written_rejects`.
Left: The quic side is landed (seed 0 of each changed module). In the patch: shell (master::stop_answered, critics), RCA, the row.
Left: verify quictls/qsg::reads, shell/{master::sent, reads, critic::asked, critic::clauses, critic::refusals, critic}; cargo test.
