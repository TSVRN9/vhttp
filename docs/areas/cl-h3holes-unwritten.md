# h3holes-rejected-unwritten: state of the work

Verified and committed: `h3::api_spec::h3_rejected` (a request h3 rejects by itself had no response begun, the call writes nothing, our sending part is shut).
In `cl-h3holes-unwritten.wip.patch` (`git apply` it), not all checked: the ghost set `Emitted::rej`, its invariant `quic::h3s_rej::rej_ok` in `H3ServerG::ans_at`, the
ground `Grounds::blank` in `h3s_why::reset_why`, and `h3s_whyrun::reset_reason` reading what was written, with `lemma_rejected_written_rejects`.
Left: h3s_rej, h3s_why, h3s_whyrun, h3s_ans pass on seed 0 with the patch; check the other quic modules it touches, then quictls/qsg::reads and shell/no_reply_lost, reads.
