# h3holes-rejected-unwritten: state of the work

Verified and committed: `h3::api_spec::h3_rejected` (a request h3 rejects by itself had no response begun, the call writes nothing, our sending part is shut).
In `cl-h3holes-unwritten.wip.patch` (`git apply` it), not all checked: the ghost set `Emitted::rej`, its invariant `quic::h3s_rej::rej_ok` in `H3ServerG::ans_at`, the
ground `Grounds::blank` in `h3s_why::reset_why`, and `h3s_whyrun::reset_reason` reading what was written, with `lemma_rejected_written_rejects`.
Left: check quic modules h3s_rej, h3s_why, h3s_whyrun, h3s_glue, h3s_pump, h3s_send, h3s_drive, h3s_drain, h3s_fed, h3s_cut_off, h3_server_api, then quictls/qsg::reads and shell/no_reply_lost, reads.
