# h3holes-rejected-unwritten: state of the work (WIP, row still open)

**Done.** On the branch: `h3::api_spec::h3_rejected` (a request h3 rejects by itself had no response begun, the call writes nothing, our sending part is shut).
In `cl-h3holes-unwritten.wip.patch`, not landed: the ghost set `Emitted::rej`, its invariant `quic::h3s_rej::rej_ok` in `H3ServerG::ans_at`, the ground `Grounds::blank` in
`h3s_why::reset_why`, `h3s_whyrun::reset_reason` reading what was written, `lemma_rejected_written_rejects`, and shell/no_reply_lost.

**Left.** The patch is not verified as a whole: some quic modules passed while it was written, the exec modules and every user (quictls/qsg::reads, shell) did not all run.
No RCA addendum, row not closed.

**Next.** `git apply docs/areas/cl-h3holes-unwritten.wip.patch`, then `scripts/quick.sh` on each changed quic module, then quictls/qsg::reads, shell/reads, shell/no_reply_lost.
