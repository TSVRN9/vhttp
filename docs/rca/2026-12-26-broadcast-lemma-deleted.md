# A lemma that only a broadcast group named was deleted as dead (cl-actok, 2026-12-26)

- **Defect**: commit 52e5fd6bc deleted `ld_run::lemma_room_chain`, which no fn calls by name. It was a member of `group_ld_grew`, and
  `Connection::free_one_b` and `free_room_b` (`conn/rec_room.rs`) had `ld_room`'s transitivity from that group alone. Both failed on every seed.
- **Effect**: no shipped behaviour. quic did not verify from 52e5fd6bc to the fix, about two hours of pushed heads.
- **Escape**: the modules of the deleted lemmas were checked with dev.sh, not the modules that `broadcast use` the group. `cargo check` and `cargo test`
  see no proof. The next run of the whole crate was the seed run, whose first seed failed; the other four then each cost a Verus run.
- **Class**: a proof fn's users are not only its callers. "No caller" from proof-callers is no evidence that nothing uses a member of a broadcast group.
- **Fix**: the lemma is back as a plain proof fn and both fns call it by name, so proof-callers sees the use.
- **Catch**: quic's whole run (verify.sh, rlimit-seeds.sh) fails on it, as it did here. The skill verus-proof-techniques says what to check before a
  broadcast lemma is deleted.
