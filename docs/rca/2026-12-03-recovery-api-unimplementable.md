# RCA: `RecoveryApi` as frozen could not be implemented (scaffold SC-1a, found by fill F-QREC)

Status: fixed on phase-sc-fqrec (44ed482, under coordinator rulings R1-R5, 2026-12-03). The trait's requires were
amended: no relation and no ensures changed. The spec-level preservation lemmas `quic::api::recovery_inv` (every relation
keeps `rec_inv` and the accounting `rec_acct` under its requires) and the verified `impl RecoveryApi for Recovery` are
the catch.

- **Defect.** Task 20's `RecoveryApi` (`crates/quic/src/api/recovery.rs`) could not be implemented by any type.
  Machine-checked counterexample (F-QREC spike, 1 verified on 275bb0d):
  - Start from `rec_init(0)` and call `on_sent(Handshake, 1200 B)`.
  - Then call `push_batch(Initial, acknowledged, one 1200-byte record on path 0)`, which meets every requires.
  - Then `pump_step`'s relation forces a view with `records_total == 0` but `space_count[1] == 1`, and with
    `bytes_in_flight == 0` but `sb(1, 0) == 1200`. So `rec_inv` is false there, while `lemma_wf` promises
    `wf ==> rec_inv`.

  The cause: `push_batch` never required that the pushed records had been counted by `on_sent` and were not already in
  the backlog. Its doc pointed at "the connection's `wf_rec`", which the trait does not state. The same review found
  four more holes:
  - `push_batch` and `on_discard` took trees with no `avl::wf`. Without it there is no `pop_min_b` and no height bound
    for `x_rec(2)`.
  - The held nodes (backlog plus teardown) had no bound: `on_discard` allowed repeated discards of a space. So
    `mem_len <= rec_mem_cap` was unprovable.
  - `rec_matches` tied only `pn`, `time`, `size` and `ack_eliciting`. `pump_step` must update the record's own path
    slot from exec data, and nothing tied the record's path, epoch or marks to anything.
  - `pc_apply` is evaluated against the end-of-batch epoch and first-sample time. No O(1)-per-record fold could be
    exact without "records no newer than their slot's epoch" and "a first sample's `now` is after the records held".
- **Escape.**
  - §7.3's witness `sat_RecoveryApi` shows one consistent chain (init, send, push, pump). It never shows that each
    relation keeps the invariant `lemma_wf` promises, for every input its requires admit.
  - The requires were written as "what the caller's `wf_rec` will give", with no statement of it at the trait.
  - T24-V's gap list compared the placeholder against the trait's clauses. It did not check the trait against itself.
- **Class.** C25, UNIMPLEMENTABLE CONTRACT, second instance. Here the requires admit an input that the trait's own
  invariant cannot absorb. In `RouteApi`'s instance (F-QR) a bound did not cover an input.
- **Catch.**
  - For this trait: `quic::api::recovery_inv::lemma_pres_*` proves, at spec level, that each relation keeps
    `rec_inv && rec_acct` under the amended requires; `lemma_init_acct` covers `rec_init`. `Recovery`'s `wf` is
    `rec_inv && rec_acct && parts_ok`, so the impl's proofs go through these lemmas.
  - For the class (proposed, coordinator's call): a trait's witness includes, per mutating method, a preservation lemma
    `inv(old) && requires && step(old, new) ==> inv(new)` over the trait's own relations, written with the trait. That
    is the obligation that would have failed at Task 20.
- **Evidence.** The counterexample is `.superpowers/sdd/2026-11-21-scaffold/fqrec-artifacts/rec_spike_counterexample.rs`
  (local). The amended requires and their obligations on the connection (QC-6) are listed in F-QREC's report.
