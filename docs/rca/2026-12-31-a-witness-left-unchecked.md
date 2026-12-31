# A conjunct added to a satisfiability base broke its witness in another module (fixed)

**Gap.** Step A of row mm-path-act (8972df50b) added `floor_zero` to `sat_base`. `api::conn` builds the witness for it and did not
establish the new conjunct, so `quic` did not verify whole.

**Run.** None: a proof failure.

**How it was missed.** Only the modules changed were checked, not `api::conn`, which calls `lemma_sat_conn`. Found by the
whole-crate run of step B.

**Fix.** `api::conn` calls `lemma_floor_zero`. No clause of the statement and no premise changed.

**Class.** C11 (a change checked apart from its users).
