# A step handed over with two proofs that no longer verified (cl-quits, 2026-12-28)

- **Defect**: `Ready: b53cf7e7e` changed `woven::whole_one` (the transmit that ends its connection is woven, not `put_all`), and
  `paths_burst::lemma_burst_shut`, `paths_kept::lemma_kept_shut` and `lemma_next_quiet`, which asserted the old form, failed. No server
  fault and no statement change. Fixed at 10c8249e6.
- **Escape**: the modules to check were taken from the files the branch edited. `paths_burst` and `paths_kept` came in by a merge and use
  the changed definition without naming `whole_one`: they call `reveal(whole_next)`. The whole crate was run only before the merge.
- **Class**: a check's scope chosen by hand, narrower than what the change reaches.
- **Catch**: the proof obligations themselves, at the integrator's whole-crate run. For a branch: after a change of a definition or
  contract, run the whole crate (`scripts/quick.sh shell`) before `Ready:`; a list of edited files is not the list of users.
