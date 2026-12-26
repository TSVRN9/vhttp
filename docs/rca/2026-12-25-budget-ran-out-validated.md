# A validated path fell silent after 2^64 bytes (cl-owes3, 2026-12-25)

Found by cl-owes3, proving that nothing in quic holds back a 1-RTT probe the server owes (`quic::api_spec::road::lemma_probe_fits`).

- **Defect**: `AmpBudget` counted every byte sent in a `u64`, and gave a validated path `u64::MAX - sent` as its budget. RFC 9000 §8.1 limits what is sent *before* the address is validated; after that nothing does. A path that sent close to
  2^64 bytes had no budget left: the connection sent nothing more, not even a close, though its client was there. At 100 Gbit/s that takes 46 years, so nobody met it.
- **Escape**: `budget_spec` said what the code does, and `run_may` only says what must not go. No clause said that a validated path is free.
- **Class**: C12, a liveness gap: a bound of the code that the RFC does not have, which only stops the server from sending.
- **Fix**: the budget of a validated path is `u64::MAX`, and `sent` is counted only until then (`crates/quic/src/amp.rs`).
- **Catch**: `AmpBudget::lemma_budget_free`, in the connection's invariant as `road_ok` (api_spec/road.rs): the budget of each validated path is whole. `shell::home_road::lemma_probe_spent` reads it at every wait, so a budget that runs
  out again fails the proof of `master::rests`.
- **Evidence**: `scripts/dev.sh` on `quic/amp`, `quic/path`, `quic/conn::open_road`, `quic/api_spec::road`; the branch's handover says what ran in full.
