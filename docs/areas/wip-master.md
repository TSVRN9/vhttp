# WIP: three master-theorem pieces, saved as patches (2026-12-28, 05:30 UTC)

Unfinished work of three agents, each on `origin/phase-srv-int` at e1c05bfa0. **Not proved by quick.sh; do not land as is.**
Apply each with `git am docs/areas/wip-NAME.patch` on a branch of its own.

- `wip-quicens2.patch` (row cl-quicens2, `reset_seen` (a): a Stateless Reset naming the connection itself), five commits, docs and rows
  in the last. Its agent's last words: all 174 in the shell users verify under `dev.sh`; `quick.sh` not run. Next: `quick.sh` on every
  changed module, one job at a time. Its docs commit claims the part done, so land it only after that.
- `wip-uncounted.patch` (rows owes-uncounted and owes-lift (6)), four commits, then `wip-uncounted-uncommitted.diff` (`resting.rs`, on
  top). owes-uncounted is only sized (it needs a ruling: the small way makes `fair::socket_asked` false as written). A request of which
  only a FIN came is reset (dev.sh). The unsent GOAWAY case: three failures in the wiring left, `resting::lemma_rested_kept`'s rlimit
  among them. `apply_outs` measured 87.9% of 8M.
- `wip-witness.patch` (row cl-witness): accepting histories for probes, an ACK of a resent packet, an ACK-decided loss and persistent
  congestion (`critic/get/tried.rs`); the two top lemmas are not checked. Finding to record as a row: `persistent_loss` asks
  `first_sample_time < time` strictly, RFC 9002 §7.6.2 asks only for a prior sample.
