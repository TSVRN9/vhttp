# WIP: three master-theorem pieces, saved as patches (2026-12-28, 05:30 UTC)

Unfinished work of three agents, each on `origin/phase-srv-int` at e1c05bfa0. **Not proved by quick.sh; do not land as is.**
Apply each with `git am docs/areas/wip-NAME.patch` on a branch of its own.

- `wip-quicens2.patch` (row cl-quicens2, `reset_seen` (a): a Stateless Reset naming the connection itself). quic and quictls half
  passes `dev.sh`; the shell half's last run had two failures whose fixes are not confirmed. Left: confirm them, quick.sh, docs and rows.
  New conjunct `reset_own::own_resets_heard` of `accounted_by`; `reset_corner` narrowed.
- `wip-uncounted.patch` (rows owes-uncounted and owes-lift (6)). First commit: the owes-uncounted row sized (it needs a ruling: the small
  way makes `fair::socket_asked` false as written). Second: a request of which only a FIN came is reset (dev.sh). Third: a request an
  unsent GOAWAY excludes: **not verified**. `apply_outs` measured 87.9% of 8M.
- `wip-witness.patch` (row cl-witness): accepting histories for probes, an ACK of a resent packet, an ACK-decided loss and persistent
  congestion (`critic/get/tried.rs`); the two top lemmas are not checked. Finding to record as a row: `persistent_loss` asks
  `first_sample_time < time` strictly, RFC 9002 §7.6.2 asks only for a prior sample.
