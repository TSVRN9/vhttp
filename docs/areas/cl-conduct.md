# cl-conduct

Rows: mm-theirs-inline closed (docs/rca/2026-12-26-reason-after-the-close.md), mm-close-late closed
(docs/rca/2026-12-28-no-error-after-a-violation.md). mm-stop-told closed (below). For mm-slow-handshake and mm-path-backoff
see docs/carryovers.tsv.

mm-close-late: `master::closes_quiet` is what a statement can ask of the code; the RCA says what it cannot.

mm-stop-told: `master/leave.rs` states it, `served.rs` lifts it from the run (`Server::part` marks a view where every
client is told), `lib.rs` carries the clock reads through the stop's phases (`phase_timed`, `turn_timed`). No server code
changed and no bug was found. Left: row mm-stop-waits.

A stop that excuses a repeated close after the client's CONNECTION_CLOSE (`tls_stop_at`, `h3_stop_at`) must now come in the
turn that took that packet in (`same_turn`). Before, a server could drain in silence and answer turns later (RFC 9000
§10.2.2). No server code changed: ours justifies a repeated close by a frame alone (`broke_first`).

## State at the stop (2026-12-28, WIP, branch phase-cl-conduct2)

Done: phase-cl-conduct merged (on phase-srv-int); mm-stop-told closed (left: mm-stop-waits); mm-slow-handshake closed
(branch cl-conduct2-slowhs, merged; left: mm-wake-paths); mm-path-backoff closed (branch cl-conduct2-pathbackoff, merged;
left: mm-path-timer); the `same_turn` fix of `tls_stop_at` and `h3_stop_at`. The cheap gates run by hand passed on the merged
tree before the last commit (textgate, carryovers, proof-callers, requirements, exec-callers, check-quotes, rfc-quantity,
duvet, acceptance).

Checked on the merged tree, seed 0, `scripts/quick.sh shell/MOD`: assembly, closed_h3, critic::{alert, clauses, get::*,
lawful, leave, retried, slow, theirs}, home_end, home_fired, home_new, host, master. `critic::alert` also passed seeds 0-4
before the two agents' merges.

Left, and no `Ready:` commit until it is done:
- `critic::cut_short::lemma_must_is_may` ran over the rlimit on the merged tree. It was then split (`lemma_over`); the split
  has not been checked.
- Not checked on the merged tree: the other master::* modules, moves, served, server, slept, slow, story, theorem, the crate
  root (`--verify-root`: `run` passed before the merges).
- Not run on the merged tree: cargo test (passed before the merges), ct-check, seeds 1-4, the whole crate.
  `slow::lemma_hs_given_up_at` took 86% of the rlimit on seed 1 on its own branch.

Next step: `scripts/quick.sh shell/critic::cut_short`, then the unchecked modules above.
