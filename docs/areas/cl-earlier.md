# cl-earlier: the answer to an earlier PATH_CHALLENGE

The server no longer starts a new challenge on a path while one it sent there has time left (RFC 9000 §9.3, §8.2.3; ruling of the coordinator).
Row mm-earlier-answer is closed; docs/rca/2026-12-26-earlier-challenge-forgotten.md.

## Contracts that read differently
| What | Change | Why |
|---|---|---|
| `conn_paths::paths_asked` | takes the time and the PTO; "a challenge is owed on the path left" became "owed, or sent and not `expired`" | the ruling: one out is not replaced |
| `conn_moved_asked`, `Connection::asked` | pass the step's time and PTO to it | as above |
| `Connection::ask_moved` | new `requires now == old(self).now` (its one caller passes `self.now`); new `ensures`: a challenge to the path left that has time left stays as it was | the expiry is judged at the connection's time; the second keeps the fault from coming back |
| `Connection::challenge_path` | also ensures `now` and `peer_tp` kept | so that the PTO is the same after it |

New: `Paths::challenge_waits`, the witness `sat_paths_asked` (both arms, the expiry, the next one). Three tests in crates/quic/tests assert the new behaviour.
`shell::critic::get::asleep::lemma_last_one_rtt` is phase-cl-debt's split (0d8d9a78e), taken over unchanged.

## Open
- mm-left-outlived: a challenge out when the client leaves may expire or be lost afterwards; `master::owes_left` then owes one that the server does not send.
- `quic::conn::Connection::on_gated_one_b` is at 7.8M on seed 0, as on the integration head before this branch.

## Checked
Code head 71c85586d (the later commits are docs). quic and shell whole on seed 0; the changed modules (`api_spec::conn_paths`, `conn::cids`, `conn::rx`,
`path`, `conn::bridge`, `api_spec::conn_vocab::sat`, `critic::get::asleep`) on seeds 0 to 4; cheap gates and `cargo test`. Seed 1 of the quic modules
ran at 9b692ea23, before the merge that changed only `conn::stream_count`; quictls whole ran there too.
Before that merge of the integration branch: quic and shell whole on five seeds (2e4ca1f72), `scripts/ct-check.sh` green.
Not run since: ct-check; `scripts/prepush.sh` as one (it rekeys mutants); gate-demos, ct-binary; verify.sh.
