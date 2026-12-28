# cl-stmt: the clauses of the master statement that refused a lawful server

| Row | Clause | State |
|---|---|---|
| mm-burst-used | MM-140, `Counted` in `act_ok`: `window_met` | done |
| mm-pto-room | MM-141, `Pto` in `act_ok`: `probe_let` | done |
| mm-persist-once | MM-142, `Persist` in `act_ok`: `lasts_anew`; of our lives, row mm-persist-anew (closed, cl-recacts2) | done |
| mm-loss-frames | MM-143, `loss_wait`: `waited`, a packet's ACK frames one by one | done; proved of our lives for any packet |
| mm-active-path | MM-144, `Act::Path`, `path_ok`: the connection stays where it was; that a run writes it, row mm-path-act | done |
| cl-closes, first history | MM-145, `must_close`: `app_ends`, `request_ends` | done; that our server keeps it, row mm-end-request |
| cl-closes, second history | MM-146, `may_close`: `app_may` | done; that the stream was open, row mm-close-refused |
| mm-evict-probes | MM-147, `lost_ok`: `unprobed`; `probes`, `burst` and `sent_allowed`: `can_probe` | done; of our lives after a probe timeout, row mm-evict-owed |
| mm-woven-rest | `story::accounted_by`: `accounts_proved` of the whole lives (`blind_rest.rs`) | done |

Each has in `crates/shellcritic/src/critic/lawful.rs` (or beside its old critic) a history that was refused and is accepted now, and a breach that is still refused.
RCAs: docs/rca/2026-12-25-count-of-another-moment.md, 2026-12-25-frames-taken-at-once.md, 2026-12-25-path-it-cannot-use.md, 2026-12-25-close-for-bytes-not-needed.md, 2026-12-25-path-paid-the-probe.md.
