# cl-stmt: the clauses of the master statement that refused a lawful server

| Row | Clause | State |
|---|---|---|
| mm-burst-used | MM-140, `Counted` in `act_ok`: `window_met` | done |
| mm-pto-room | MM-141, `Pto` in `act_ok`: `probe_let` | done |
| mm-persist-once | MM-142, `Persist` in `act_ok`: `lasts_anew`; of our lives, row mm-persist-anew | done |
| mm-loss-frames | MM-143, `loss_wait`: `waited`, a packet's ACK frames one by one | done; proved of our lives for any packet |
| mm-active-path | MM-144, `Act::Path`, `path_ok`: the connection stays where it was; that a run writes it, row mm-path-act | done |

Each has in `crates/shell/src/critic/lawful.rs` (or beside its old critic) a history that was refused and is accepted now, and a breach that is still refused.
RCAs: docs/rca/2026-12-25-count-of-another-moment.md, 2026-12-25-frames-taken-at-once.md, 2026-12-25-path-it-cannot-use.md.
