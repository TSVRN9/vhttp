# The schedule's theorem held of a run nobody ran (phase cl-outsdrop2; 2026-12-22)

Status: fixed on phase-cl-outsdrop2 (offered at 21b6f55c), before any merge. Class C28's shape, in a theorem instead of a witness.

- **Defect.** `host::turns_fair` at a68dd6dc said: there is a run of turns, fair, whose waits are the log's. Its views were bound by the
  `exists` and by nothing else, so views made up for the purpose met it: a server that starved a connection could be given a run in which that
  connection was never in the ring. `server_ok` had its own `exists` for its own run; that the two were one run was true and not said.
- **Escape.** Each part was proved from the real views, so every proof and every ensures of `Server::turn` was right. The loss was in the last
  step, where the witness is dropped and only what the `exists` body says is left. A fresh reviewer found it by asking which bad server meets
  the statement.
- **Fix.** One `exists` for both (`turns_of`): the views are `server_ok`'s run's, in its order (`woven`), sound (`view_sound`), and each wait
  is placed in its turn by the count of clock reads before it (`placed`).
- **Class.** A top-level `exists` ties its witness to the outside only by what its body says. The check is a review question, not a gate: for
  each bound variable of a top statement, what stops a bad server from choosing it? It is in the review brief of this area
  (docs/areas/cl-outsdrop2.md).
- **The same once more.** The second review of the area found the next one down: the view between a turn's two halves was bound by an
  `exists` in `fair::pump_ran` alone, so with a timer due a connection could be labelled pumped that was not. A label now names a step of
  the run itself (`compose::stretch`).
- **Evidence.** `fair::woven_at`, `compose::stretch`, `host::turns_of`.
