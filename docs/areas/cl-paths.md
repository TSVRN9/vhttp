# cl-paths: a client that changes address

Goal: `master::act_ok` for lives of several addresses (rows mm-rec-paths, mm-path-act).

| Step | What | State |
|---|---|---|
| 1 | The statement: `Act::Lapsed`, `left_stranded`, `path_back`, `lapse_by` (MM-210, docs/rca/2026-12-26-path-left-by-the-clock.md); the whole lives have the act (`pathed::lapses`, `pathed::lapsed`) | done |
| 2 | `on_path` of the whole acts is the address of the active path (`road`), at every view of an open connection (`path_told::lemma_paths_named`; the slot always has an address for that path) | done, not yet in `accounts` |
| 3 | A datagram that is no probe goes on the active path only (`paths_sent`, `path_heard::on_active`), so each `Sent` of a life goes to `on_path` or only probes (`sent_on::lemma_whole_on`, in `act_ok::life_had`) | done, but for a datagram that is a close alone |
| 3b | ... and the close: a unit that ends the connection writes no `Path` (`woven::whole_one`), so where the server did not follow the packet that it closes on, the acts name an address that the close does not go to | open, `act_ok::window_left` |
| 4a | Each address that a `Lapsed` names has a challenge out (`master::out_at`) (`waited.rs`, `waited_run.rs`, `lapsed_run::lemma_whole_lapsed`, in `act_ok::life_had`). `act_ok::act_left` asks of a `Lapsed` the time waited only (`waited_enough`) | done |
| 4b | At every view, which paths are validated and which carry a QUIC packet, by the acts, in both directions (`proved::conn_proved`, `proved_unit::lemma_all_proved`: `proved_fed.rs`, `proved_step.rs` of a unit that feeds the connection, `proved_sent.rs` of a transmit). From it `path_back` of each `Path` after a `Lapsed`, and that no connection stays stranded (`went_back.rs`, `went_back_run::lemma_whole_back`, in `act_ok::life_had`) | done |
| 4 | `path_kept` of each `Path` after an `Opened`, and `lapse_ok`'s time | open |
| 5a | The burst limit of each datagram, of any number of addresses (`pathed_burst.rs`; `burst_run.rs` and the probes owed ask for one address no more) | done |
| 5 | Round trip, probe timeout, bytes in flight and window by address (`home_*.rs` have them of one) | open |

Where the acts stand: the path timer runs before recovery's in `on_timeout`, so `Lapsed` stands first in the unit's acts, and `Path` right after it if the connection moved. A timer's unit opens no packet (`placed::lemma_lapse_quiet`), so no `seen` of an `Opened`
is moved by it. A `Path` after a packet stands where it did (`pathed::followed`).

The answer to a challenge that was superseded validates nothing: the RFC lets a server give a validation up (§8.2.4), and `master::sure_answer` holds none to it (docs/rca/2026-12-27-answer-after-leaving.md).
