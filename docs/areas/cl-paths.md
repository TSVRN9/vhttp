# cl-paths: a client that changes address

Goal: `master::act_ok` for lives of several addresses (rows mm-rec-paths, mm-path-act).

| Step | What | State |
|---|---|---|
| 1 | The statement: `Act::Lapsed`, `left_stranded`, `path_back`, `lapse_by` (MM-210, docs/rca/2026-12-26-path-left-by-the-clock.md); the whole lives have the act (`pathed::lapses`, `pathed::lapsed`) | done |
| 2 | `on_path` of the whole acts is the address of the active path (`road`), at every view of an open connection (`path_told::lemma_paths_named`; the slot always has an address for that path) | done, not yet in `accounts` |
| 3 | A datagram that is no probe goes on the active path only (`paths_sent`, `path_heard::on_active`), so each `Sent` of a life goes to `on_path` or only probes (`sent_on::lemma_whole_on`, in `act_ok::life_had`) | done |
| 3b | ... and the close, which need not go to `on_path`: `master::shut_since`, `waited_out` (docs/rca/2026-12-27-close-to-the-old-address.md). `shut_on::all_shut` carries, of each connection that is open no more, that one of the two holds or that it is on `on_path` still | done |
| 4a | Each address that a `Lapsed` names has a challenge out (`master::out_at`) (`waited.rs`, `waited_run.rs`, `lapsed_run::lemma_whole_lapsed`, in `act_ok::life_had`). `act_ok::act_left` asks of a `Lapsed` the time waited only (`waited_enough`) | done |
| 4b | At every view, which paths are validated and which carry a QUIC packet, by the acts, in both directions (`proved::conn_proved`, `proved_unit::lemma_all_proved`: `proved_fed.rs`, `proved_step.rs` of a unit that feeds the connection, `proved_sent.rs` of a transmit). From it `path_back` of each `Path` after a `Lapsed`, and that no connection stays stranded (`went_back.rs`, `went_back_run::lemma_whole_back`, in `act_ok::life_had`) | done |
| 4c | `path_kept` of each `Path` after an `Opened` that names the address the connection was at before the packet: no connection ID left for the new one (`no_id.rs`, from quic's `cid_hist::ids_home`), or found too small (`stayed.rs`); over the run `stayed_run::lemma_whole_stayed`, in `act_ok::life_had` | done |
| 4d | `path_kept` of a `Path` that names a third address: one packet comes from an address that cannot be used and has the active path's last ID retired | open |
| 4e | `lapse_ok`'s time (`lapsed_run::waited_enough`) | open |
| 5a | The burst limit of each datagram, of any number of addresses (`pathed_burst.rs`; `burst_run.rs` and the probes owed ask for one address no more) | done |
| 5b | No stream data goes again once its acknowledgment was taken in, wherever the client goes (`linked_run.rs`, `hushed.rs`, `pathed_burst::act_bursts`) | done |
| 5c | Every clause of loss recovery that is proved of one address, of any life up to the last datagram sent before the client's first move (`until_moved.rs`, `master::recovery_proved`; critics `critic/moved.rs`) | done |
| 5 | Round trip, probe timeout, bytes in flight and window by address, from the last datagram before the first move on (`home_*.rs` have them of one) | open |

Where the acts stand: the path timer runs before recovery's in `on_timeout`, so `Lapsed` stands first in the unit's acts, and `Path` right after it if the connection moved. A timer's unit opens no packet (`placed::lemma_lapse_quiet`), so no `seen` of an `Opened`
is moved by it. A `Path` after a packet stands where it did (`pathed::followed`).

The answer to a challenge that was superseded validates nothing: the RFC lets a server give a validation up (§8.2.4), and `master::sure_answer` holds none to it (docs/rca/2026-12-27-answer-after-leaving.md).

A server bug found on the way: a spare connection ID of the client's was marked used while the active path kept its own (docs/rca/2026-12-27-spare-id-marked-used.md). A clause that refused our server: `no_id_for` (docs/rca/2026-12-27-may-read-as-must.md).

§9.5 has one rule, `master::id_goes` in `cid_for`, and a close keeps to it as any packet does (`one_road::road_let` of every datagram); only the retirement of the ID is no matter to a close.

At the merge of phase-srv-int 8ca48573c: MM-210 mends three findings of cl-falsify (rows mm-return-given-up, mm-both-given-up, mm-close-from-new-path, closed).

Row mm-echo-fits (closed, cl-echofits): a path datagram may take of the records kept for probes, so it may follow a record given up for a probe in
the same transmit. It fits as its own step found the window (`ld_fits::lemma_fits_path`; `home_fits::lemma_fits_load` over the acts with recovery's
among them). A datagram with a PATH frame has one packet (`path_single`), so none of data comes with it.

A cap that is raised has its multiples written out as well: `share::share_at` had 64 and 8 times the old one, and dev.sh said "150%" of a lemma that was false.

## Not merged into phase-srv-int (cl-echofits)

Row mm-int-path: the conflicts, and the ruling on the two readings of where a connection is, and what a port onto phase-srv-int keeps.
