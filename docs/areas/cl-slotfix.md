# The address slots of a connection are its paths (cl-slotfix)

Out of phase-srv-int with phase-cl-quicens2 (874e34ac4) merged. The bug, why it was possible and what else a call keeps: docs/rca/2026-12-24-slot-before-open.md.
Row cl-slot-unopened closed, rows cl-stash-cleared (closed since, by cl-r9) and cl-path-opened opened.

## What holds

| Where | Statement |
|---|---|
| quic, `conn_paths_within`, `Connection::paths_within` | a datagram adds at most its own path and takes none away; `H3ServerApi::has_path` reads the set |
| quictls, `stash_after`, `stash_on_path` | the datagram kept for its 1-RTT keys came on a path of the connection's, so `qs_paths == conn_paths` (`receive` keeps this of the state before, since it can leave the datagram kept before it); `QuicServerApi::has_path` |
| shell, `slot_paths::slot_on_paths` | a slot's addresses are exactly the connection's paths: `addrs.dom() == conn_paths(..)` |
| shell, `theorem::path_of` | a datagram's address is held after it iff the connection then has its path |
| shell, **`slot_paths::lemma_slots_on_paths(h, cfg, run, units, k)`** | `slots_on_paths(run[k])` at every view of a run: `slot_on_paths` of every slot, and no two addresses the same. Requires `run_ok` and the index alone. A conjunct of `taken::datagrams_ok`, so of `host::served` |

## For cl-quicens3 (`received_ok`, `no_room` to `takes_from`)

Use `slot_paths::lemma_slots_on_paths`. In a view where it holds, a connection with no room for `from` (`paths_full`) has all of the `MAX_PATHS` ids in `conn_paths`, at `MAX_PATHS`
different addresses, none of them `from`: reveal `slots_on_paths` and read `path_of`.

What it does not say, and `takes_from` needs: that each of these addresses is one the connection *opened* a packet from (`progress::addrs`, over `Act::Opened`). The way there:
- a path is new in quic only in `admit_count`, called for a packet that passed the gate (`on_counted_b`; `conn_frames_judged` leaves the view as it was for a dropped one), and that packet is then in the log of what was received;
- the first path is the first Initial's, whose act is `Opened` with the address of its datagram;
- so by induction over the run each held address is the peer of some `Opened` act's datagram. `path_of` gives the step: the only address a unit adds is `from`, and only if the path is new.
What quic's step already refuses: an open connection that takes a path for a datagram no packet of which opened (`critic::lemma_unopened_path_rejects`, from `gate_kept` in
`conn_frames_judged`). The missing piece is the positive one: a path that is new after `on_datagram` means a packet of this datagram was logged, in every phase, and that lifted
over the run. Row cl-path-opened, closed since (shell `opened_from.rs`).

## For the merge

`quic::H3ServerG::around` ran out on seed 4 once a method was added to its file, so its proof is two lemmas now (`lemma_around_conn`, `lemma_around_tied`). tools/exec-uncalled.txt lost the line of
`ConnApi::path_state`, which `has_path` calls; the MAX_UNCALLED of tools/exec_callers.py is now 13, the lines it has.
