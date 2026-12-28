# cl-acts2: one tree of the acts branches

Merged on origin/phase-srv-int: phase-cl-close-acts (with phase-cl-acts-lives), phase-cl-acts-paths, phase-cl-actok at b1f7b435c. phase-cl-e4ends3 at a20704a3b was in
phase-srv-int already. `acts-lives` asks both `still_up` (in `act_ok`) and `refused_live` (of every life).

## Where two branches disagreed

| What | Taken | Why |
|---|---|---|
| mm-evict-owed | cl-actok's proof (`probe_owed`, `probe_at`) | cl-recacts3's `shell` half is removed; its `quic` half stays (`ld_polled` gives up only before the poll sends any, `lemma_first_evicts`) |
| `ld_roomed` | renamed `ld_unloaded` | two branches used the name for two things |
| close_gated_b, restale_cids, walk_stale/rewrite_stale | folded into shut_gated_b, settle_ids, rewrite_ids/rewrite_walk | one function for each; acts-paths' `rx_quiet_any` went into them, so `settle_ids` ensures it (the path may move when an ID is retired, RFC 9000 §9) |
| `Duty::Done` under `lifted` | `tracked < MAX_RECORDS` (phase-srv-int), not `< N_DATA` | the stronger of the two |
| `lifted` | `d is Retire` restored | docs/rca/2026-12-28-merge-dropped-retire.md |
| `life_ok` | now also asks `refused_live` | phase-srv-int proved "`act_ok` asks no less than `refused_live`" (`critic::refused`); acts-lives' `still_up` asks less. `accounts` asked both of every life already, so the theorem says the same |
| `ld_fits`, `home_fits` | a datagram with HANDSHAKE_DONE is left with a path datagram in what is not said of the window (`window_left`, `takes_reserve`) | since lift2 the server takes of the probes' records for HANDSHAKE_DONE (`cc_gated`, RFC 9001 §4.1.2), so it may follow, in one transmit, a poll that made room. The proof of cl-close-acts assumed no datagram but a path one could. The premise is wider than on that branch by those datagrams, and narrower than on phase-srv-int, which assumed the clause whole. The burst limit is proved of them. cl-quits-window (2026-12-28): the window is proved of them too, but at the last time the life sends (`no_later_send`): row mm-path-window says what is left |

## Left

mm-reset-through, mm-path-room, mm-persist-all, mm-path-window (patches in docs/areas/cl-close-acts-wip/), then cl-actok's rest (MM-203, MM-198 second half,
mm-resent-acked). `assembly::unproved` still has `acts_left`.
