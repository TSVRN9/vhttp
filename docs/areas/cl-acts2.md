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

## Merged with phase-srv-int 24f43e318

Both had moved the same functions. `rewrite_ids`/`rewrite_walk` stay split, with phase-srv-int's spin fix (no redraw); `units_g/dgram.rs` is theirs. What the merge changed in proofs:

- `frame_ok` gained reasons for RESET_STREAM there, which `act_ok::frame_left` (in `acts_left`) left too. Both are proved since: no H3_REQUEST_REJECTED after
  a reply (`resets_unreplied`), and a code read in the request is one to give up the answer (`h3s_whyread::gives_up`, `aborted::answer_given_up`).
- RFC 9000 §3.5 lets us choose the code of the RESET_STREAM that answers a STOP_SENDING. phase-srv-int answers H3_REQUEST_REJECTED with
  H3_REQUEST_CANCELLED, so `h3s_whyread::heard_reason` and `aborted::abort_let` now say the echoed code (`stop_echoed`, `echoes_stop`).
- `rec_room_for` (no new packet while a probe is owed) made `road_early::lemma_early_crypto_gone` ask that probes are sent out; `home_crypto` has it from the run.

## Merged with phase-srv-int bc339165f

- `qsg/logrx.rs`: phase-srv-int added the walk's offsets (`placed_told`) to the lemmas one of our branches had split. The split is kept; `lemma_rx_bad` goes
  through their `lemma_cut_refused`.
- `rec_room_for` (no new packet while a probe is owed) and `lemma_early_crypto_gone` together need the Initial space to have a packet number left. No server
  change: the poll closes a connection one of whose spaces cannot number a packet, so a drained open one has numbers in both (`settled::hs_numbers_left`, in
  `owes_none` and `home_road::slot_waits`). For that the step spec of `poll_transmit` now also says that a send opens no space anew
  (`crypto_log::spaces_unrevived`).

## Left

Handed on: mm-reset-through and mm-resent-acked (resent), mm-rec-paths (recpaths), mm-path-act and mm-path-room (pathact), mm-quits-settled and mm-path-window
(quits), mm-persist-all (rec2). Saved patches are in docs/areas/cl-close-acts-wip/. `assembly::unproved` still has `acts_left`.

## Batch 8

phase-srv-int d07faac3b, then quits 586b5a44b, gone 823f0e264, recpaths bf845598b, persist 96d1111d1, on 07aa678ea.

## Batch 11

Merged on phase-cl-premises9 c8112a5b2 and phase-srv-int 5a3fa5aa2 (batch 10): resent 401608ff7, lostq 08c5278f4, goneids, quits 22ac46df9 and c73bd925e, close-resets
344a3b80b, goneshut 0aa4e402a, recpaths 6ef56f54d. Not in it: cl-pathact and cl-goneids' later Readys (ebb36a32c, 5e3bafdb1).

The merged tree needed (statements unchanged except where said):

- quictls: the step lemmas cover a counted record (`cids::lemma_issues_count`); `lemma_went_count` reveals `renewed`.
- shell: a dropped datagram is only said not to be `Existing` (`amps_named`): since reset-token-addr it may end in another address's token, which `unit_ok` takes.
- shell: the woven ending transmit sends nothing twice (`linked_all::lemma_hushed_ended`).
- shell: proofs over the cap after the merges, split or rid of the one `hide` that cost: `born_shut::lemma_was_born`, `answers`, `amps_named`, `replies::lemma_work_nearer`,
  `gone_pn::lemma_dry`, `UnitsG::lemma_drain_end`, `server::work_rest`, `server::first_sent`.

Then phase-srv-int e1526eb95 (errors_answered proved, lostq finished). Where it and this batch disagreed:

- `server.rs`, `units_g/transmit.rs`: the same splits made twice; phase-srv-int's taken.
- The server's second turn: `again` keeps this batch's `slot_due` (stronger than "a slot was touched"), and `fair::work_end` keeps `slot_due || drain_ok`.
- `unit_turn` keeps `queue_counted` (cl-resent); lostq's `none_waiting` gives it (`server::lemma_drained_counted`).
- `api_spec/conn_record_step.rs` was phase-srv-int's `conn_record.rs` under another name: removed.

Premises of `assembly::unproved` now: `acts_left`, `lives_asleep_rest`, `resets_answered`.

Run on the merged tree: quic, quictls, h3, shell whole (seed 0), cargo test (1129), ct-check, the cheap gates. Not run: seeds 1-4 on the merged tree, mutants,
acceptance, duvet. Seeds 1-4 passed on the modules split for the cap before the merge.

Do not merge claude/http3-assembly-acts-verification-m2xxxe up to 7ddcaed63 (docs/rca/2026-12-29-merge-kept-history-not-changes.md).
