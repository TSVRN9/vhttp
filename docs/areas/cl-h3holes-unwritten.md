# h3holes-rejected-unwritten: state of the work

Nothing proved yet, no source changed (so no patch file beside this note). What follows is a plan from reading, not checked by Verus.

**Reading so far.** No path found where the server resets a written stream with H3_REQUEST_REJECTED on its own account; not a proof.
`quic::h3s_why::reset_why` reads only events, GOAWAYs, `tight` and `refused`, never `emitted`. It cannot be derived from today's invariants at rest:
`tight` may become true (the client's SETTINGS arrive) after h3 wrote its own 431, so the order of write and reset has to be carried.

**Plan.**
1. A new opaque invariant beside `h3s_quits::quits_ok` in `H3ServerG::ans_at` (h3s_glue.rs), for each `x % 4 == 0`: if `s.reset_ours(x)`, `s.reset_code(x) ==
   Some(H3_REQUEST_REJECTED)` and no GOAWAY excluded `x`, then `em(x).len() == 0`, and while h3 is open it can write no more there (`h.v_req_known(x) ==>
   !send_open`; untracked and fed gives `ans_done` from `ans_one`). It cannot sit in `wf_at`: `emitted` moves inside `apply_one`.
2. Steps, along the call sites of `lemma_quits_*`: connection ops (`lemma_quits_keep`; needs `codes_kept` and no new `reset_ours`, which `ans_kept`/`sent_kept` do
   not say today, so extend `sent_kept`); poll, release, accept, clear; h3 calls `lemma_quits_data/reset/stop/skip/frame/send/response/cancel`
   (h3s_pump.rs from 1996, h3s_send.rs from 768, h3s_drive.rs 283 and 533, h3s_drain.rs 101); a GOAWAY only excludes more.
3. The one creating step is `on_stream_data`'s ResetStream(REJECTED): show its outputs write nothing on `id` and `em(id)` was empty before.
   `h3s_ans::ans_one` gives the second from `send_open && !resp_open`; the case of a stream with `resp_open` (trailers, `rfc_too_large`) must be shown not to give REJECTED.
4. Export it in `h3_server_api::h3s_held_ok` through `H3ServerG::lemma_wf`; then in h3s_whyrun.rs strengthen `resets_reasoned`: a RESET_STREAM with H3_REQUEST_REJECTED,
   no STOP_SENDING with that code taken and no GOAWAY excluding it, has `v.v_emitted(stream_id).len() == 0`. `lemma_run_why` proves it; shell/src/reads.rs consumes it as is.
5. A `_rejects` lemma: the old clause took a state with bytes emitted, the new one refuses it. Then close the row, and name it in the RCA.

Not touched: the STOP_SENDING echo (row rt4-rejected-echo).
