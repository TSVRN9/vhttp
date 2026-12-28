# cl-duvetjoin: the RFC text's MUSTs (cl-duvetquic) on integration

phase-cl-duvetquic (ce9a70c8b) joined with integration as of phase-cl-processed (168beb4d0), then with its landing (c9b45f0cb) and cl-lift's (60835606e). Integration is the later side: where both say a
thing, its statement stands and the citation points there. docs/areas/cl-duvetquic.md keeps the audit's own notes.

The merge commit itself takes integration's code whole, with duvetquic's notes and RCAs. Each clause marked "carry" then comes in by a commit of
its own that verifies; "to do" in the last column until it has. (Integration has restructured most fns duvetquic edits, so resolving them in the
merge would have given one commit that does not build until the end.)

## Each clause of cl-duvetquic

| Clause | Decision | Why, and where it is now |
|---|---|---|
| `dgram_fx` (`frame_fx.rs`: what each received frame does) | dropped | `packet_runs` is integration's one run over a datagram's packets, bound to the log by `conn_took_logged`; a second `exists` chain over the same packets could be of other states. What it alone said goes into `frame_moves`: the three rows below |
| - STOP_SENDING resets the stream with its code (§3.5) | carried | `streams_move` (`streams::stop_resets`), now also for a STOP_SENDING that opens its stream; critic `lemma_stop_ignored_rejects` |
| - the sequence numbers a Retire Prior To passes are queued (§19.15) | carried | `new_cid_moves`; critic `lemma_retire_left_out_rejects` |
| - the client's CONNECTION_CLOSE leaves the connection Draining (§10.2.2) | carried | `frame_ends`/`packet_stops`: a CONNECTION_CLOSE that ends the connection drains it, a NEW_CONNECTION_ID closes it; critic `lemma_datagram_close_undrained_rejects` |
| - challenge echoed, path validated by its response only (§8.2.2, §8.2.3) | integration's | `paths_heard`, `validated_by` (`path_heard.rs`, `path_run.rs`) |
| `conn_chals_by`, `Paths::drawn_spec` (challenge data drawn, §8.2.1) | integration's | `conn_chals_drawn`, `n9_from`: also which slice of the draw |
| `conn_spin_by` (spin bit, §17.4) | carried | a conjunct of `n9_from` (kept by `n9_marks`), of `conn_step_on_datagram` and `conn_step_on_handshake_complete`; the timer and the poll keep the bit (their frames); each 1-RTT packet carries it (`v_dcid_unshared`) |
| `sends_bounded` (§8.1 over the log) | integration's | the paths' histories: `path_ran`, `paths_sent` |
| `pns_once` (§12.3 over the log) | integration's | `pns_ok` in `conn_inv` |
| `grants.rs`, `wf_grants`, `conn_credit_kept` (limits are the folds of the credit frames) | carried | `api_spec/grants.rs`, `Streams::lemma_send_limits`. No clause of its own on each op: the credit received and the bytes sent stand in `judges_kept` and `credits_sent`, which every op states already (`grants_kept`), move by `streams_move`, and are tied to the logs by `streams_tied`; critic `lemma_credit_lost_rejects` |
| `sent_within`, `credit_ok` (§4.1, §4.6 over the run, when each datagram was sent) | carried | `api_spec/credit.rs`: `credit_ok` in `conn_tied`, so in `conn_inv` of every connection; in place of `sent_within`, `streams_tied` says that each STREAM and RESET_STREAM frame of the log is counted (`ends_counted`); critics `lemma_past_credit_rejects`, `lemma_early_send_rejects`, `lemma_stream_past_credit_rejects` |
| `resets_exact`, `same_code`, `sent_up_to` (§3.3, §4.5, §13.3, §19.4) | integration's | `h3s_resets::resets_ok`: `resets_final`, `resets_held`, `resets_sized`, `tops_held` over the log |
| `unblocked` (§19.13) | dropped | no MUST stands behind it, and `frame_written` refuses STREAM_DATA_BLOCKED outright |
| `acks_known`, `acks_after`, `conn_got_in` (§13.1, §13.2.5, §5.1.2, §19.16) | carried | `api_spec/acks.rs`: `conn_acks_told`, a clause of `poll_transmit`'s step, over the packets logged: an ACK names only processed packets, with the time since the largest came on the connection's clock, and a retirement is of an ID the client gave or told us to retire. What was received is tied to the log by `got_tied` in `conn_tied`, from `packet_runs`; critics `lemma_ack_unprocessed_rejects`, `lemma_ack_delay_rejects`, `lemma_retire_untold_rejects` |
| `acks_told` (§13.2.1) | carried | a conjunct of `transmit_ok` (`v_transmit_ok`), so of `poll_transmit`'s step; critics `lemma_poll_forgets_ack_rejects`, `lemma_poll_lone_ack_rejects`. The landing added that a lone ACK leaves none allowed. That an ack-eliciting packet makes the debt is in the step since cl-owes, and over the run since cl-owes2 (`acks_tied`) |
| `within_limits` (§4.1), a clause of the poll | dropped | `credit_ok` says it of every datagram of the log |
| first DCID (§7.2) | carried | `v_dcid_unshared`: an Initial or Handshake packet goes to the client's first Source Connection ID. Its own source ID is integration's `packet_drawn` |
| `solicited` (RFC 8446 §4.2) | integration's | `theorem_run_rfc8446` |
| TLS's transport parameters at accept | integration's | `lemma_out_wf`, `QuicServerApi::lemma_wf` |
| the wildcard address refused at boot | integration's | the source address is the path's (`route::Addr::local`) |
| `closes.rs`, `closing*.rs`, `ended.rs` | integration's | older copies of cl-closes; cl-closejoin's landing stands |
| Token quotes (§8.1.1, §8.1.4) | carried | at `retry_token`, `token_check` (quic p10a.rs) and `initial_ok` (shell theorem.rs), whose definitions integration had |
| TLS quotes moved to the statement that says them | integration's | every sentence duvetquic quotes in crates/tls is quoted on integration, at its own statements |
| `dry.rs` (when the server sleeps, every connection was polled dry) | integration's | `flushed` (shell/flushed.rs), at every view between turns and pinned to a step of the run |
| `master/tie.rs` (25 lemmas from quic's logs to clauses of `packet_allowed`, `frame_ok`) | dropped | nothing called it. What it read off quic is now in `conn_inv` or a step (`credit_ok`, `conn_acks_told`, `pns_ok`, `path_life`); the lift to the shell's lives is cl-live's (docs/master-theorem.md B3, B6, B9, B10), and the file is a start for it: ce9a70c8b:crates/shell/src/master/tie.rs |

## Bug fixes of duvetquic

| Fix | State | RCA |
|---|---|---|
| The peer's ACK Delay decoded with its ack_delay_exponent (RFC 9000 §19.3) | integration has the code (`v_peer_ack_tp_spec`) and its test | 2026-12-22-ack-delay-exponent.md, brought by the merge |
| Boot refuses to run without the DF bit (§14) | integration has it (`Server::boot`, `Ev::DfRequested { ok: true }`) | 2026-12-22-boot-without-df.md, written here; row `dq-df` |
| A path validated below 1200 bytes is probed again (§8.2.1) | `Connection::after_one_rtt` (conn/cids.rs), `Paths::mtu_due`; test `third_path_gets_its_1200_byte_probe`. The gate is `chal_used < 2`, not 4: integration keeps two draws for `ask_moved` | 2026-12-22-second-probe.md |

## Rulings

- `dq-migrate-zero-cid`: `cid_reuse_ok` is not weakened; the row stays open unless it is restated with §5.1.1's sentence. Restated so on 2026-12-27 (docs/rca/2026-12-27-empty-id-not-followed.md).
- No `allowed_*err` is widened.
