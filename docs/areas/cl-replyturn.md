# cl-replyturn: a response in the turn that read the request's error

Row mm-reply-same-turn, closed. The cause: docs/rca/2026-12-28-reply-in-the-turn.md.

## Statement, what reads differently
- `act_ok`, `Reply`: `may_reply` for `!error_known`: also `unspoilt` of the acts before it. Stricter.
- `replied_first`: `may_reply` for `!error_known`, so `owes_reset` asks a RESET_STREAM in more histories. Stricter.
- `says_owed`, `Reply` (proved of our lives): `unspoilt` more.
- `h3s_ensures_send_response`, `pump_tp_kept`: a response with no event unread reads nothing more. More.
- `went_on`, `conn_on`: `answers_whole`. More.

## Premises added, each met by its callers
`quictls::talked::lemma_whole_respond` (`h3_on(old)`, `h3s_held_ok`, `h3s_next_req`), `owed::lemma_reply_owed` (`answers_whole`, nothing written where no `Reply` was),
`critic::get::opens::lemma_let_act` (`may_reply` for `!error_known`), and `critic::get::run::http_good`: the request is read to its end with no error (was: no connection error).

## Left at 2026-12-28, after the hand-over (WIP)
- Whole `shell` on the handed-over sources (06c117c28), seed 0: 6647 verified, 0 errors. Dearest: `critic::hello::lemma_hello_accounts`, 7,350,707 (under the 8,000,000 cap, over 7,000,000).
- Not run on the handed-over commit: whole `quic` and `quictls`, five seeds, `cargo test`, `ct-check`.
- Premise `errors_answered`: narrowed to datagrams that did not end the connection, not removed. Open corners:
  - gate-walk-errors: a fault of the server (only the last packet in error of a datagram is judged); a fix is in progress.
  - e4-gen-tried: `tries_gen` asks more than RFC 9001 §6.4; a narrowing is in progress. It needs too the key phase's retention and `mm-rec-acts`.
  - e4-end-wide: needs a quictls ensures, that a call which closed the connection logged each packet in error as refused unless something in front of it closed it.
  - gate-first-num and the offsets in `Opened` (turned away out of order): not started.
- **The branch tip is WIP and not for merge**: take 06c117c28. Above it: the start of the gate-walk-errors fix in `quic` with a test that fails until it is whole, and the narrowing of
  `tries_gen` (e4-gen-tried), not verified whole.
- Now at the tip (gate-walk-errors): the server fix at runtime, with its test passing; `quic`'s `pipeline`, `h3s_rx` and `h3s_glue` do not verify. Left: `SpecRx` carries every error, callers
  pay for `judge_error`, the walk bounds `earlier`, and `Rx::earlier` is not counted against the memory budget. See the row in docs/carryovers.tsv.
