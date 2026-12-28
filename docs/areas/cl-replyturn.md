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
