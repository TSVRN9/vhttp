# cl-replies: a response that is owed goes out

What this branch did for the row `moves-replies-due`: `moves::theorem_moves` (clause E6 over the lives) no longer requires `replies_due`. Its one premise about the lives is `lives_asleep`.

## What changed in the server

- A queued GOAWAY holds no response back: docs/rca/2026-12-26-goaway-holds-replies.md.
- Output of streams already reset leaves the queue before each flush: docs/rca/2026-12-26-dead-entries-hold-replies.md.

The limit on field sections, the refusals and every byte sent are as they were.

## How the premise is proved

At a clock read where the acts say that a response is owed and could go out, three things could stop the connection:

| What | Why it is not so | Where |
|---|---|---|
| Other output waits in the queue | an entry of a request stream waits only while bytes HTTP/3 wrote on it were not sent; then the acts are `clogged` | quic `h3s_live.rs`, `h3s_waits.rs`; shell `held_back.rs` |
| Our sending part of the stream was cut off | each reason for a reset is one for which the master asks no response | quic `h3s_cut_off.rs`; shell `not_cut.rs`, `away.rs` |
| Requests of lower streams go first | at most 100, each once | cl-soon: quic `h3s_once.rs`, shell `replies.rs` |

The reasons for a reset, and what they are in the acts:

| quic (`cut_why`) | master |
|---|---|
| the client sent STOP_SENDING or RESET_STREAM | `stopped_by`, `reset_by` |
| the bytes of the request are a stream error | `stream_error` |
| the limit has no room for any response (`tight`), or the response was refused for its size (`refused`) | `over_their_limit` |
| a GOAWAY of ours excludes the stream | `turns_away`: the GOAWAY was written after the stop, so the clock had been read (`away.rs`) |

For the refusals the glue keeps which response was refused (`refused`, ghost) and that it is the one the request is owed (`talked::all_refused_so`). A response that fits is never refused: the handler's are valid (`not_cut::lemma_answer_valid`).

`cut_why` is of an open connection. A connection that is closed owes no response; that is part of `lives_asleep`.

## What is left

- `lives_asleep` (rows `owes-lift`, `moves-lift`), the last premise of `theorem_moves` about the lives.
- `master::clogged` still excuses a response while a GOAWAY waits (`goaway_held`). The server does not need that any more; row `refusals-pending`.
- `stop_why`, the reasons for a STOP_SENDING of ours, said less than `reset_why`; closed by cl-actok (row `refusals-why`).

## In the assembly

`assembly::unproved` has no `replies_due` any more: `lemma_accounts` calls `theorem_moves` without it, so the master theorem of `turn`, `part`, `stop` and `run` stands on six premises (docs/master-theorem.md, "What is left").
