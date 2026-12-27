# cl-r8: every request that is here is answered (E2)

Brief R8 of docs/areas/cl-mplan.md: at a wait, no `Reply`, `Read`, `Fin`, `Tls` or `Crypto` duty of `master::progress` is open. This
file says what is proved, what is not, and where the clause asks more than the RFCs do (for brief W: a ruling, nothing was edited).

## Proved, at every wait of every run (`story::accounted_by`)

A wait is an `Ev::Clock` of the history with `slept`. All of it is of connections that were `Open` when the wait began.

| Duty | Statement | Where |
|---|---|---|
| `Tls`, `Fin` | not owed, exactly as `asleep_ok` has it | `lives_rest` (waited_lives.rs), `used_told` (used.rs) |
| `Read` | not owed, unless the stream's end was read (finding 1) | the same |
| `Reply` | what `owed_reply` gives is `answered`; or the stream is `cut_off`: the client stopped it, or our reset has a reason in `quic::h3s_why::reset_why`; or `pending` is not empty, so earlier output waits | `lives_rest`, `replies_told` (no_reply_lost.rs) |
| `Crypto` | the half that is TLS's: the CRYPTO stream of each live level holds all of `tls_messages` | `lives_rest`, `queued_told` (used.rs) |

`lives_rest` says it of the final lives `ls`, of `h.take(at)` and of the acts `until_tick(ls[j], at)`: the terms of `life_ok`. The other
three say it of the life as it was at that view. `critic/left.rs` refuses, for each, a run in which something was left.

Below the shell: `quictls::rested::all_used` and `qs_ate` (TLS and HTTP/3 have all that came), `quictls` `all_queued` (in `qs_inv`),
`quic::h3s_quits` (in `h3s_held_ok`: a stream on which something was heard and nothing written can still be answered, asks for
nothing, or was reset), `h3::h3_silent`.

## Not proved

1. **That a connection which is not `Open` is `ending` or has `no_path` by its acts.** Until then the hypothesis `Open` stays in
   `lives_rest`, which is why it is beside `accounts_proved` and not in it. Row `owes-lift` (2).
2. **`may_go` of the acts** for `Crypto`: with `queued_told`, `settled::owes_none` says that no byte of TLS's messages that may go
   waits, in the connection's own terms. Row `owes-lift` (1).
3. **The exceptions of `Reply` in the clause's words.** `cut_off` is of the connection's state, not yet `stream_stopped`,
   `over_their_limit` or `turned_away` of the acts; `pending` not empty is not yet `clogged`. Findings 2 to 5 say where they differ.

## Findings for brief W

Each is a history that our server can have, and which the clause as it stands refuses or may refuse. None is a bug of the server. The
histories are argued from the code, not proved as critic lemmas. (Ruled on phase-cl-refusals, all five: docs/areas/cl-refusals.md.)

1. **`Duty::Read(id, n)` is owed on a stream that is over.** The client sends a request of 10 bytes with FIN; it is read; the response is
   sent and acknowledged, and the stream is removed. Then comes STREAM id, offset 10, 5 bytes. quic drops it (`streams::rx_outcome`:
   a removed stream is `Ok`). RFC 9000 §4.5 asks for FINAL_SIZE_ERROR and adds that "Generating these errors is not mandatory", since an
   endpoint need not keep state for closed streams. `bytes_in` is now 15 and `h3_read` 10, so at the next wait `Read(id, 10)` is owed for
   ever. Wanted: `&& !h3_read(a, id).1` in the duty, as `Fin` has it. (Fixed: MM-151.)
2. **A stream our side reset, whose RESET_STREAM waits for the window.** `stream_stopped` looks at the frames sent, so `Reply(id)` is owed
   while the reset waits, though the congestion window or the amplification limit holds it back. (`Duty::Reset` owes the frame, with
   `may_go`.)
3. **`turned_away` counts the GOAWAYs in the bytes sent**, HTTP/3 goes by those it wrote. A request turned away under a GOAWAY that waits
   to be sent is owed a reply until it is.
4. **`clogged` asks for a response with bytes unsent**; `pending` may hold bytes of the control stream alone (SETTINGS, a GOAWAY, for
   lack of the client's credit), and HTTP/3 then answers no request. (Not credit: a write needs none. Memory for what we send, and so a
   GOAWAY alone: docs/areas/cl-refusals.md.)
5. **H3_REQUEST_CANCELLED** (a request that HTTP/3 gives up for its own limits) against `over_their_limit`, which knows the client's
   field section limit: whether every `reset_why` of a complete request is one of the clause's exceptions is not shown.
