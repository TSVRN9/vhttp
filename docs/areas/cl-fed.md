# cl-fed: what TLS and HTTP/3 were given and gave, of the server's own lives

Clauses C1, C3, C4, A1, A3, E2 of `master::accounts`, and `h3_seen` of the acts. Builds on phase-cl-tlsens (C2).

## Decisions

- **The acts of a unit end with its reads.** HTTP/3's pump runs last in every call, on what the call's packets carried, so a read is
  never of a byte that a later act received. Between two reads of one unit no order is observable: each is of one stream.
- **`Read` says the new total of a stream, once a unit.** `read_ok` asks that each read adds a byte or the end.

- **A clause proved alone is stated once more in `master.rs`** and joins `accounts_proved`; `act_ok` keeps it, and a critic lemma shows that a life that is `life_ok` has it.
- **C4 is said for a configuration that sets no ID or token of its own** (`params_plain`). The IDs and the reset token are each connection's, so a caller's would be sent for every client. The server's own configuration sets none.
- **A FIN is sent only where something was said.** quic's `frame_from` had let a stream end at offset 0 with nothing written; the glue now keeps it out, and `frame_said` says it.

## Done

- **C1** (`crypto_given`): each call of TLS has the next CRYPTO bytes of its level, as the packets taken carried them. quictls's `may_follow` has no exception for 1-RTT any more: `arrived_ok` has that stream
  too, and `ran_ok` the count that the connection's read offset is.
- **C3** (`crypto_said`, spoken.rs): `ran_ok` says that TLS's record of what it sent is the messages of its answers, `transmit_step` that the datagrams logged carry that record (`v_tls_sent`).
- **C4** (`params_told`, sourced.rs), **A1** (`reads_heard`), **A3** (`replies_owed`, owed.rs). Critics: `critic/{spoken,sourced,owed,reads}.rs`; each refuses a frame, call or reply that is wrong.

- **`h3_seen` of the acts is HTTP/3's state** (shell `h3_run.rs`), at every view of a run, for every open connection and stream:
  `lemma_seen_run` (`seen_of`: `h3_read` of the acts is `h3s_read`; `req` and `uni` of `h3_seen` are the bytes h3 holds, `v_req_hist`
  and `v_uni_hist`), from the invariant `h3_told` (`lemma_h3_upto`), which also says that a request has a `Reply` act exactly if
  something was written on its stream. `lemma_reads_run`: every read of every life is one `read_ok` allows. Critic: `critic/reads.rs`.

`accounted_by` has `lemma_seen_run`'s claim at every view (`seen_told`), so the entry points ensure it.

## Left, exactly

- **Nothing left out (E2).** Proved at every wait of a connection that is open (`waited_lives::lives_rest`): docs/areas/cl-r8.md, which also says what is left (row `cl-fed-duties`).

- **The closing step.** Done, but for `Reply`: `closing_read.rs` and `exact::said_acts` give the step its `Read` acts (docs/areas/cl-closes.md). What was missing: `h3s_read` is said of open connections: the step that closes takes the streams, so what HTTP/3 read in that very
  step has no `Read` act, and a response written in it no `Reply` act, though it is in `l.out`. D1 and D2 judge a close by what was read
  up to it, so they need those reads; so does `answered` for such a response. Wanted from quic: that at a close `h3s.heard` of
  each stream is still the first bytes its frames carry, and an end only a FIN's. The acts can then be said by `heard`.
- **`h3_seen(..).goaways`** is not `v_goaways()` and is not claimed: it is the GOAWAYs in the bytes sent of stream 3, and h3's are all
  those written to it.
