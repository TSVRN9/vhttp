# cl-causes: every close has its RFC cause (D1, D2)

Branch `phase-cl-causes`. The clauses are `master::closes_known` and `master::errors_end`.

| Row | State | Where |
|---|---|---|
| mm-close-hsdone | done | quic `h3s_start_ok`: the start gate closes with 1-RTT live. quictls `qs_credit::app_done`, in the glue's invariant `qsg_done_ok`: an application close with 1-RTT live is of a connection whose TLS was complete; `few_told` says it of the log. shell `lemma_few_judged` |
| mm-close-refused | done | quictls `closed_for`: HTTP/3's errors close only once it started; shell `closed_h3::app_so`: our control stream then holds something, and the life has it (`grounds::grounded`, `out_in`) |
| mm-close-goaway | done | quictls `qsg_inv`: `h3_on`, HTTP/3 has started on an open connection whose handshake is complete, said by `qs_end_step`. shell `part_step`: a connection is ended after it was told; `closed_h3::parted_with`. `app_may` gained `last_used`: once the last request stream there can be was read, no GOAWAY can name the next (quic `h3s_rxall::lemma_highest_read`), and `lemma_goaway_always_rejects` has the history |
| mm-end-reset | done | quic `streams/took.rs` (`cut_off`, `stop_asked`), `h3s_fine`: an open connection with no event waiting took no RESET_STREAM that cut a critical stream off and no STOP_SENDING for stream 3. quictls `h3_on`: after every call of the server no event waits once HTTP/3 has started; `plain_early`: before, no such frame can come. shell `uncut.rs`, carried by `quiet`. The clause changed first (MM-148, `critical_ends`) |
| mm-close-early | done | cl-r9's `key_early.rs` has the cause of every KEY_UPDATE_ERROR close; `may_close` says that cause itself now (MM-152), and `blind_early.rs` carries it to the lives with recovery's acts |
