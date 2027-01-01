# cl-asleep29: the master theorem's premise `lives_asleep_rest`

From `phase-srv-int` (1b8c0bdb4), which holds `phase-cl-asleep28`. No change to master, no premise added, no server fault found.
The duties other than `Wake` and `Close` of an open connection that no named case covered.

## Out: the Initial level's CRYPTO data of the server's first flight (`uses_hs::first_flight`)
Every connection has it: the ServerHello, before the client's first Handshake packet. `lifted` and so `rested_duty`, `sent_duty`,
`again_duty` say nothing of `Crypto(Initial, _)`. At a clock read, of a client at one address with room left by what came from it,
where TLS wrote its Handshake flight too: a byte the server sent, or any while none is in flight, or while nothing can hold it
back (`home_crypto::crypto_now`), is not owed, queued or not.

What it took. `quic`: `crypto_below` (no CRYPTO frame sent goes past what its context counts as sent) and `ctx_sound` are now of
the Initial context too; `crypt_kept` speaks of either handshake level; `road_early::lemma_early_crypto_gone` of the Initial space
too (asking a Handshake number left, as a Handshake probe owed goes first). `shell`: `home_crypto`'s lemmas take the level, and
loss recovery's queue is empty at a clock read (`settled::clocked_ok`).

Left of the first flight: a byte never sent while another packet of the Initial space's CRYPTO data is in flight and fewer than
`FLOOR` bytes are unsent (as the Handshake level's `under_way` and `early` leave it).

## Out: stream bytes of a connection queued only for held requests (`uses_rest::held_duty`)
A server whose application answers later keeps its connection in the backlog for the request alone (`h3s_req_due`). Where no input
waits (`!v_has_backlog_spec`) and no stream's send queue has room for output the glue holds (`!h3s_flush_due`), HTTP/3 read all that
came (`home_streams::fed`), so no byte of a stream, sent before or never, and no end, is owed at a clock read of a client that had
not moved (`rest_credit::lemma_stream_done`). Before, only a connection out of the backlog had this (`rested_duty`).

## Open: the premise is false of a response of more than `B_PUMP` bytes
`flush` moves at most 8,192 bytes of the glue's queue to the connection a call, so after a longer response the connection is queued
with `h3s_flush_due`, and the shell reads its clock before the next step. There the rest is owed (`master`'s `Duty::Stream`: the
window and the client's credit have room, and no clause of `held_up` holds), and `moves::keeps` lets the backlog keep only `uses`.
So `lives_asleep` does not hold of such a run, and the theorem says nothing of it. The server is lawful: it sends the rest in the
next steps with no datagram from the client. Shown by `queued_bytes_owed_between_steps` (crates/quic/tests/h3_server_g.rs).
The master statement needs no change for this: `master::moves` already lets `Duty::Stream` wait while bytes of it keep going out.
What has to change is the proof's premise, `moves::keeps`, and only with this proved (docs/rca/2027-01-01-premise-of-a-read-between-two-steps.md):

- done: one `flush` hands something on if one of its first `F_CALLS` = 16 writes can go (`pq_left` falls), and `pq_rr_flush` moves
  the others 16 places forward;
- not done: that a write that can go stays able to across flushes that moved nothing, so a queue of at most `H3S_PENDING_CAP` = 104
  moves within 7 steps; that every pump turn of a queued connection flushes; that the turn sends what it handed on (`sent_owed`);
- a bound to meet: `moves` allows 1,024 turns with nothing sent, some 3 pumps of one connection. Seven flushes do not fit. Either
  an invariant that fewer than 48 queued writes cannot go, or `flush` passing over them without spending a write.

## Repaired: two witnesses of `conn_inv` that `b2dbcf129` broke
`ctx_sound` of the Initial context too made `api_spec::conn_vocab::sat` fail (157 verified on the base, 2 errors after). It was
not among the modules checked then, so `Ready: b2dbcf129` and `Ready: 4a9a37512` were wrong about it. The witnesses now say that
TLS's Handshake bytes are the context's.

## Checked
One Verus run per crate and seed, seeds 0-4: `quic` `api_spec::{crypto_log, crypt_kept, road_early, conn_crypt}`,
`conn::{tx_record, tx_commit, api_lemmas, tls, tx_collect, crypto_out, cid_log, accept, half_rtt}`, `conn`, `api::conn`; `shell`
`home_crypto`, `uses_hs`, `uses_rest`, `resting`, `rest_held`, `home_first`, `assembly`. All verified. The dearest is
`api::conn::sat_ConnApi_open`, 7.75M on seed 0, the same on the parent. `cargo test -p shell -p quic`; textgate, proof-callers,
stub-gate, duvet, comment gate. check-quotes names 19 quotes, none in a file changed here. No whole-crate run.
For `held_duty`: seeds 0-4 of `shell` `rest_credit`, `uses_rest`, `uses_hs`, `uses_held`, `uses_close`, `assembly`, and seed 0 of
`resting`, `rest_held`, `home_first`; none over 8M.
