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

## Checked
One Verus run per crate and seed, seeds 0-4: `quic` `api_spec::{crypto_log, crypt_kept, road_early, conn_crypt}`,
`conn::{tx_record, tx_commit, api_lemmas, tls, tx_collect, crypto_out, cid_log, accept, half_rtt}`, `conn`, `api::conn`; `shell`
`home_crypto`, `uses_hs`, `uses_rest`, `resting`, `rest_held`, `home_first`, `assembly`. All verified. The dearest is
`api::conn::sat_ConnApi_open`, 7.75M on seed 0, the same on the parent. `cargo test -p shell -p quic`; textgate, proof-callers,
stub-gate, duvet, comment gate. check-quotes names 19 quotes, none in a file changed here. No whole-crate run.
