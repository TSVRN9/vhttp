# What the statement let a server do with its room (MM-164 to MM-166, cl-redteam, 2026-12-26)

Found by asking of each excuse and each bound in `master.rs` what a bad server, or a bad client, gets past it.

- **Defect**
  1. MM-164. `client_met` excused a server that refused a client while 64 handshakes were in progress, or 102 connections there, whoever they were with. Someone who sends 64 Initial packets
     from made-up source addresses fills that. A server that never sends a Retry met the statement while it was shut to everyone else.
  2. MM-165. `params_ok` allowed any idle timeout, none at all among them (`max_idle_timeout` of 0, RFC 9000 §18.2). A client that says nothing more then keeps its place for good.
  3. MM-166. `mem_bounded` limits the connections whose bytes are counted by `MAX_CONNS` and by nothing else, so a server could go on holding the bytes of connections that had ended.
- **Escape**: our server does none of the three (Retry from 8 unproven handshakes on, `share::share_ok`; 30 seconds; a slot freed with its life), and each was proved or plain below the statement. The critics had asked
  what our server could do wrong, not what another server that meets the text could.
- **Class**: C6. An excuse or a bound that names a number and not whose it is.
- **Fix**: `crowded` counts all but `retry_hs_at()` (8) of the connections in the way only if they are `shown`: a token of ours came with their first datagram, or TLS with them went to its end, which takes packets that
  only the holder of the address read. `params_ok` has `0 < max_idle_timeout <= idle_most()`, ten minutes. `held_for`, a conjunct of `master`: the connections counted are no more than the lives not over.
- **Proof**: `crowd.rs` (an induction: a slot in a handshake that is not `unproven` leads a life that a valid token began), `begun::lemma_crowded_met`, `blind_recv::lemma_twin_crowded`; `held.rs`, ensured by `Server::one_run`.
  In quictls the fact that 1-RTT keys live after TLS completed was said of an open connection only; `qs_complete_ok` and `qsg_done_ok` now say of a closed one too that TLS was complete or failed.
- **Catch**: `begun_ok` is a conjunct of `accounts_proved`; `params_ok` is ensured by `boot`; the critics below refuse each bad server.
- **Evidence**: `critic::begun::lemma_crowded_by_strangers_rejects`, `lemma_one_initial_rejects`, `lemma_never_idle_rejects`; `critic::peak::lemma_bytes_of_the_dead_rejects`.
- **Second fix (MM-172)**: `shown` took a failed handshake for a met client, though a ClientHello from a forged address that the server refuses with an alert makes one. It asks now that TLS answered `Complete`, that is, verified the client's
  Finished. The proof needed nothing new: `done_told`, part of quictls' private invariant, is now in `qs_inv` too.
