# cl-sent4: the walk over the closing datagram

Task: `acts_allowed`, what cl-sent3 left of `act_ok::order_left` and of the address of a close-only datagram
(`window_held`), of a client that moved (row mm-rec-paths). Started from phase-cl-sent3.

## Done

`shut_after::walked_at` has one more case, `unacked_before`: the last packet opened before the act has no ACK
frame. `master::fated` reads only that packet, and gives no verdict without an ACK frame, so the acts are
`settled` (`lemma_ack_free_settled`), on any path, whatever the connection's phase. Of the datagram that closes,
that is every packet coalesced behind a packet with no ACK frame.

## Left

The walk itself: of a client that moved, an act of the closing datagram (or after it) whose last packet opened before it has an ACK frame, and
the address of a close-only datagram (`window_held`). Neither was started in the code. Both need the path table after a call that closed, which no
layer states:

1. quic: `on_datagram` ensures `dgram_took`, and so `ld_resp::dgram_moved` (recovery and paths, packet after packet), only if the connection is
   left Open (`api_spec/conn_step.rs`, `conn/took.rs::took_by`). Of a closing call it gives `paths_by` and `path_held`, which say nothing of the
   active path or its address. Wanted: the chain over the packets before the closing one, and what the closing packet leaves of the paths. The
   loop holds the chain at that point (`lemma_took_step` composes it while Open); that the closing packet moves no path was not checked.
2. quictls: `qs_ran::conn_moved` likewise only for a connection left Open. It has to carry the chain of (1) for the history that `cut_at` ends.
3. shell: `paths_heard::lemma_dg_of`, `lemma_dg_held` and `lemma_dg_next` ask that the connection is Open after the call. A variant for a closed
   one takes the log up to the closing packet and the history of `woven::cut_ld`, and ends in a case of `walked_at`.

A TLS error that closes with every packet processed (`cut_ld` picks the whole history) needs only (2) and (3).

## Checked

shut_after, act_ok, assembly, critic::premises, paths_join and order_done in one run per seed, seeds 0-4
(dearest fn 82% of the cap). cargo test -p shell and the gates pass, but scripts/carryovers.sh, red as on the
base (critic/lawful.rs cites the closed row mm-revert-too-small). No crate was run whole.
