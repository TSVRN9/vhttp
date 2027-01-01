# cl-sent4: the walk over the closing datagram

Task: `acts_allowed`, what cl-sent3 left of `act_ok::order_left` and of the address of a close-only datagram
(`window_held`), of a client that moved (row mm-rec-paths). Started from phase-cl-sent3.

## Done

`shut_after::walked_at` has one more case, `unacked_before`: the last packet opened before the act has no ACK
frame. `master::fated` reads only that packet, and gives no verdict without an ACK frame, so the acts are
`settled` (`lemma_ack_free_settled`), on any path, whatever the connection's phase. Of the datagram that closes,
that is every packet coalesced behind a packet with no ACK frame.

## Checked

shut_after, act_ok, assembly, critic::premises, paths_join and order_done in one run per seed, seeds 0-4
(dearest fn 82% of the cap). cargo test -p shell and the gates pass, but scripts/carryovers.sh, red as on the
base (critic/lawful.rs cites the closed row mm-revert-too-small). No crate was run whole.
