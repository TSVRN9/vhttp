# cl-asleep10: `lives_asleep_rest`

Takes over from cl-asleep8 (`docs/areas/cl-asleep8.md`), at its tip 6358d63b9. phase-srv-int is not merged here.

## Done

- **`asked_path`: the newest challenge only.** The excuse is now "the newest PATH_CHALLENGE sent to an address has no answer"
  (`master::gone::{newest_ask, asked_path}`, RFC 9000 §8.2.4). Before, one lost challenge excused a client for good.
  One new conjunct of `amps::amp_told` carries it, not the two that cl-asleep8 expected: `asked_from::newest_held`, the
  last PATH_CHALLENGE of each path's history is the newest the acts sent to its address. "Every challenge sent has its event"
  follows by induction, since a datagram with a challenge adds both. `gone_told::lemma_path_asked` gets the witness from it
  (`lemma_last_ask`: the challenge that waits is the last that went). All unit kinds go through `lemma_fed_on` or
  `lemma_polled_on`. No server bug.
- **`told_retire_again`: a frame that raises Retire Prior To only.** `repeats_at` also asks `none_asked`: no frame before it
  asked to retire as much (RFC 9000 §19.15). So a retransmission, or a reuse that asks for no more, is no excuse.
  quic: `frame_stop::{raises, frame_ends, frame_judged}`, `rx_frames::on_new_cid_frame` (a frame that retires no more keeps
  the path's ID, so nothing closes), `rfc_conn::{above_all, again_at}`, `rfc_tokens::lemma_closed_again` (by `floor_told`).
  No exec code changed. What is left in the arm: a client that sends an ID again with a *higher* Retire Prior To. RFC 9000
  does not say that is an error, and the server then has no ID to send with.

- **`token_came`: the token was given no later than the datagram came.** It now asks for a datagram `h[n]` and a
  NEW_CONNECTION_ID taken at or before `n` that gave the token in its last 16 bytes (`master::gone::{token_given_by, token_came}`,
  RFC 9000 §10.3.1). Before, a token given after the datagram counted. The same datagram counts, since its tail is compared
  after its packets are read. quic's packet log has no place in the history, so the run keeps the fact from the unit that drains
  the connection (`gone::{tok_unit, tok_since}`, `Else::tok`), and `gone_told::{lemma_token_told, lemma_tok_came}` puts it in the
  acts. No server bug, no change in quic.

- **The loose 2^31 count: only for a client that moved.** `unshown`'s count arm now also asks `!stayed_till`, as the
  `told_retire_again` arm does. For a client that stayed, a connection that used up its numbers is `master::spent`, or was closing
  already, which `over_still` handles (`gone_pn::{closed_why, lemma_count_why}`, by induction over the views it was Closed;
  `gone_home::lemma_stayed_unretired`; `shut_silent::lemma_numbers_spent`). cl-asleep8 expected the close to have to be for
  `conn_pn_spent`, with "no ACK names a number over `largest_acked`" kept in quic; that was not needed, since
  `gone_pn::lemma_dry_open` already had `spent` at the view where the connection closed. No server bug, no change in quic.
  What is left in the arm: a client that changed its address. There the proof would need that no retiring of IDs ended the
  connection at an earlier view, and a path dropped since then hides whether it had two.
  A note for whoever writes proofs here: the new lemmas ran out of rlimit until their `hide`s were removed.

## Checks (items 1 and 2, at fb5246365)

Module runs, seeds 0 to 4, all pass: `quic` `conn::{frame_stop, rx_frames, rx, rx_ev, cids, rec_ack}`, `rfc_conn`, `rfc_tokens`,
`api_spec::conn_vocab::critic`; `quictls` `resets`; `shell` `asked_from`, `amps`, `gone_told`, `blind_gone`, `gone_unasked`,
`critic::gone`, `shut_silent` and the users of `amps::amp_told` and `master::gone`. `cargo test` of quic, quictls, shell and os passes.
The cheap gates pass but three, which are red the same way on the base 6358d63b9: proof-callers, rfc-quantity
(`paths_unit::Dg::first`) and mutants (`LQC2-D3.patch` applies with an offset). No crate was run whole.

For the reviewer, what reads differently: `master::gone::asked_path` asks for the newest challenge to the address; `repeats_at`
asks `none_asked`; `amps::amp_told` has `newest_held`; quic's `frame_ends`, `frame_judged` and `again_at` ask that the frame raise
Retire Prior To. Each makes the statement stronger. No exec code changed, no server bug found.

## Checks (item 3, at 97cf4ad1c)

Seeds 0 to 4, all pass: `shell` `gone`, `gone_told`, `gone_held`, `gone_kept`, `gone_lift`, `gone_pn`, `over_why`,
`shut_silent`, `master::gone` and their direct users. `uses_held::lemma_held_run` was over the cap on the base already
(8.26M); it is split in three, at most 7.73M on the five seeds. `cargo test` of quic, quictls, shell and os passes. The same
three gates are red as on the base. No crate was run whole. `gone::lemma_state_unit`'s datagram arm has its own lemma now.

## Checks (item 4, at 71b7ff542)

Seeds 0 to 4, all pass: the changed `shell` modules `shut_silent`, `gone_pn`, `gone_told`, `gone_home`, `over_why`, their
users, and `uses_rest`. `cargo test` of quic, quictls, shell and os passes. proof-callers, rfc-quantity and mutants are red
as on the base. No crate was run whole.

For the reviewer: `shut_silent::unshown`'s count arm has `!stayed_till`; `gone_pn::{logs_why, closed_why}` are new specs.
The statement is stronger.

