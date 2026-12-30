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
