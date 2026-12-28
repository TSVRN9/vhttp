# cl-close-errors: what `assembly::errors_answered` still asks

State: **the premise stands, unchanged.** No code or proof changed. This file says what a next attempt has to do. Everything below is read
from the definitions; none of it is proved or run.

The premise is `packet_met(.., bad = true)` in `packets_left::corner_at` (lives that were there) and `first_met::first_left` (the life the
datagram began).

| Arm | Also in `packets_opened` | What removes it | Row |
|---|---|---|---|
| a packet in error in front of another (`before_error`, `first_behind`) | no | server: the walk hands over every error with its place, `on_datagram` judges each at its turn | gate-walk-errors |
| turned away out of order (`turned_oddly`, `full_oddly`) | yes | exact offsets in `Opened`, and for errors the walk fix above | gate-log-offsets |
| the first datagram's numbers (`!first_shows`) | yes | server: the walk reads each number with those of the packets in front | gate-first-num |
| a key generation `must_try` leaves out | yes | quic invariant: old keys kept three PTOs, tied to the acts | e4-gen-tried |
| the life was over (`was_over`) | yes | the reasons of `end_known` that `ending` lacks | e4-end-wide |

## Order of work

1. **The walk judges every error in order.** It is the only arm that is errors' alone, and the one where the server falls short of RFC 9000
   §12.2 ("MUST individually process each QUIC packet"). Errors are judged after all other packets of the datagram (`qs_where::judged_after`),
   so a bad packet with a good one behind it also fails `in_order_at`: exact offsets alone would not close `turned_oddly` for errors.
2. The change is to the type of the walk's result (`Option<(u64, SpecPlain)>`, one error, to the errors with their places). A search for that type
   and its accessors finds about 250 lines in 49 files of quic and 135 in 24 of quictls. It is a job of its own, not a lemma in the shell.
3. Then gate-log-offsets, gate-first-num, e4-gen-tried, e4-end-wide, each of which narrows `packets_opened` too.

## Not to mistake for progress

- Adding `!ending(..)` to the corner: `ending` is already a disjunct of `seen_to`, so the premise would ask the same.
- The 1-RTT half of `before_error` ("a 1-RTT packet behind", row gate-walk-errors, "wider by one case") looks unreachable where `asked_for`
  holds: a packet in front of another has a long header, its keys are not discarded, and a 1-RTT packet is tried only once the handshake is
  complete, which discards them. If so, removing it takes nothing off what the premise asks. Not proved (the Initial case needs that a complete
  handshake opened a Handshake packet).
