# cl-shutrest2: the rows of `gone_excused` at one client address, continued

Takes over from cl-shutrest (`cl-shutrest.md`, "Where this stops"). No statement of the master theorem changed and the server did not change.

## The first Handshake packet ending the connection

`quic`'s contract `held::hs_logged` now speaks of every packet of `rx_log`, the last too: a Closing connection with a Handshake packet logged has
the handshake's path validated (`held::hs_valid`) or one recorded. So `held::lemma_held_back` gives the last packet as well, a datagram's step
exports `held::shut_proved` (what `validate_closed_b` does), and `gone_told::lemma_held_view` says a view that holds a close back saw no
Handshake packet at all. `gone_fits::closed_fits` counts the packet that closed (`shaken_before(a, s + 1)`).

## `initial_room`'s order condition

`dgram_order::lemma_ordered_upto`: in every life, each datagram of ours that stands before the reading of an Initial packet went before that
packet's datagram came. A pump opens 1-RTT packets alone (quictls `qs_late::late`), so an Initial is read in the unit that receives it.
`initial_room` asks no order any more (`gone_fits::lemma_fits_order` derives it), so `closed_fits` holds of more lives.

## A close of a later call

`gone_later::lemma_later_call`, exported by `gone_lift::lemma_lift_kept`: a life whose last packet was taken before the unit that ended its
connection was waited for or kept in full. So `closed_after`'s `whole_period` arm is not needed of such a life, whatever the packet's ACK did.
That row of `cl-goneshut.md` rested on a reading of `lemma_lasts`.

## The first datagram with ACK frames

`born_shut::closed_at_birth` then asked `calm_acts` (no PATH_RESPONSE, no retiring NEW_CONNECTION_ID) where it had asked `mild_acts`, so a first datagram
whose packets have ACK frames is no excuse any more. The server has sent nothing, so they give no round-trip sample:
`quictls::qsg::born_rtt::lemma_born_first` now asks only `unprobed_log` (it used no more).

## The first datagram's frames

`closed_at_birth` and `closed_tls_born` asked `calm_acts` (no PATH_RESPONSE, no retiring NEW_CONNECTION_ID in any packet). Both are gone:
when a first datagram is taken the server has the Initial keys only and TLS has installed none, so each packet the log takes is an Initial
(`key_is`), and an Initial may carry neither frame (RFC 9000 §12.4). `quictls::qsg::born_frames::lemma_born_frames` says so of the accepted
connection. The first datagram's excuses now ask nothing of its frames.

## A token that reset nothing, after a close of ours that went

`closed_after`, `closed_brought` and `closed_led` asked `!(token_came && !was_reset)`; their proofs never needed it, and it is gone. The excuses
for a close that never went still ask `!end_told`, which any datagram ending in a token breaks.

## A token that reset nothing, of a close that never went: not done

Tried: `end_told` without the token in the never-sent arms, and the token dropped from `gone.rs`'s `over_told`. The second is wrong, and
`gone::lemma_state_call` refuses it: a connection draining for the token closes also when its drain period runs out (not a timer of
`timer_alone`), and then the token is the one reason its state records. So `gone_held::lemma_why_closed` cannot say of such a connection that
it was held back or timed out, and every never-sent arm goes through it. Reverted (commits 2f1a62f53, eb8a53509).

The lawful history left is small: a silent client's datagram whose packet gives the reason to close and whose last 16 bytes are its own token
(an earlier datagram with the token would have drained the connection before the packet). What it needs: a ghost in `gone::Else` that a drain
ran out, with the time it began (`kept_till` has the deadline only once a `till` is given), and then an arm that reads the period from the
packet's datagram, at which the drain began too.

## Left

The `u64` bounds, listed by arm below. Nothing bounds the length of a history, so they need a ruling.

Rows of `cl-goneshut.md`'s table not proved here:
- **A token of the client's that reset nothing, of a close that never went.** `closed_held`, `closed_woken`, `closed_early`, `closed_probed`,
  `closed_halted` and `closed_fits` ask `!end_told`, and `gone_else_unasked` counts such a datagram (`gone_pn::told_end`). `drain_told` already
  says that a connection draining with no close of its own has its `Reset`; one that drains with a close queued has not.
- **The pump's kept 1-RTT packet after bytes for TLS** (`fed_kept`): not done. Needs an invariant that no packet waits in loss recovery at
  that pump, or the RTT estimate compared across the backlog step's acts (`cl-goneshut.md`).
- **A shutdown's close that had no room** with its reason already standing: not done. `halted_at`'s "no earlier prefix had a reason" places the
  clock read before the unit that ended the connection (`n <= f.len()`); taking it out fails `lemma_halted_held` there.
- **A failed handshake outside `closed_by_tls` and `closed_tls_born`** and `quiet_end`: not done. Tried dropping the 25 ms `max_ack_delay` from
  a first datagram's case: `peer_told` says only that what the connection applied is TLS's, not that it applied it, so the floor stays 25 ms.
  Two ACKs in the failing datagram: carryover `goneshut-acks`.

**Checked**: `quick.sh` on `quic/{api_spec::held,conn::rx,conn::rx_gone,conn::moved,conn::api_impl,conn::accept,conn::api_lemmas,api::conn,
api_spec::conn_vocab::sat}` and `shell/{uses_held,gone_told,gone_fits,gone_idle,act_ok,dgram_order,gone_later,gone_lift,home_end}`, seeds 0 to
4; `cargo test --workspace`, `cargo check --all-targets`; the text gates of `prepush.sh` but `carryovers` (fails on docs/roadmap.md in this
shallow clone) and `requirements`' history walk (shallow). Not run: a whole crate, ct-check, `mutants`.

The first-datagram part: `quick.sh` on `quictls/qsg::born_rtt` and `shell/{gone_tls,born_shut,gone_tls_born,gone_idle,act_ok}`, seeds 0 to 4;
`cargo test --workspace`; the text gates.
The token part: `shell/{gone_still,gone_brought,gone_lead,gone_idle,act_ok,gone_later,gone_spaced,gone_first}`, seeds 0 to 4. `gone_brought`'s
`lemma_from_packet` ran out on seeds 1 and 4 once the conjunct was gone, until it left `ending` and `spent` folded.

## The arms that rest on a `u64` bound

The bounds are not derivable from `quic`'s counters: an unvalidated path sends at most three times what it received, both counts fit 64 bits
(`amp::AmpBudget`), and `lacks_room` itself counts `sent + n > u64::MAX` as no room. Nothing bounds a history below that. No premise was
added; each is a conjunct of an excuse, so a history past the bound is excused less.

| Arm of `gone_excused` | Clock: `time_of(h, a) < u64::MAX` | Bytes from the client: `bytes_from(..) <= u64::MAX / 4` | Bytes to the client: `bytes_to(h, a, x) + 292 <= u64::MAX` |
|---|---|---|---|
| `closed_held` | yes (`unsent_at`) | yes (`silent_after`) | no |
| `closed_woken` | yes (`unsent_at`) | yes (`slept_since`) | no |
| `closed_early` | yes (`unsent_at`) | yes (`timely_since`) | no |
| `closed_past` | yes (`unsent_at`) | yes | no |
| `closed_halted` | yes (`halted_at`) | yes (`silent_after` or `slept_since`) | no |
| `closed_probed` | yes (`probed_at`) | only where the reason may end the connection (`may_end`); not where it had to (`ends_at`) | no |
| `closed_fits` | yes (`fits_close_at`) | no | only where the handshake was not under way (`initial_room`, not `shaken_before`) |

The other arms rest on none. (`p == u64::MAX || ..` in `gone_kept`, `gone_first`, `gone_late` and `gone_lead` is the saturated PTO, a case the
proofs close, not a bound on the history.)
