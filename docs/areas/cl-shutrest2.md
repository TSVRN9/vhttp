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

## Left

Of `closed_fits`: `bytes_to + 292 <= u64::MAX` and a clock short of `u64::MAX`. Nothing bounds the length of a history, so these need either a
bound from quic's own counters or a ruling.

Rows of `cl-goneshut.md`'s table not proved here:
- **A token of the client's that reset nothing, of a close that never went.** `closed_held`, `closed_woken`, `closed_early`, `closed_probed`,
  `closed_halted` and `closed_fits` ask `!end_told`, and `gone_else_unasked` counts such a datagram (`gone_pn::told_end`). `drain_told` already
  says that a connection draining with no close of its own has its `Reset`; one that drains with a close queued has not.
- **The pump's kept 1-RTT packet after bytes for TLS** (`fed_kept`), **a shutdown's close that had no room** with its reason already standing,
  **a failed handshake outside `closed_by_tls` and `closed_tls_born`** and `quiet_end`: not started.

**Checked**: `quick.sh` on `quic/{api_spec::held,conn::rx,conn::rx_gone,conn::moved,conn::api_impl,conn::accept,conn::api_lemmas,api::conn,
api_spec::conn_vocab::sat}` and `shell/{uses_held,gone_told,gone_fits,gone_idle,act_ok,dgram_order,gone_later,gone_lift,home_end}`, seeds 0 to
4; `cargo test --workspace`, `cargo check --all-targets`; the text gates of `prepush.sh` but `carryovers` (fails on docs/roadmap.md in this
shallow clone) and `requirements`' history walk (shallow). Not run: a whole crate, ct-check, `mutants`.

The first-datagram part: `quick.sh` on `quictls/qsg::born_rtt` and `shell/{gone_tls,born_shut,gone_tls_born,gone_idle,act_ok}`, seeds 0 to 4;
`cargo test --workspace`; the text gates.
The token part: `shell/{gone_still,gone_brought,gone_lead,gone_idle,act_ok,gone_later,gone_spaced,gone_first}`, seeds 0 to 4. `gone_brought`'s
`lemma_from_packet` ran out on seeds 1 and 4 once the conjunct was gone, until it left `ending` and `spent` folded.

The `u64` bounds are not derivable from `quic`'s counters: an unvalidated path sends at most three times what it received, both counts fit 64 bits
(`amp::AmpBudget`), and `lacks_room` itself counts `sent + n > u64::MAX` as no room. Nothing bounds a history below that, so `initial_room` keeps
`bytes_to + 292 <= u64::MAX` and `closed_fits` its clock short of `u64::MAX`.
