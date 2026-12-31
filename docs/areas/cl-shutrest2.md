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

`born_shut::closed_at_birth` asks `calm_acts` (no PATH_RESPONSE, no retiring NEW_CONNECTION_ID) where it asked `mild_acts`, so a first datagram
whose packets have ACK frames is no excuse any more. The server has sent nothing, so they give no round-trip sample:
`quictls::qsg::born_rtt::lemma_born_first` now asks only `unprobed_log` (it used no more).

## Left

Of `closed_fits`: `bytes_to + 292 <= u64::MAX` and a clock short of `u64::MAX`. Nothing bounds the length of a history, so these need either a
bound from quic's own counters or a ruling.

Rows of `cl-goneshut.md`'s table not proved here:
- **A token of the client's that reset nothing.** `gone_excused` still counts any datagram that ends in a token as a ground (`gone_pn::told_end`).
  Tried: asking `was_reset` of it (the reset itself is no excuse since cl-gone2). `gone_pn`'s `lemma_shut_there` and three more then fail: a
  connection that drains is told by `token_end` of its history, and that it drained only by an `Act::Reset` is not said anywhere the proof can
  read. Wanted: `quictls`/`quic` saying that Draining without the peer's close is `reset_now`. Not done, the edit reverted.
- **The pump's kept 1-RTT packet after bytes for TLS** (`fed_kept`), **a shutdown's close that had no room** with its reason already standing,
  **a failed handshake outside `closed_by_tls` and `closed_tls_born`** and `quiet_end`: not started.

**Checked**: `quick.sh` on `quic/{api_spec::held,conn::rx,conn::rx_gone,conn::moved,conn::api_impl,conn::accept,conn::api_lemmas,api::conn,
api_spec::conn_vocab::sat}` and `shell/{uses_held,gone_told,gone_fits,gone_idle,act_ok,dgram_order,gone_later,gone_lift,home_end}`, seeds 0 to
4; `cargo test --workspace`, `cargo check --all-targets`; the text gates of `prepush.sh` but `carryovers` (fails on docs/roadmap.md in this
shallow clone) and `requirements`' history walk (shallow). Not run: a whole crate, ct-check, `mutants`.

The first-datagram part: `quick.sh` on `quictls/qsg::born_rtt` and `shell/{gone_tls,born_shut,gone_tls_born,gone_idle,act_ok}`, seeds 0 to 4;
`cargo test --workspace`; the text gates.
