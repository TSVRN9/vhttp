# cl-shutrest: the arms of `gone_excused` at one client address

Takes over from cl-shutwords. The table of the histories is in `cl-goneshut.md`; this note says which of its rows left "left".

## A datagram of ours after the packet: the first turn, and a client the server did not wait for

The row "the datagram sent in the connection's first turn, before any clock read; or the client having sent more, no wait after its last
datagram" is proved: `gone_probed::closed_probed` no longer asks a clock read before the datagram (`probed_at`), and its may-close arm takes
also a client of whose bytes at the last clock read there are no more than `u64::MAX / 4` (`counted_from`), whatever it sent after the packet
and whether or not the server waited (`gone_probed_room`). The first turn needed no clock read: a slot born with a unit is closed by no
later one without a packet (`gone_kept::lemma_born_mute`). For the client that sent more, the first clock read at or past the end of the
period is taken (`gone_past::read_of`): the connection was not Closed there, so it was held back at that view or an earlier one.

Left of the row: a client of more than `u64::MAX / 4` bytes, which `closed_past` also leaves.

**Checked**: `quick.sh` on `shell/{gone_probed,gone_probed_room,gone_idle,gone_brought,gone_past}`, seeds 0 to 4; `cargo test --workspace`,
`cargo check --all-targets`; the text gates of `prepush.sh` but `carryovers` (fails on docs/roadmap.md, the merge's) and `requirements`' history
walk (the clone is shallow). Not run: a whole crate, ct-check, `mutants`.

## A close never sent with `ended_for < kept_for`

`gone_fits::closed_fits` takes out of `gone_excused` a connection whose close for the last packet had room under §8.1, whatever the two
periods are: nothing of ours sent after that packet, no end told, no challenge asked, the clock short of `u64::MAX`, and either

- a Handshake packet was opened before it (`shaken_before`): a view that held the close back would have a path not validated
  (`gone_told::lemma_held_view`, `unproved`); or
- it is an Initial of a datagram of 1200 bytes or more that every datagram of ours went before (`initial_room`): the view's path counted it
  and three times that covers all that went and a close (`amps`, `amps_low`).

No view holds such a close back, so the connection's end was timed (`gone_halt::lemma_halted_why`), and `gone_held::lemma_held_timed` gives
`gone_ok`.

Left of the row, neither proved nor shown false:

1. **The first Handshake packet ends the connection.** The server validates the path as it takes it (`validate_closed_b` in
   `quic/conn/rx_gone.rs`; docs/rca/2026-12-28-close-held-on-the-closing-handshake-packet.md), so it holds nothing back, but no exported
   contract of `quic` says so: `held::lemma_held_back` speaks of every packet but the last. The contract wanted: a Closing connection on one
   path whose `rx_log` has a Handshake packet, the last one too, has that path validated or has one recorded.
2. **`initial_room`'s "every datagram of ours went before the packet's".** It is true of every run (nothing is sent between a datagram's
   arrival and the reading of it) and not proved; it needs the shape of the unit that opens an Initial, the pump's among them. A connection
   with a datagram of ours after that event is not in `closed_fits`.
3. `bytes_to + 292 <= u64::MAX`: a connection to which the server has sent nearly `2^64` bytes.

The row "a datagram of ours after the packet" is not touched by this predicate.

**Checked**: `quick.sh` on `shell/{gone_fits,gone_idle,gone_told,act_ok,gone_fed,gone_pn}`, seeds 0 to 4; `cargo test --workspace`,
`cargo check --all-targets`; the text gates as above. Not run: a whole crate, ct-check, `mutants`.

## Two ACK frames of one packet number space in the closing datagram (carryover `goneshut-acks`)

`gone_spaced::acks_apart` is gone: `gone_lead::led_last` and `led_blind` ask nothing of the ACK frames of the closing datagram. Nothing
read it since `cut_left::lemma_closing_left` gave the acts woven with recovery's, so only its two carrying lemmas went with it, and
`closed_led` holds of more lives. `gone_lone` has no condition of that name.

Left: the failed handshake's rows. `gone_tls::quiet_end` (a part of `closed_by_tls`) still asks that all packets of the failing datagram,
or all but one, have no ACK. Where TLS failed in a datagram's unit that cut the acts, `gone_lone::lemma_full_est` gives the round trip
whatever the ACKs; the units that fail TLS otherwise (the pump's) have no such lemma, and the clause is one predicate of the acts for both.

**Checked**: `quick.sh` on `shell/{gone_spaced,gone_lead,gone_lone,gone_idle}`, seeds 0 to 4; `cargo test --workspace`, `cargo check
--all-targets`, the text gates. Not run: a whole crate, ct-check, `mutants`.

## A transport close of a later call, the packet's ACK having raised the probe timeout

`gone_still::after_close_at` asked, of every such close, that no cut of the packet's frames gave a shorter period than the whole packet
(`whole_period`). Only the arm of `took_whole` that names the period from the packet needs that: `waited_at` and `lasted_at` count the whole
period from a later time. `closed_after` now holds also where one of the two is there, whatever the ACK did. It is the arm that
`gone_lift::lemma_lasts` gives where the packet was taken before the unit that ended the connection, so the row's histories are no longer in
`gone_excused`. No server code changed.

**Checked**: `quick.sh` on `shell/{gone_still,gone_idle}`, seeds 0 to 4; `cargo test --workspace`, `cargo check --all-targets`, the text
gates. Not run: a whole crate, ct-check, `mutants`.

## Where this stops

`gone_excused` is not yet false at one address, so that arm of `acts_allowed` stays. The rows of `cl-goneshut.md`'s table after this branch:

- **Covered in part without being aimed at**: `closed_fits` asks nothing of why the close stands, so it also holds of a shutdown's close never
  sent with a reason in an earlier prefix (the row under `closed_halted`'s), where that close had room.
- **Left, from this branch's rows**: the first Handshake packet ending the connection, `initial_room`'s order condition and the `u64` bounds
  (above); `quiet_end` for a failed handshake.
- **Left, not started**: the pump's kept 1-RTT packet right after bytes for TLS (`fed_kept`); a shutdown's close that had no room, its reason
  already standing; closed in the first datagram but for `closed_at_birth`; a failed handshake outside `closed_by_tls` and
  `closed_tls_born`; the client's reset token.

Next in line is the contract of `quic` for the first of these (`held::lemma_held_back` for the last packet too): `hs_logged` is kept by every
public fn of a connection, and the datagram's step would have to export what `validate_closed_b` does.
