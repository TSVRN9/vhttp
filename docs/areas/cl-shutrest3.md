# cl-shutrest3: the rows of `gone_excused` at one client address, continued

Takes over from cl-shutrest2 (`cl-shutrest2.md`, "Left"), on `phase-srv-int` with `phase-cl-shutrest2` merged. No statement of the master
theorem changed and the server did not change.

## The merge

`phase-cl-shutrest2` was merged into `phase-srv-int`. Where both had changed a proof, `gone_held` takes the address-free version, and
`gone_past` and `gone_fits` are adapted to `since_drop` taking the history.

## A shutdown's close that had no room (`gone_stopped::closed_stopped`)

The row: a close held back by the amplification limit (RFC 9000 §8.1), its reason already standing before the unit that ended the connection,
where no clock read places the client's last packet before that unit (`closed_halted` asks "no earlier prefix had a reason").

Proved where the only reason there ever was is that the server was asked to stop (RFC 9114 §5.2, `stop_only`): the unit that ended the
connection said H3_NO_ERROR, which no datagram brings, so it was the stopping server's `Part` and took no packet. The client's last packet was
therefore there before it. The client must not have proved its address and must have sent nothing after that packet, or the server waited
(`closed_stopped`).

Still open in this row: a reason from an earlier packet that the server passed over, then a stop. The code of the ending unit cannot be told
from the acts alone there.

## Still open

- A token of the client's that reset nothing, of a close never sent (`cl-shutrest2.md` says what it needs).
- The pump's kept 1-RTT packet right after bytes for TLS (`gone_fed::fed_kept`).
- A failed handshake outside `closed_by_tls` and `closed_tls_born`: `max_ack_delay` over 25 ms read in one call of the first datagram and TLS
  failing in a later one (it needs that parameters TLS read and that parse are applied, the converse of `qs_view::peer_told`); two ACK frames of
  one space in a failing datagram (`goneshut-acks`: `quiet_end`; the pump's failing units have no woven-acts lemma).

## For whoever edits `gone_stopped`

`lemma_stop_code` and the lemmas after it are split as they are for the solver: `strip` equalities in the same context as the `whole` and
`whole_of` terms loop. The facts about the slot at a view are behind the opaque `slot_shown`.

## Checked

(filled in below)
