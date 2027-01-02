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

`quick.sh`, seed 0, every changed module and its direct users: `quic/{api_spec::held,api_spec::conn_vocab::sat,conn::api_impl,conn::moved,
conn::rx,conn::rx_gone}`, `quictls/qsg::{born_frames,born_rtt}`, and in `shell` `over_why`, `gone_{halt,stop,stopped,idle,probed,probed_room,
fits,past,held,brought,closed,late,later,lead,lift,spaced,still,tls,tls_born,told,woken,pn,aead,app,early}`, `born_shut`, `closing_period`,
`critic::{acts,cut_short,ended,goodbye}`, `dgram_order`, `late_room`, `answers`, `moved_over`, `shut_silent`, `shut_ticks`,
`early_{acts,facts,period,view}`, `roads`, `uses_held`. Seeds 1 to 4: `shell/{gone_brought,gone_stopped,gone_past,gone_fits,gone_held,
dgram_order,gone_halt,gone_stop,gone_idle,over_why}`, and `quic/{api_spec::held,api_spec::conn_vocab::sat}`. `cargo test --workspace`; the
text gates. Not run: a whole crate, ct-check, `mutants`.

**Over 8M, not mended**: `shell::gone_brought::lemma_from_packet`, about 130% of 8M on seed 0. It is the accepted text of `phase-cl-shutrest2`
unchanged, passes under `--rlimit 4` on seeds 0 to 4, and `quick.sh` does not hold `shell` to 8M. Its cost is the quantifiers over prefixes of
the acts (`brought_at`, the times of `a.take(i)`, `a.take(j)`) in one context; splitting it left each part over 8M, so it was left as it was.

## Where this stops

Cases 1 (the reset token), 2 (`fed_kept`) and 4 (failed handshakes) of "Still open" are not proved: no new fact for any of them was attempted
here beyond reading what each needs. `gone_excused` is not yet false at one address, so that arm of `acts_allowed` stays.

The merge brings `phase-cl-shutrest2`'s changes to `master/progress.rs` (`shut_unsaid`, `ended_for`) to this branch; nothing else under
`master/` was changed.
