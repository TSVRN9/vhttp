# `cl-goneshut`: more of `gone_excused` proved (premise `acts_allowed`, row e5-deadlines)

Branch `phase-cl-goneshut`, on `phase-cl-gone`.

## Proved

| Item | What | Where |
|---|---|---|
| 1 | of a connection to one address that a server asked to stop closed (`CONNECTION_CLOSE`, application, `H3_NO_ERROR`) after a packet that did not end it, its client having proved its address: it is kept three PTOs from a time no later than the close (RFC 9000 §10.2, RFC 9114 §5.2) | `gone_stop::lemma_gone_stop`, from `closed_h3::lemma_shut_part` |
| 2 | of a connection to one address whose handshake TLS failed, also in its first datagram, no packet of the last opened datagram having an ACK, PATH_RESPONSE or retiring NEW_CONNECTION_ID, the client's `max_ack_delay` (as TLS had read it) at most 25 ms or read before a datagram of the server's that a later packet followed (`read_before`), no token, nobody asked and no packet number space used up: it is kept three PTOs (RFC 9000 §10.2) | `gone_tls::lemma_gone_tls`; `quictls::qsg::born_rtt::lemma_born_rtt`, `lemma_end_rtt` |
| 3 | of a connection to one address whose close for a `may_close` packet the amplification limit held back (first packet of its datagram, the last an open connection did, nothing sent and nothing heard after, the address never proved, `ended_for >= kept_for`): it is kept three PTOs (RFC 9000 §10.2, §8.1) | `gone_held::lemma_gone_held`, `amps`, `amps_named` |

The server changed for item 3: it validates the path on a Handshake packet it opens also when that packet closes the connection (RFC 9000 §8.1;
`docs/rca/2026-12-28-close-held-on-the-closing-handshake-packet.md`, test `quic/tests/closing_packet.rs`).

No datagram closes with `H3_NO_ERROR`: HTTP/3's bytes never ask for it (`h3::api_spec::h3_codes`: `own_code` and `lemma_uni_code` now say so), so the unit
that ended the connection was the stopping server's `Part`, which takes no packet. So the packet was there before that unit, and `lemma_kept_else`
gives `lasted_at`. No statement of the master theorem changed and the server did not change.

## The arm: what `gone_excused` still excuses at one address

`gone_else_unasked` (a close of ours or of the client's is in the acts, or a reset token; or `unproved` or numbers used up, with `shut_said`) and none
of `closed_by_packet`, `closed_by_server`, `closed_by_stop`, `closed_by_tls`, `closed_tls_born`, `closed_held`, `closed_woken`, `closed_early`, `closed_halted`, `closed_probed`, `closed_at_birth`, `closed_after`, `closed_led`, `closed_late`. "Left" includes
every history not marked proved.

| History | State | Where / what is needed |
|---|---|---|
| The client's CONNECTION_CLOSE, or a violation, in the first packet of its datagram, nothing having ended the connection | proved | `closed_by_packet` |
| Our close went out to a proved client after a datagram we sent, nothing having ended the connection before it | proved | `closed_by_server` |
| Our close (any code) to a proved client after a packet that did not end the connection, whose frames gave no shorter probe timeout than the whole packet (no ACK, or one that did not raise it) | proved | `gone_still::lemma_gone_after`, `closed_after` |
| The same with H3_NO_ERROR, whatever the ACK did | proved | `closed_by_stop` |
| An application's close (any code) after that packet, whatever the ACK did | proved | `closed_after`: HTTP/3 closes only once all the frames are taken (quictls `lemma_one_app`, `gone_first::took_whole`, `gone_app`) |
| Our close for AEAD_LIMIT_REACHED after that packet, whatever the ACK did (and after a packet of an earlier call) | proved | `closed_after`: the glue closes for the AEAD's limits only once the call's packets are through, so all the frames were taken (quictls `qsg::aead_end::lemma_one_aead`, `gone_aead::lemma_aead_ended`, `gone_first::took_whole`) |
| Any other transport close of ours found in that packet's datagram, with an ACK frame that raised the probe timeout | left; for part of it the server is right and the statement asks more (below) | a frame the server may close for, or a later packet of the datagram it refuses |
| Any other transport close of ours of a later call (a full table of packets sent) with no datagram of ours before it, the packet's ACK having raised the probe timeout | left | `lasted_at` or `waited_at` should hold, but `closed_after` asks the ACK condition of them too |
| The closing packet (ours found, or the client's CLOSE) not first of its datagram, no two packets of the datagram up to it, it too, with an ACK frame in one packet number space (as Initial, Handshake and 1-RTT packets all acknowledging, the last closing) | proved | `gone_lead::lemma_gone_led`, `closed_led` (`gone_spaced::acks_apart`), `gone_spaced::lemma_spaced_rtt`; `quictls::qsg::heard_lead`, `gone_alike` |
| Two packets of one packet number space in the closing (or failing) datagram, each with an ACK frame | left (carryover `goneshut-acks`) | the acts of an ended connection have no `Acked`/`Lost`, so they judge the second ACK as if the first had not happened; `woven.rs` has to give ended units their recovery acts |
| Bytes for TLS before that packet, datagram of ours after them or not (rows of `closed_by_packet`, `closed_led`, `closed_after`, `closed_held`, `closed_woken`), but for the next row | proved | `gone_first::took_far`, `gone_lead::led_last`; `quictls::api_spec::qs_late::fed_then_app`. Only the unit's own call of TLS mattered to the proof |
| The same for `closed_by_stop`, whatever TLS had and wherever the packet is in its datagram | proved | `gone_fed::last_taken`: a stopping server's close takes no packet, so nothing is asked of how that one was taken |
| A 1-RTT packet with TLS's call right before it, recovery's acts aside (`gone_fed::fed_kept`): a pump hands TLS what waits and then takes the packet it kept | left | the unit's first act is then TLS's, and `first_ended` speaks of a call whose first act is the packet: the sync of the acts with recovery across that call of TLS is not there (`gone_ended` has it only for a handshake complete before the turn). Half is proved, see below |
| That packet asks us to retire connection IDs (`asks_retire`) | proved, no excuse at one address | retiring leaves no ID only with a second path (`ends::ended_in`, `gone_first::lemma_unstranded`); the closes above include these packets |
| A close of ours to a client that never proved its address, gone at the packet's time (`gone_still::close_timely`), with the ACK condition or an application's close as above | proved | `closed_after`; `lasted_for` gives the period from the packet, and `close_timely` puts the first end no later |
| The same, the close first going out later (the amplification limit held it), a close of choice: nobody asked, no space's numbers used up (any `max_ack_delay` of the client's, or none told) | proved | `gone_latest::lemma_gone_late`, `gone_late::closed_late` |
| A close of ours first sent after the connection ended, of a client that HAS proved its address: after a datagram of ours | proved | `closed_by_server`, which asks nothing of when the close went (`closed_late` asks nothing of the address either) |
| The same after a packet of the client's, with the ACK condition or an application's close as above | proved | `closed_after`: `close_timely` holds of a proved client whenever the close goes; a transport close after an ACK that raised the probe timeout is one of the rows above |
| A close never sent: the packet first of its datagram and last heard, nothing sent or heard after, `ended_for >= kept_for` | proved | `closed_held` |
| A close never sent, the client having sent more after the packet, its address still unproved, and the server having waited after the last of those datagrams (a clock read with `slept`, before the last clock read, no datagram of the client's between them) | proved | `gone_woken::lemma_gone_woken`, `closed_woken` |
| The same, the clock read after the client's last datagram ending no wait, the read before that one not yet past the period from the packet (`kept_for` from the packet, RFC 9000 §10.2) | proved | `gone_early::lemma_gone_early`, `closed_early` (`early_period::lemma_period_over`: a connection still Closed has that period over) |
| The same, the read before that one already past the period: the client's last datagram came in a turn that began after the period was over | left; cannot be proved as stated (below) | the server is within RFC 9000 §10.2, the statement asks more here |
| A close never sent, a datagram of ours after the packet, a clock read before that datagram, and the reason first standing after it: the reason had to end the connection (no earlier acts did), or it may, and the client never proved its address and sent nothing after some packet's datagram or the server waited after its last | proved | `gone_probed::lemma_gone_probed`, `closed_probed`: the datagram is where the period counts from; the ending unit left the reason in its acts (`gone_halt::lemma_ender_said`), so it came three PTOs before the drop (RFC 9000 §10.2) |
| A close never sent and a datagram of ours after the packet, outside that row | left | a reason that stood before our last datagram (the server went on sending); the datagram sent in the connection's first turn, before any clock read; the client's datagrams as in the two "left" rows on a held close |
| A close never sent, `ended_for < kept_for` (the packet's first frames gave a shorter probe timeout than all of them) | left: no statement change needed, a proof is missing (below) | no packet's close can be held back where `ended_for < kept_for`; `closed_halted` and `closed_probed` ask nothing of `ended_for` |
| A shutdown's close never sent: the packet the last taken, no prefix of the acts before the stop's gave a reason to close (`close_known`), a clock read between the packet and the stop's reason, nothing of ours sent after the packet, the address never proved, and the client silent after its datagram or the server having waited after its last one | proved | `gone_halt::lemma_gone_halted`, `closed_halted`: the unit that ended the connection left a reason in its acts, so it began after the clock read and took no packet (whatever unit it was: no argument about `Part` is needed) |
| The same with a reason already in some earlier prefix, or the stop's reason before the next clock read | left, but for the rows of `closed_held` and `closed_woken` | a packet's reason is those rows'; the clock read is what puts the packet before the unit that ended the connection |
| Closed in the first datagram but for `closed_at_birth` | left | the born-closed work |
| Numbers used up | left | cl-gone.md |
| A handshake TLS failed in the connection's first datagram, whatever ACKs its packets (or any other) carried | proved | `gone_tls_born::lemma_gone_tls_born`, `closed_tls_born` (below) |
| A handshake TLS failed, outside `closed_by_tls` and `closed_tls_born` | left | `gone_tls` (below) |
| The client's reset token | left | `cl-gone2` |

**A transport close found in a packet with a later ACK.** TLS's closes are not in this class: `took_far` allows no call of TLS after the packet,
so they are the failed handshake's rows. What is left is a close raised inside the call that took the packet, but for the AEAD limit's.

A history in which the server is right and the statement asks more (read off the code and the statement; not run as a test):

1. A connection whose handshake is complete and whose client's address is proved.
2. The client sends one 1-RTT packet: a NEW_CONNECTION_ID frame that gives an earlier sequence number another connection ID, then an ACK frame
   of a packet of ours late enough that its sample raises the probe timeout.
3. The server refuses the first frame with PROTOCOL_VIOLATION and processes nothing behind it (`conn::rx`, `on_frames_b` returns at the first
   refusal), so its PTO is the one from before the ACK. It sends the close and drops the state three of those PTOs later.

The clause: `master::progress`, `end_at` and `ended_for`, as `gone_ok` asks them. The close is one we may make, not one we must
(`may_close_read`), so the connection is first `ending` at the `Sent` of our close. That act is no `Opened`, so `ended_for` is `kept_for`, whose
round trip reads every ACK of every packet opened, this one's too: the state must stay three times the PTO that the unprocessed ACK would have
left.

The RFC permits the close (RFC 9000 §19.15): "If an endpoint receives a NEW_CONNECTION_ID frame that repeats a previously issued connection ID
with a different Stateless Reset Token field value or a different Sequence Number field value, or if a sequence number is used for different
connection IDs, the endpoint MAY treat that receipt as a connection error of type PROTOCOL_VIOLATION." And of the period (§10.2): "These states
SHOULD persist for at least three times the current PTO interval as defined in [QUIC-RECOVERY]."

The smallest change of words (not made; master is the owner's): `ended_for` takes its `Opened` arm, the least over the packet's cuts, also where
the connection is first ending by our close whose reason that packet brought: "A packet that ends it, or brings the reason it is closed for,
does so at one of its frames".

The rest of the two rows is not shown either way. With the ACK before the refused frame the server keeps the whole period and the statement
holds, but the proof cannot say so: quic's contract says of a packet that did not leave the connection open only that recovery took its first
few frames, not which (`ld_cut`), and nothing ties that number to the frame refused.

**`ended_for < kept_for`, the close never sent: decided, not proved.** The two periods differ only by an ACK frame in the closing packet.
Such a packet cannot have its close held back:
- a 1-RTT packet needs a complete handshake, and a Handshake packet proves the address as it is opened (RFC 9000 §8.1; the server does so
  also when the packet closes), so §8.1 has no limit left;
- an Initial packet is processed only from a datagram of 1200 bytes or more (RFC 9000 §14.1; `master::opened` asks it), which is counted
  before the packet is read and so leaves room for 3600 bytes, more than `CLOSE_DATAGRAM_MAX`.
So the server sends the close, and the statement asks nothing it does not do: there is no history to rule on, and no change of words is
proposed. This also means an application's close cannot be proved here "as in `gone_app`": that reads the close that was sent, and an
HTTP/3 reason from a packet needs 1-RTT, hence a validated client. To drop the excuse, `gone_excused`'s case has to be shown not to
happen: that the slot is never found held back (`holds_back`) after such a datagram with nothing sent since. `amp_kept` alone does not
give it: it counts `bytes_for`, `close_fits` counts `bytes_from`; it needs the view's own counts (that the unit which took the datagram
added its length to path 0, and that what was sent before it was within three times what had come). Read off the code and the statement;
not proved, not run as a test.

**Checked for the AEAD limit's row** (branch `cl-goneshut-transport`). `ready.sh origin/phase-cl-goneshut` at 1a1f2a191: quictls all proved, its
dear fns on five seeds; shell all proved, but its dear look found `gone_aead`'s two lemmas over 8,000,000 (cut up since: the module by
`quick.sh`, and its ceilings by `dev.sh` on seeds 0 to 4, not by a second whole run), and, in files the branch does not change,
`units_g::state::UnitsG::existing` over (8.4M on seed 0) and `ruling.smt_transcript` unknown on seed 1; neither was run on the base.
`closes` and `mutants` fail as before; the other gates passed. `cargo test --workspace` passed.

**A held close that goes out late** (docs/rca/2026-12-29-late-held-close-deadline.md). The first send of a close of choice (`lifecycle::by_choice`)
restarts the closing period, so the server keeps the state three PTOs from when it was said, as `end_at` counts. Where a required close carries the
same code, `Lifecycle::mark_may` tells the two apart. The drop after it is proved in the row above.

**The late close** (`closed_late`). `gone_late` has the run's facts: the `transmit` that first logs a close of choice, the closing period that
begins there, no round-trip sample and the client's parameters kept exactly since the connection ended
(`quic::conn::conn_why_kept`: a connection that is not open takes none, RFC 9000 §7.4, so no server change was needed). `gone_latest` lifts them to the life that was
dropped, in a module of its own so that each proof has less in its context. Five fns were over 8,000,000 with `hide`s in them; with the hides
taken out (`lemma_late_given` keeps one, `hide(run_ok)`) the dearest of the two modules is 5.9M on seeds 0 to 4.

**Meets `cl-gone2`** (228529b44) at its merge: it replaces `gone_lift::lemma_why_till`, which `gone_latest::lemma_late_why` no longer
uses; `gone_lift::lemma_drop_side` will ask `gone_pn::few`, which `lemma_late_then` has as `!numbers_out` just before the call.

## Left of a failed handshake (still excused)

- Two or more packets of the datagram TLS failed on each carried an ACK, a PATH_RESPONSE or a NEW_CONNECTION_ID that retires (in
  different packet number spaces too). Proved: one such packet, wherever it is in its datagram, retiring nothing
  (`gone_lone::lone_last`, `gone_tls_lone::lemma_lone_call`); a 1-RTT one where the handshake was complete before the turn: the
  server's round trip after the call is that of the acts woven with recovery's (`gone_ended::lemma_ended_sync`), and after that packet
  neither says more (`gone_ended::lemma_ended_rtt`). For one such packet in each of two spaces, `lemma_ended_rtt` has to say that
  another space's recovery acts change no estimate; two of one space are carryover `goneshut-acks` (the table above).
- The one that did was a 1-RTT packet and the handshake was not complete before the turn: the packet may be one kept until the
  handshake completed, which the pump takes (`master::held_back`), outside a datagram's call. `gone_tls_lone` is of a datagram's
  call alone.
- The client's `max_ack_delay` is over 25 ms and no packet followed a datagram of the server's after it was read: the connection's first
  datagram, or a failure before the server sent anything. The server keeps the client's value once read (`peer_told`), so no change of it is
  needed; what is missing is that a first datagram's connection applied the parameters of an answer it then failed after.
- A token came, the server was asked, or a space's packet numbers were used up.

## Proved: failed in the first datagram

`closed_tls_born` asks no ACK condition: the server had sent nothing, so an ACK gave no round-trip sample (RFC 9002 §5.1;
`quic::api_spec::ld_unsent`, `quictls::qsg::born_rtt::lemma_born_rtt_unsent`) and the period kept is three initial probe timeouts.
"First datagram" is said as: every call of TLS up to the failure read random bytes of a turn before the Recv the life was born with
(`drawn_before`). Still asked: the client's `max_ack_delay` at most 25 ms (`tls_failed_at`), no PATH_RESPONSE or retiring
NEW_CONNECTION_ID in any opened packet of the life (`calm_acts`; these two are still excused), no token, nobody asked, no space's
numbers used up. An ACK there names a packet the server never sent, which it rejects (RFC 9000 §13.1), so the histories this adds may
be few; the statement does not force such a packet to end the connection, so they were excused before.

## The call of TLS before the 1-RTT packet: what is proved, what is missing

Proved (`quictls::qsg::fed_one`): `lemma_fed_pump` cuts such a call where TLS had answered and the packet was not yet
taken (`fed_cut`): the recovery `z` the entries before the packet's left, the packet's first frames taken from it, and the client's transport
parameters as the refeed found them (`qs_second::mid_told`, a new conjunct of `pump_mid`). Nothing in `shell` uses them yet, so the excuse is as
before. A `receive`'s case of it was proved too and taken out for want of a caller (`lemma_fed_receive`, at commit
dc0b95da8).

Missing, the shell's half: `first_ended` for the acts up to the packet. For a `receive`, `z` goes on from the slot's own recovery, so
`gone_ended::lemma_cut_sync` should carry over. For a pump it goes on from `pump_backlog`'s one backlog step before TLS's feed, which may count a
waiting packet and, on the last of a batch found lost, establish persistent congestion (`Act::Counted`, `Act::Persist`). The ending unit's acts
carry no act of recovery's, so the acts' `min_rtt` can then differ from recovery's (RFC 9002 §5.2). It needs either an invariant that nothing
waits there, or the estimate compared across those acts. The acts cannot tell a `receive`'s case from a pump's without the history.

## Checked (the one-packet case)

At 054c96d90: `quick.sh` on `shell/{gone_tls,gone_tls_fed,gone_lone,gone_idle,gone_first,born_shut,gone_lead}` and
`quictls/qsg::unheard`; seeds 1-4 of `shell/{gone_tls,gone_tls_lone,gone_tls_fed}`; textgate; `cargo test -p shell`. Not run:
a whole crate, ct-check, the other cheap gates. A `hide` in a lemma with a large context can loop on the `fuel_defaults`
axioms (seen with `smt.qi.profile`); taking the `hide`s out fixed four fns here.

## Checked (item 1)

At 660335fd8: the four shell modules, `shell/act_ok`, `h3/api_spec::{h3_codes,h3_refused,h3_unsaid}`, `quic/h3s_why`, `cargo test --workspace`, the cheap gates.
`carryovers.sh` is red on docs/roadmap.md's `cl-asleep2` row, as it is at the base 739ca1465. Not run: seeds, ct-check, a whole crate.

## Checked (item 2)

At the merge with `cl-goneshut-tls`: `shell/{gone_tls,gone_stop,gone_idle,act_ok}`, `cargo test --workspace`, the cheap gates. The changed `quictls`
modules and their shell users were checked before the merge. Not run: seeds, ct-check, a whole crate.

## Checked (item 3)

At 95777747e: `quick.sh` on `shell/{gone_stop,gone_idle,gone_held,act_ok,blind,gone_told,amps,amps_low,amps_named,theorem,reaches,compose,drain_told}`
and `quic/conn::{rx_gone,rx_ev}`, `cargo test --workspace`, the cheap gates but `proof-callers`. It is red on `lemma_born_rtt`,
`lemma_born_kept_view` and `lemma_born_pto`, as at `phase-cl-gone` 23396c974 (`cl-gone2`'s; its 9cf267474 reports them removed or used).
Not run: seeds of the whole crates (`gone_stop`: seeds 0-4 by dev.sh before its last split, 0, 1, 3 after), ct-check.

## Merged with `cl-gone2` (9cf267474) and `cl-goneids` (892233f45)

At 0aa4e402a `gone_excused` is `!one_address`, or (`gone_else_dry` or `failed_shut`) and none of `closed_by_packet`, `closed_by_server`,
`closed_by_stop`, `closed_by_tls`, `closed_held`, `closed_at_birth`. Checked there: 19 shell modules of the merge by `quick.sh`,
`cargo test --workspace`, every cheap gate (`proof-callers` green again). Not run: a crate whole, seeds, ct-check.

## A failed path is no excuse at one address

`gone_excused` lost `failed_shut` and the unanswered PATH_CHALLENGE of its reasons: quic sends none to a client on one path until something on it
was answered (`Paths::may_ask`, kept by `Paths::wf`), so a connection to one address never asks (`gone_unasked`). No exec code changed.

Left of `gone_excused` for one address: a close by either side that no proved case covers, the client's reset token (`cl-gone2`'s), and a close of
ours that never went (a client that never proved its address, or packet numbers used up).

Checked: `quic/{path,conn::cids,api_spec::conn_paths}`, `shell/{gone_unasked,gone_idle,act_ok,gone_pn}`, seeds 0-4 of `gone_unasked` and
`gone_idle` by `dev.sh`, `cargo test --workspace`, every cheap gate. Not run: a crate whole, ct-check.

## Checked (`closed_after`)

`quick.sh shell/{gone_still,gone_idle,act_ok}`, seeds 0-4 of `gone_still` and `gone_idle` by `dev.sh`, textgate, proof-callers. No exec code
changed. Not run: a crate whole.

Checked at ff4b8aa64: `shell/{gone_still,gone_idle,act_ok}`, `cargo test --workspace`, every cheap gate. Not run: a crate whole, ct-check.

`closed_after` with application closes: `quick.sh` on `shell/{gone_app,gone_first,gone_still,gone_idle,gone_stop,act_ok}` and
`quictls/{qsg::heard_one,qsg::cuts,closing_read}`. No exec code changed. Not run: a crate whole.

Checked at 64a1de8d5 (application closes): `shell/{gone_app,gone_first,gone_still,gone_idle,gone_stop,act_ok}`,
`quictls/{qsg::heard_one,qsg::cuts,closing_read}`, `cargo test --workspace`, the cheap gates (`carryovers` red on the `cl-asleep2` roadmap
row, as at the base). Not run: a crate whole, ct-check.

`closed_after` with unproved clients: `quick.sh` on `shell/{gone_still,gone_closed,gone_stop,gone_idle,act_ok}`, seeds 0-4 of the first three by `dev.sh`. No exec
code changed.

Checked at 070c9e067 (timely close to an unproved client): `shell/{gone_still,gone_closed,gone_stop,gone_idle,act_ok}`,
`cargo test --workspace`, the cheap gates. Not run: a crate whole, ct-check.

Checked at 6a236a556 (late held close of choice): whole `quic` and `quictls` by `quick.sh` (seed 0, its agent), the shell users of the
restated contracts, `cargo test --workspace`, the cheap gates (`carryovers` red on the `cl-asleep2` roadmap row, as at the base). Not run:
the whole `shell`, five seeds, ct-check.

Checked at 03f650c04 (TLS end, mild last datagram only): whole `quictls`, `shell/{born_shut,born_rtt,gone_tls,gone_idle}`, seeds 1-4 of
`gone_tls` by `dev.sh`, `cargo test --workspace`, the cheap gates. Not run: the whole `shell`, ct-check.

Checked at 16e31cae4 (late closes found by a mark): whole `quic` and `quictls` by `quick.sh` (seed 0, its agent), the shell users,
`cargo test --workspace`, the cheap gates. Not run: the whole `shell`, ct-check. `mm-held-close-late` was open for one case then, closed since (`Streams::part_reset_unsent_b`; whole `quic` by `quick.sh`,
`cargo test --workspace`, seeds 1-4 of the three changed modules).

Checked at d8df1fb66 (long `max_ack_delay` after the connection was there): whole `quictls`, `shell/{born_shut,gone_tls,gone_idle}`,
`cargo test --workspace`, the cheap gates; seeds 0-4 by its agent. Not run: the whole `shell`, ct-check.

Checked at bca8aa471 (retired connection IDs): whole `quictls`, `shell/{gone_tls,gone_idle,gone_first,gone,gone_kept,gone_closed,gone_held,
gone_still,gone_home,born_shut,gone_stop,over}`, `cargo test --workspace`, the cheap gates. Not run: the whole `shell`, ct-check.

Checked at ac40c19ff (cl-gone2 6915fb1fb merged; born closed with a `max_ack_delay` under 25 ms excused no more): whole `quictls`,
`shell/{born_shut,born_rtt,gone_lift,gone_idle,gone_stop,gone_tls,gone_held,gone_still,gone_kept,gone,act_ok,over,gone_home,gone_first,
gone_closed}`, `cargo test --workspace`, the cheap gates (`carryovers` red on the `cl-asleep2` roadmap row, as at the base). Not run: the
whole `shell`, five seeds, ct-check.

Checked at e2b65f5e7 (closing packet not first of its datagram, no ACK up to it): whole `quictls`,
`shell/{gone_lead,gone_idle,gone_first,gone_closed,gone_took,home_run,act_ok}`, `cargo test --workspace`, the cheap gates; seeds 1-4 of
`gone_lead`, `gone_idle` by its agent. Not run: the whole `shell`, ct-check.

Checked at 8efc511af (TLS bytes before the closing packet): whole `quictls`, `shell/{gone_lead,gone_first,gone_closed,gone_still,gone_held,
gone_stop,gone_idle,gone_took,home_run,gone_tls,compose,roads,second_out,heard_step,critic::keys,born_shut,act_ok}`, `cargo test
--workspace`, the cheap gates; seeds 1-4 of the changed modules by its agent. Not run: the whole `shell`, ct-check.

Checked at 3913addc9 (`mm-held-close-late`'s last case): `quic/{conn::close,conn::api_impl,streams::send,lifecycle}`, whole `quictls`,
`shell/{heard_again,idled,critic::settled,settled,sent_shut,slept,home_log,gone,gone_tied,gone_pn,born_shut}`, `cargo test --workspace`, the
cheap gates. Not run: whole `quic` here (killed for memory; its agent ran it at 53a9cd5f4), the whole `shell`, ct-check.

Checked at 567237ea4 (the late-close drop). `gone_excused` no longer excuses a drop after a close of our choice that the amplification
limit held until after the connection ended, to a client whose max_ack_delay is not 25 ms, when nobody asked and no number space is used
up. `gone_late` and `gone_latest` pass on seeds 0-4 at rlimit 4; their direct users pass on seed 0; the cheap gates and
`cargo test --workspace` pass (`carryovers.sh` is red on the roadmap's cl-asleep2 row, as at base). Not run: whole crates, seeds of the
other changed modules, ct-check. Still left in that case: a max_ack_delay of 25 ms or none told.

Checked for the late close at any `max_ack_delay`: whole `quic` and whole `quictls` by `quick.sh`, `shell/{gone_late,gone_latest,gone_idle}`,
seeds 0-4 on `gone_late` and `gone_latest`, `proof-callers`, `textgate`.

Checked at 054c96d90 merged (a handshake TLS failed in a datagram of one packet, with ACKs). Whole `quictls` and
`shell/{gone_tls,gone_tls_fed,gone_lone,gone_idle,gone_first,born_shut,gone_lead,gone_late,gone_latest}` pass by `quick.sh`; after three
uncalled or doubled lemmas were taken out, `quictls/qsg::cuts` and `shell/{gone_tls,gone_tls_lone,gone_tls_fed}` again, and `proof-callers`
and `textgate`. `cargo test --workspace` and the other cheap gates pass (`carryovers.sh` red on the roadmap's cl-asleep2 row, as at base).
Seeds 1-4 were run on the three `gone_tls*` modules before the merge (`gone_tls::lemma_there_mad` 7.8M on seed 4). Not run: whole `quic`
and `shell` here, ct-check.

Checked at 1c903d46b (TLS failure whose datagram's first opened packet has ACKs, with packets after it). Its author's `quick.sh` runs on the
changed modules and users are of this same tree; here the cheap gates and `cargo test --workspace` pass (`carryovers.sh` red on the
roadmap's cl-asleep2 row, as at base). Seeds 1-4 on `gone_tls`, `gone_tls_lone`, `gone_lone`, `qsg::heard_one`. Not run: whole crates,
ct-check, seed 0-4 on the other modules.

Checked for one non-mild packet anywhere in the failing datagram: `quick.sh` on `shell/{gone_ended,gone_lone,gone_tls,gone_tls_lone,
gone_idle,gone_took,home_run,client_reset,born_shut,gone_first,gone_lead}` and `quictls/{qsg::cuts,qsg::heard_one,qsg::tls_rtt}`;
`proof-callers`, textgate. `gone_tls_fed` and the quictls lemmas only it used are gone. Not run: a whole crate, ct-check.

Checked at 4334a279a (TLS failure with one ACK, PATH_RESPONSE or retiring packet anywhere in the failing datagram). Its author's `quick.sh`
runs on the changed modules and users, seeds 1-4 and `proof-callers` are of this same tree; here the cheap gates and
`cargo test --workspace` pass (`carryovers.sh` red on the roadmap's cl-asleep2 row, as at base). Not run: whole crates, ct-check.

Checked for the first-datagram case: `quick.sh` on `quic/api_spec::ld_unsent`, `quictls/{qsg::born_rtt,qsg::tls_rtt,rest_run}`,
`shell/{gone_tls_born,gone_idle,act_ok,gone_pn,born_shut,gone_tls}`; seeds 0-4 of `ld_unsent`, `born_rtt`, `gone_tls_born` by
`dev.sh` (dearest: `gone_tls_born::lemma_no_turn`, 74.3% of 8M); textgate, `proof-callers`. No exec code changed. Not run: a whole
crate, `cargo test`, the other cheap gates, ct-check.

Checked at c88264aa7 (a handshake TLS failed in the first datagram, whatever its ACKs). Its author's `quick.sh` runs on the changed modules
and users, seeds 0-4 and `proof-callers` are of this same tree; here the cheap gates and `cargo test --workspace` pass (`carryovers.sh`
red on the roadmap's cl-asleep2 row, as at base). Not run: whole crates, ct-check.

## The closing packet carrying an ACK

The call did all the frames of the packets before the closing one and, of the closing one, those before the one that ended the connection
(`quictls::qsg::heard_lead::lemma_lead_last`, `lemma_around_one`). The estimate before the closing packet is the one that the packet with
ACK frames left (`gone_lead::lemma_call_before`). Recovery's acts up to the closing packet, woven with the packets taken until then
(`gone_ended::lemma_cut_sync`), judge its ACK frames as the acts without recovery's do, for frames of other spaces left this space's packets
in flight where they were (`gone_alike::lemma_frames_kept`, `lemma_no_more`, `lemma_alike`). The period asked is `lasted_for` of the closing
packet (`gone_closed::lemma_by_lasted_for`), no longer of the datagram's first, which an ACK in a later packet can shorten.
`gone_first::lemma_took_why` asks `ended_by` (the unit's side of `ended_first`, `lemma_ended_by`) instead of `ended_first`. No statement of
the master theorem changed and the server did not change.

Checked for the closing packet with an ACK, merged with `phase-cl-goneshut` a2a34b9bf: `quick.sh` on `quictls/qsg::heard_lead`,
`shell/{gone_alike,gone_lead,gone_idle,gone_ended,gone_took,gone_first,gone_lone,gone_closed,woven,home_ack,home_log,gone_tls_lone,gone_tls,
gone_still,gone_held,act_ok,gone_app,gone_stop,gone_late,gone_latest,gone_tls_born,home_end}`; seeds 0-4 by `dev.sh` of `heard_lead`,
`gone_alike`, `gone_ended`, `gone_first`, `gone_lead`, `gone_lone`, `gone_took` (dearest: `gone_lead::lemma_call_close`, 93% of 8M on seed
2); `cargo test --workspace`, the cheap gates. Not run: a whole crate, ct-check.

Checked at 9e3829b77 merged (`closed_led` with an ACK in the closing packet and in one earlier packet of another space). Its author's
`quick.sh` runs and seeds 0-4 are of this same tree; here the cheap gates and `cargo test --workspace` pass. Not run: whole crates,
ct-check. `gone_lead::lemma_call_close` is at 93% of the limit on seed 2.

Checked at ec772c6f6 (a held-back close, the client sending more and the server sleeping after it). Its author's `quick.sh` runs on the new
and changed modules and seeds 0-4 are of this same tree; here the cheap gates and `cargo test --workspace` pass. Not run: whole crates,
ct-check.

Checked at 1d7f6615a (row echo-held-records, step 1 only: `quic` proves at most one sent-packet record carries HANDSHAKE_DONE, and none while it
is owed). `quick.sh` on the changed `quic` modules, `quictls/{api,qsg::tls_tp}` and `shell/home_held`, the cheap gates and
`cargo test --workspace` pass. Not run: whole crates, seeds here, ct-check. The row stays open: the close needs `accounted_by` weaker for one
ground, ruled by the coordinator and not merged (the task forbids weakening the statement; the owner has been asked).

Checked at 935885807 (a handshake TLS failed in a lone 1-RTT packet, complete before the turn). Its author's `quick.sh` runs on the changed
modules and users are of this same tree; here the cheap gates and `cargo test --workspace` pass. Not run: whole crates, ct-check. Open:
`gone_tls::lemma_newborn` is over the limit under `dev.sh SEED=1` (112%), at the base of this step too (`quick.sh SEED=1` passes); being fixed.

`docs/areas/cl-goneshut-close.patch` is NOT applied: the HANDSHAKE_DONE close (side branch at 23b02bb53, against 832e696bc).
It makes one conjunct of `accounted_by` weaker, which waits for the owner's yes: apply it nowhere that gets merged before that.
Its changed modules and main direct users pass on seeds 0 to 4; `ready.sh` was not run and `closes` fails. `git apply` it on a branch at 832e696bc.

Checked at 31264f418: `gone_tls::lemma_newborn` and `lemma_born_mad` are under the limit with margin on seeds 0-4 (42% and 4%; the module's
dearest is `lemma_there_prefix`, about 55%). No `ensures` or rlimit changed. Cheap gates and `cargo test --workspace` pass.

## ACKs in several spaces of the closing datagram (row `goneshut-acks`, part)

Packet by packet, recovery's estimate before a packet of the closing datagram is the one the acts without recovery's give
(`gone_spaced::lemma_spaced_rtt`): an earlier packet of the datagram that acknowledged in another space left this space's packets in flight
(`lemma_space_since`), so the acts judge this ACK frame as recovery did. No statement of the master theorem changed, no server code changed.

Still excused, two ACKs of one space in that datagram (`closed_led`, `closed_by_tls`): `woven::whole_one` gives a connection that a
datagram ended no recovery acts (`put_all`). Only two Initial or two Handshake packets can be such a pair: a 1-RTT packet takes the rest
of its datagram (RFC 9000 §12.2; not looked for as a proved fact).

### What weaving the cut call needs (tried, not committed)

The change itself is one branch in `whole_one`, before the `put_all` one: `else if u is Datagram && ending_unit(old, new, c)` gives
`woven(q.ld, new.slots[c].addrs, false, o, b, xs)`; `lemma_one_strip` needs `lemma_woven_strip` of it. `judged_run::lemma_put_shape` then
needs `!cuts_here(..)` (led, a datagram, `ending_unit`). `scripts/dev.sh` of that (it checks only the nearest users) fails these:

| Fn | What it lacks |
|---|---|
| `judged_run::lemma_life_judged` | `starts_at` of `new.ld` after a cut call (as `lemma_open_starts`, `lemma_end_starts`) |
| `acked_run::lemma_life_named` | `begins_at` of it (as `lemma_open_begins`, `lemma_end_begins`): `Named` steps stop at the closing frame |
| `linked_all::lemma_hushed_life` | `sent_hushed` of the woven acts (as `lemma_hushed_open` with no datagram sent) |
| `placed::lemma_fits_one` | the branch only (`lemma_fits_weave`, `lemma_fits_join`; no new fact) |
| `paths_counted::lemma_life_shut`, `paths_kept::lemma_next_quiet` | the counted and kept clauses over the cut call's `Acked`, `Lost` acts (as `lemma_life_open`) |
| `home_rtt::lemma_life_home`, `home_end::lemma_right_closed`, `home_fired::lemma_due_upto`, `home_room::lemma_roomy_upto`, `home_lasting::lemma_lasting_closed`, `home_used::lemma_shut_met` | each one's invariant over the woven acts of a cut call; the open case takes its facts from `conn_ran`, a cut call gives `conn_cut` |
| `fits_run::lemma_fits_other`, `quits_told::lemma_whole_put`, `shut_ticks::{lemma_whole_put, lemma_next_put}` | a cut branch, or a contract that excludes it and a caller that handles it |
| `gone_kept::lemma_ender_whole` | states `put_all` of the ending datagram. It is what `gone_lead`, `gone_tls`, `gone_first` and `gone_kept` read the closed period from, so their periods have to be restated over the woven acts (`gone_ended::lemma_cut_sync` gives the round trip there) |

The list is not the whole of it: a fn fails only when its own text is checked, so users of the contracts that change come after.
History facts a cut call has already: `gone_ended::lemma_ran_led` (nothing sent) and `gone_took::lemma_frames_mute` (the last packet's first
frames) under `log_cut`; `gone_took::lemma_stands_on`.

Checked: `quick.sh` on `shell/{gone_lead,gone_spaced,gone_idle}` and `quictls/qsg::heard_lead`; seeds 0-4 by `dev.sh` of `gone_lead`,
`gone_spaced` (dearest: `lemma_left_say`, 71.5% of 8M on seed 3; `lemma_call_close` is split, it was at 93%). Not run: a whole crate, ct-check.

Checked at dd2862081 (TLS bytes before the packet, `gone_fed`; a shutdown's close held back, `gone_halt`): `quick.sh` on the new modules,
the changed ones and their direct users (22 modules of `shell`), seeds 0-4 of `gone_{fed,halt,first,lead,stop,held,still,woken,idle}` by
`dev.sh` (every fn under 8M), the cheap gates and `cargo test --workspace`. Not run: a whole crate, ct-check, `closes`, `mutants`; no
run is exhibited that satisfies `closed_halted`.

## A close held back, the state still there after its period (left, for the owner to rule on)

**The reason in step 1 cannot be a packet's** (by the argument under "decided, not proved" above, read, not proved): a packet that gives a
reason comes validated or in a datagram of 1200 bytes, so its close fits. The history stands for a reason that no packet brought, as the
server's being asked to stop (`closed_halted`'s), and `closed_probed`'s may-close arm, which have the same condition on the client.

**History** (one client address `x`, never proved). "A Closed slot is removed before the next clock read" is false: a unit that closes
leaves the slot on the backlog, only a later Pump unit takes it away, and the turns are clock read, due timer, then backlog step or
datagram by turns.
1. The server opens a packet that gives it a reason to close. Its CONNECTION_CLOSE does not fit under three times the bytes from `x`
   (RFC 9000 §8.1), so it does not go. Nothing of ours goes to `x` after it.
2. Turn N reads the clock at or after the closing deadline. The timer unit makes the slot Closed. The turn's other unit is a large
   datagram from `x`: the Closed connection drops it, but `bytes_from` counts it, the connection's IDs still naming it.
3. Turn N+1 reads the clock without waiting, the slot still there. At this read the bytes from `x` include turn N's datagram, so a
   close would fit.
4. A later Pump unit removes the slot (`Gone`).

**Clause met.** `Gone` needs `master::progress::gone_ok`. Its disjunct for a close that could not go is `shut_unsaid`, whose last line is
`last_tick(a) matches Some(t) && !close_fits(h, cfg, l, a, t as nat, to)`: no room by the LAST clock read before `Gone`, here turn
N+1's. There is room there, so `shut_unsaid` fails, and no other disjunct holds (a close never sent does not end a connection for
`end_at`). `gone_excused` excuses it.

**RFC 9000 §10.2**: "Once its closing or draining state ends, an endpoint SHOULD discard all connection state." And: "These states
SHOULD persist for at least three times the current PTO interval as defined in [QUIC-RECOVERY]." The server discards once the period is
over; bytes that arrive after that give it no duty to send.

**Smallest change of words** (in `shut_unsaid`; not made). "and by the last reading of the clock the limit of §8.1 had no room for its
CONNECTION_CLOSE" becomes "and by the first reading of the clock at or past the end of those three PTOs the limit of §8.1 had no room
for its CONNECTION_CLOSE". In the body, `t` is the first `Tick` of `a` whose time is at least
`time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)` in place of `last_tick(a)`; the line above it already says there is one.
**It weakens the statement**: the bytes from `x` only grow, so every history `shut_unsaid` holds of today it still holds of, and it also
holds of the one above, where only bytes that came after the period make room. Read off the code, not run as a test.

**Checked (`closed_early`)**: seeds 0 to 4 by `dev.sh` of `shell/{early_acts,early_facts,early_period,early_view,gone_early,gone_woken,
gone_idle}`. `early_*` are separate modules to keep each proof's context small: with the lemmas in one module they passed alone and
went over 8,000,000 together. `quick.sh` on those and on `shell/{gone_halt,act_ok,gone_first,gone_told,gone_pn}`, `cargo test
--workspace` and `ready.sh`'s gates but `closes` and `mutants` pass. Not run: a whole crate, ct-check; no run is exhibited that
satisfies `closed_early`.

## Gates that earlier hand-overs did not run

`ready.sh`'s gates `conn-view`, `closes` and `mutants` pass on phase-srv-int and failed here (`scripts/quick.sh MODULE` runs none of
them; the hand-overs ran a shorter list of gates).
- `conn-view`: fixed. The generated conn views were stale against `Connection::close_restarted`; regenerated, with
  `lemma_unfold_v_crypto_held_ok` and `sat_ConnApi_open` given their own prover (the first failed, the second went over the limit,
  in the module's shared context).
- Open: `closes` — quictls `QuicServerG::poll_close` has no row in tools/mutants.tsv.
- Open: `mutants` — T1-M1.patch applies only with an offset.
Both are the mutant registry's; this area writes no mutants.

**Checked (`closed_probed`)**: seeds 0 to 4 by `dev.sh` of `shell/{gone_probed,gone_halt,gone_idle}`. Not run: a whole crate, ct-check; no
run is exhibited that satisfies `closed_probed`. `quick.sh` on those three and `shell/act_ok`, `cargo test --workspace` and `ready.sh`'s
gates but `closes` and `mutants` pass (both red as before).

Whole shell crate on the merged tree (seed 0, `scripts/quick.sh shell`): everything proves; `units_g::state::UnitsG::existing` (units_g/dgram.rs, not changed by this work) is over the cap at 8,357,446. Not checked on the base. The transport-close run also saw `ruling.smt_transcript` return unknown on seed 1. Both are open before the merge.
