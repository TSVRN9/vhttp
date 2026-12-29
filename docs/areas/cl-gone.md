# cl-gone: `gone_ok` of every `Act::Gone` (row e5-deadlines, premise `acts_left`)

Branch `phase-cl-gone`, on `phase-cl-acts2`.

## Proved

| Step | What | Where |
|---|---|---|
| 1 | of a connection to one address that was over once it took a packet (the client's CONNECTION_CLOSE, or a violation seen in that packet): the packet came first of its datagram, nothing had ended the connection before it, it asked for no retirement, and there is no other ground (numbers used up, path asked). It is kept three PTOs from that packet on (RFC 9000 §10.2), the period `end_at` names | `gone_closed::lemma_gone_packet`, from `gone_took` |
| 2 | of a connection to one address that we closed: a close of ours went out, the client had proved its address, and nothing had ended the connection before the last datagram it sent while open | `gone_closed::lemma_gone_ours`, from `gone_kept` and `gone_took` |
| 3 | a client that never proved its address is excused only if the acts show a reason a close of ours would carry and nothing live after it (`shut_said`); an abandoned handshake is proved through the timer | `over_why::lemma_held_said`, `gone_told::lemma_gone_how_said`, `gone_idle` |
| 4 | a connection that a reset ended (`Act::Reset`, RFC 9000 §10.3.1) is excused no longer: `gone_kept`, `gone_took` and `closed_by_packet`/`closed_by_server` set `token_came` aside only `!was_reset`. The unit that added the reset took it from open to draining, and it is kept three PTOs from there, which no datagram moves | `gone_reset::lemma_reset_drains`, `gone::Else::drains` |

`gone_idle::gone_excused` is what `act_ok::gone_left` still assumes: several addresses, or a ground of `gone_else_said` (`end_told`, or `unproved` and `shut_said`) or `failed_shut`, and not
`gone_closed::closed_by_packet` or `closed_by_server`. No statement changed and the server did not change.

## The reset token

A datagram that ends in a reset token and ended nothing as a reset is no excuse any more: `closed_by_packet`, `closed_by_server`, `closed_by_stop`
and `closed_by_tls` lost that condition, and `master::gone_kept` and `gone_took` that disjunct. The one way it could cut a period was a closing
connection that came to drain (docs/rca/2026-12-28-reset-moved-the-end.md). `born_shut::closed_at_birth` no longer asks `!token_came` either. `end_told` keeps `token_came` as a ground of `gone_known`.

The drain's end is `cl-pathact`'s (its 272b6a1ea and ca74cf52e picked here): a closing connection that drains keeps its end (RFC 9000 §10.2.2),
docs/rca/2026-12-28-reset-moved-the-end.md. It replaced this branch's "later of the two ends", which still moved the end.

## Left

- **An end that TLS made** is proved (`gone_tls::lemma_gone_tls`, excuse `gone_tls::closed_by_tls`; in the first datagram too) but for a failed
  handshake where:
  - a packet of the life carried an ACK or a PATH_RESPONSE, or a NEW_CONNECTION_ID that retires (`mild_acts`): so a failure in the client's
    second flight, which comes with acknowledgements. Needed: the round trip the server sampled, from the acts, for a life whose last call
    ran TLS (`born_rtt::lemma_end_rtt` asks `calm`).
  - the client's max_ack_delay, as TLS had read it, is over 25 ms (`tls_failed_at`). The server's probe timeout in the Initial and Handshake
    spaces has no max_ack_delay, `kept_for` of the statement does.
  - the server was asked, or a space's numbers were used up (the excuses `closed_by_packet` sets aside too).
- **A close of ours after a packet that did not end it** (a shutdown): `took_last`, `closed_by_us`, not `ending(take s + 1)`. `lasted_at` proves it;
  `gone_took`'s other disjunct, `lasted_for`, bounds only the shortest period the packet's frames gave. `gone_lift` has to give `lasted_at` when the
  unit that ended the connection began after the packet (`last_word` with `v < n`, gone_kept.rs).
- A close of ours after something else had ended the connection.
- A close held back from a client that had not proved its address. **Proved**: `gone_held::lemma_gone_held` (premises as
  `gone_tls::lemma_gone_tls`, with `gone_took`), excuse `gone_held::closed_held`: the packet of a `may_close` reason was the first of its datagram
  and the last thing an open connection did, no datagram went since, nothing else had ended it, the address was never proved, the client sent
  nothing after that datagram, and `ended_for >= kept_for` for that packet. It takes `shut_unsaid` or `lasted_at` or `waited_at`; that the close did
  not fit is proved from the clock read that held it (`gone::holds_back`), `amps` (what the path counts as sent) and `amps_named` (as received).
  Under it: quic validates the path on a Handshake packet that also closes the connection (`conn/rx_gone.rs`, `validate_closed_b`; RFC 9000 §8.1;
  docs/rca/2026-12-28-close-held-on-the-closing-handshake-packet.md). `gone_excused` does not yet set `closed_held` aside: that is `gone_idle.rs`'s.
  Still excused:
  - a datagram of the client's came after the one with that packet, or the close was held back at first and sent later;
  - a connection that took a probe, or sent anything, after the packet;
  - a close that the server sent to a client that had not proved its address (`closed_by_server` asks `!unproved`);
  - a close held back for a shutdown (`stop_told`) rather than a `may_close` reason;
  - `ended_for` shorter than `kept_for` (a packet whose frames give a shorter period).
- An end by a packet that came behind another of its datagram (needs `woven::whole_one` of cl-quits), or in the first datagram of all, or for what TLS made of it.
- `told_retire`, numbers used up, a path that failed. Read off the code, none of these proved:
  - a failed path at one address: the server still sends PATH_CHALLENGE on the handshake's path to probe the MTU (`conn/cids.rs`,
    `needs_mtu_probe`), so "one address, never asked" is not free.
- **Several addresses** (row mm-rec-paths). Needed of `cl-recpaths`: its `paths_rtt::lemma_paths_told` (step 4 of docs/areas/cl-recpaths.md), that is
  `paths_told(a, s, m)` at every view of an open slot, so that `rtt(h, cfg, l, a, x)` has the `smoothed` and `var` of the recovery path of each
  address `x`; and, of row mm-path-act, that `current_path(h, cfg, l, a)` is the address of quic's active path. From these `home_pto::lemma_pto_is`
  gives the probe timeout that `gone_idle`, `gone_waited` and `gone_closed` read through `three_ptos`.
- **Closed in the first datagram of all** (the slot is born already ending): see the section below.

## What `told_retire` and the numbers would take (read off the code, nothing proved)

- **Numbers used up.** The excuse is `count_of(pkts, k) >= spent_count(k)` (2^31 for 1-RTT), which does not give `spent` (2^31 sent *since the
  largest acknowledged*, or `PN_MAX`). The proof that makes the excuse (quic `numbered::lemma_end_count`) knows more, `v_no_pn(k)`: it would have to
  hand on that, and a shell lemma would have to turn it into `master::spent` (quic's largest acknowledged against `top_named(frames_in)`, and
  for the Initial and Handshake keys packets against `sealed`). Then the excuse goes altogether.
  The shell has only the other direction (`sent_from::lemma_told_next`: `!v_no_pn` gives `!untold`, from `lemma_acked_named`: the largest
  acknowledged is named by a frame). The converse needs every number named to be at most quic's largest acknowledged, which an ACK frame behind
  the error that stopped its packet would break, so that packet's end has to be taken from `end_at` instead.
- **`told_retire`.** `on_new_cid_frame` closes only if the connection is `stranded()`. After a NEW_CONNECTION_ID that breaks no rule one ID at or
  past the floor should always be left, so at one address this looks unreachable; needed is that invariant of `PeerCids` and of `settle_ids` in
  quic, and `gone.rs`'s `retire_end` would then have to say "stranded", not only "the last packet retires".


## Closed in the first datagram

Proved for an end TLS made (`gone_tls::lemma_newborn`) and for a connection closed by its first packet: `born_shut::lemma_gone_born`, excuse
`born_shut::closed_at_birth`, which `gone_excused` no longer takes. The first act is a refusal, a packet with a frame that must close the
connection, or the client's CONNECTION_CLOSE. No open connection has such a first act (`timely::opens_fine`), so the unit that ended it made its
slot, and `lemma_newborn` gives the period there.

The excuse asks nothing of the client's max_ack_delay. The acts up to the first packet have no `Tls` act, so `end_at` counts the default 25 ms, and
the server keeps the state for no less, although it reads a shorter value later in the same datagram: the period is set at the first packet, with the
default (`quictls::qsg::born_rtt::lemma_born_first`: a connection that the datagram closed holds until three PTOs of the initial round trip with
25 ms; one it left open refused nothing and judged all it took, so no first act of those above was in it).

Still excused:
- an end by a later packet of the first datagram, or by what HTTP/3 or a frame after TLS read made of it;
- an ACK, a PATH_RESPONSE or a retiring NEW_CONNECTION_ID in the life (`mild_acts`), and the grounds `closed_by_packet` sets aside too.

Checked for the born-closed and reset-token steps (branch `phase-cl-gone2`): the changed modules on seeds 0-4 under the cap (worst 8.0M or less), `cargo test`,
the cheap gates but `carryovers` (a docs/roadmap.md cell) and `proof-callers` (`amps_named::lemma_named_counted`, `lemma_from_counted`, the step above).

## Numbers used up (open: cl-gone2-dry-count)

"The server was asked" is no longer excused (`gone_excused` asks `!asked_ever`; `gone_unasked::lemma_unfailed`), and no path fails there.
Nothing is excused of a connection `master::spent` speaks of (`gone_excused` asks `!spent`; `gone_ok` takes it itself).

Still excused: a life with `spent_count` packets sent in a space and not `spent`, because `closed_by_packet`, `closed_by_server`,
`closed_by_stop`, `closed_by_tls`, `closed_after` and `closed_at_birth` ask the count below it. Deleting the conjunct fails: the time facts
come from `gone::kept_till`, which lets a Closed connection off its deadline on `spent_all(c.out_log)` (many packets sent, however it
ended), and so do `master::gone_kept` and `gone_took`.

Done toward it (the server changed: docs/rca/2026-12-29-closing-forgotten-for-numbers.md):
- a closing connection that can number nothing sends nothing and keeps its period. `v_close_out` excepts it (`v_pn_dry`); `gone.rs` reads
  an unsent close as held back or dry, the dry one from the send log (`spent_all`, by `numbered`, which `conn_inv` has);
- `kept_till` has no numbers escape. An open connection that a `transmit` closed for its numbers is told by `gone_pn::lemma_dry_ender`
  (its acts have the packets) before `lemma_kept_first` is asked; `gone_tied` and what reads it ask `gone_pn::few`.

What is left: `master::gone_kept` and `gone_took` still take `count_of(pkts, k) >= spent_count(k)`. To drop the conjunct from the six
`closed_by_*` predicates, those disjuncts must give way to `spent` (which `gone_ok` takes itself). For the open end `lemma_dried_spent`
gives it (it asks `one_clock`, to be handed up to `gone_lift`'s and `gone_first`'s lemmas); a closing one dry with its close unsent needs
`spent` too, or a promise of quic's that it sends nothing later.
