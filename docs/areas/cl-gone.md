# cl-gone: `gone_ok` of every `Act::Gone` (row e5-deadlines, premise `acts_left`)

Branch `phase-cl-gone`, on `phase-cl-acts2`.

## Proved

| Step | What | Where |
|---|---|---|
| 1 | of a connection to one address that was over once it took a packet (the client's CONNECTION_CLOSE, or a violation seen in that packet): the packet came first of its datagram, nothing had ended the connection before it, it asked for no retirement, and there is no other ground (the reset token of a connection that no reset ended, numbers used up, path asked). It is kept three PTOs from that packet on (RFC 9000 §10.2), the period `end_at` names | `gone_closed::lemma_gone_packet`, from `gone_took` |
| 2 | of a connection to one address that we closed: a close of ours went out, the client had proved its address, and nothing had ended the connection before the last datagram it sent while open | `gone_closed::lemma_gone_ours`, from `gone_kept` and `gone_took` |
| 3 | a client that never proved its address is excused only if the acts show a reason a close of ours would carry and nothing live after it (`shut_said`); an abandoned handshake is proved through the timer | `over_why::lemma_held_said`, `gone_told::lemma_gone_how_said`, `gone_idle` |
| 4 | a connection that a reset ended (`Act::Reset`, RFC 9000 §10.3.1) is excused no longer: `gone_kept`, `gone_took` and `closed_by_packet`/`closed_by_server` set `token_came` aside only `!was_reset`. The unit that added the reset took it from open to draining, and it is kept three PTOs from there, which no datagram moves | `gone_reset::lemma_reset_drains`, `gone::Else::drains` |

`gone_idle::gone_excused` is what `act_ok::gone_left` still assumes: several addresses, or a ground of `gone_else_said` (`end_told`, or `unproved` and `shut_said`) or `failed_shut`, and not
`gone_closed::closed_by_packet` or `closed_by_server`. No statement changed and the server did not change.

## Left

- **An end that TLS made** is proved (`gone_tls::lemma_gone_tls`, excuse `gone_tls::closed_by_tls`; in the first datagram too) but for a failed
  handshake where:
  - a packet of the life carried an ACK or a PATH_RESPONSE, or a NEW_CONNECTION_ID that retires (`mild_acts`): so a failure in the client's
    second flight, which comes with acknowledgements. Needed: the round trip the server sampled, from the acts, for a life whose last call
    ran TLS (`born_rtt::lemma_end_rtt` asks `calm`).
  - the client's max_ack_delay, as TLS had read it, is over 25 ms (`tls_failed_at`). The server's probe timeout in the Initial and Handshake
    spaces has no max_ack_delay, `kept_for` of the statement does.
  - a token came, the server was asked, or a space's numbers were used up (the excuses `closed_by_packet` sets aside too).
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
- `told_retire`, a reset token, numbers used up, a path that failed. Read off the code, none of these proved:
  - a token datagram that ended nothing as a reset (`token_came` and `!was_reset`): the connection was not open, and §10.3.1 counts its draining period anew.
  - a failed path at one address: the server still sends PATH_CHALLENGE on the handshake's path to probe the MTU (`conn/cids.rs`,
    `needs_mtu_probe`), so "one address, never asked" is not free.
- **Several addresses** (row mm-rec-paths). Needed of `cl-recpaths`: its `paths_rtt::lemma_paths_told` (step 4 of docs/areas/cl-recpaths.md), that is
  `paths_told(a, s, m)` at every view of an open slot, so that `rtt(h, cfg, l, a, x)` has the `smoothed` and `var` of the recovery path of each
  address `x`; and, of row mm-path-act, that `current_path(h, cfg, l, a)` is the address of quic's active path. From these `home_pto::lemma_pto_is`
  gives the probe timeout that `gone_idle`, `gone_waited` and `gone_closed` read through `three_ptos`.
- **Closed in the first datagram of all** (the slot is born already ending). What a proof needs, none of which there is yet:
  - quictls: `lemma_one_heard` (qsg/heard_one.rs) speaks of `receive_step`; an accept (`accepted_ok`: `accept_datagram_step`, TLS's step,
    settle) needs its own, giving the new connection's `v_pto_spec` with no round trip sampled and the peer parameters TLS had then, and the
    closing deadline.
  - gone_kept.rs: `lemma_ender_who`, `lemma_ender_read`, `lemma_ender_like`, `lemma_end_late` all require a slot before the ending unit
    (`run[m].slots.contains_key(c)`); born analogs from `lemma_born_shut`.
  - master: a `gone_took` that speaks of act 0 (`took_last` asks `0 < s`), then `gone_lift`'s transport of it to the lives.

## What `told_retire`, the reset token and the numbers would take (read off the code, nothing proved)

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


## The first datagram: what the proof has to rest on (read, not yet written)

Done for an end TLS made (`qsg/born_rtt.rs`, `gone_tls::lemma_newborn`); what follows is of a close that a frame or the server made.

The kept time is `kept_for` of the life's acts (`rtt` of its path, the client's `max_ack_delay`); the slot keeps `3 * v_pto_spec()`. For a slot
that ended from open, `gone_kept::lemma_pto_left` ties the two through the slot before the unit (`counts_seen`). A slot born closed has none:
`home_rtt::home_at` speaks of open slots only. So, in order:

1. quictls: after `accepted_ok` (`quic::api_spec::pipe_step::accept_mid`, then TLS's step and `settle`), loss recovery has no RTT sample (nothing
   was sent) and `peer_tp` is what TLS learned. Nothing in `qsg/cuts.rs` or `heard_one.rs` covers accept; they begin from an open connection.
2. shell: `home_slot`'s `sync` (or just `rtt` and `their_mad`) for that slot, whatever its phase (`home_new.rs` does it for one born open).
3. shell: born-closed forms of `lemma_ender_who`, `lemma_ender_read`, `lemma_ender_like`, `lemma_end_late`, from `lemma_born_shut`.
4. shell: the relation of the server's own lives for act 0, beside `gone_took` (which asks `0 < s`).

Done so far (proved, seeds 0-4; none of it narrows `gone_excused` yet):

- 1: `quictls::qsg::born::lemma_born_rtt` (on `quic::api_spec::ld_born::lemma_unsent_rtt`): an accepted connection's recovery has sent nothing
  and has the initial round trip, open or closed.
- 2, the statement's half: `shell::born_rtt::lemma_mute_rtt`: so has `master::rtt` of acts that sent nothing ack-eliciting.

- 2, the rest, for a connection that took the client's parameters or whose client names no more than 25 ms: `born_rtt::lemma_born_pto`,
  three of the slot's PTO are at least `three_ptos` of acts that sent nothing ack-eliciting.

Left of 2 is a server bug (read in the code, no run shows it yet). `quictls::qsg::events::apply_checked` closes with PROTOCOL_VIOLATION (RFC 9001
§4.1.3: unread data below a level whose keys TLS gives) before any event is applied, `PeerParams` too, so the closing period is three PTOs of
25 ms although TLS told the client's `max_ack_delay`. The mend needs a way to hand the parameters to the connection that does not itself close it
(`on_peer_params` would close with TRANSPORT_PARAMETER_ERROR for refused ones, and `batch_stop` gives PROTOCOL_VIOLATION precedence), before
`key_changes` shuts. Then 3 and 4.

3, in part: `born_gone::lemma_born_kept_view` (and `lemma_born_period`, `lemma_born_kept_first`): a slot born closing or draining is kept, at every
view since, until three of its PTO from the datagram that made it. With `born_rtt::lemma_born_pto` that is the born form of `lemma_end_late`.

Left before `gone_excused` can be narrowed for these (none proved):
- a slot born `Closed` (only by a retirement in its Initial packets, which no rule allows): `born_gone` asks Closing or Draining;
- that a connection born closed has not taken the client's parameters, or took ones of 25 ms or more (`lemma_born_pto`'s hypothesis);
- the lives: that the acts of such a connection say it was born closed (for `a[0] is Refused`: `idled::lemma_born_unmoved` and `unbroken`), and the
  transport to the drop (`gone_lift::lemma_why_told` takes it; `lemma_kept_else` asks a slot before the ending unit).

For the born-closed case still (nothing of it narrows `gone_excused` until all is there, since a narrowing needs a fact of the server's own lives):

- the accept-level `v_peer_mad_spec() >= their_mad`, for `born_rtt::lemma_born_pto`. Both closes that skipped the parameters are mended; no
  invariant yet says there is no third.
- a slot born is not `Closed`. `ends::call_over` does not give it: it allows `Closed` after `resets::last_retires`, which asks only that the last
  packet logged name a retirement. It takes the fact that accept reads Initial packets alone, and that NEW_CONNECTION_ID in one is refused.
- the lives: show from the acts that the connection was born closed, and carry `born_gone`'s end through `woven` to the drop (the born forms of
  `lemma_kept_else` and `lemma_end_late`, then of `gone_lift` and `gone_first`), which is `gone_took` for `s == 0`.
