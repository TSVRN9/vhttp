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
connection that came to drain (docs/rca/2026-12-28-closing-period-moved-by-a-reset-token.md). `born_shut::closed_at_birth` no longer asks `!token_came` either. `end_told` keeps `token_came` as a ground of `gone_known`.

**At the merge, keep `cl-pathact`'s drain (a34efbb58, docs/rca/2026-12-28-reset-moved-the-end.md), not this branch's.** Theirs leaves a closing
connection's end as it was (RFC 9000 §10.2.2: "the endpoint uses the same end time"). This branch keeps the later of that end and three PTOs from the
reset, which still moves the end later and is wrong by the same sentence. Their `shut_went`/`shut_now` (the end unchanged from Closing, and
`lifecycle::lemma_moved_end_rejects`) imply this branch's clause (no earlier end), so nothing of ours is added to theirs.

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
- A close of ours to a client that had not proved its address, or after something else had ended the connection.
- A close that really was held back from a client that had not proved its address. No drop is newly excluded yet. It needs `shut_unsaid`
  (where the close is for a `may_close` error or a stop) and its `!close_fits`. Done for it:
  - quic validates the path on a Handshake packet that also closes the connection (`conn/rx_gone.rs`, `validate_closed_b`; RFC 9000 §8.1),
    so `close_fits`, which counts every Handshake packet opened, no longer says a close fits that quic holds
    (docs/rca/2026-12-28-close-held-on-the-closing-handshake-packet.md).
  - `amps_low::slot_low` bounds what path 0 counts from below in Closing views too.
  - `amps_named::lemma_named_counted`: from a life's first address, `bytes_from` is at most what the server gave it (`recv_by`).
    `amps_named::lemma_from_counted`: so at most what path 0 counts. Neither has a caller yet (`scripts/proof-callers.sh` says so).
  Still needed, neither written:
  - quic: a Closing connection that has not sent its close has no room for one (`sent + CLOSE_DATAGRAM_MAX > 3 * received` on path 0). A
    datagram received after the last transmit restores room, so the shell also has to know that a transmit was asked for since.
  - shell: what path 0 counts as sent is at most `master::bytes_to` for that address (the twin of `amps_low`, for sends).
  - For `unproved` to mean "no Handshake packet at all", `api_spec/held.rs`'s `hs_logged` has to cover the closing packet too.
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

Still excused:
- a client whose max_ack_delay is under the default 25 ms (`closed_at_birth` asks 25 ms or more). The acts up to the first packet have no `Tls` act,
  so `end_at` counts the default; the server keeps three of its own PTO, with the client's value, which is then shorter. Before the handshake is
  confirmed the PTO has no max_ack_delay at all (RFC 9002 §6.2.1), so that is a question for the statement, not a server bug.
- an end by a later packet of the first datagram, or by what HTTP/3 or a frame after TLS read made of it;
- an ACK, a PATH_RESPONSE or a retiring NEW_CONNECTION_ID in the life (`mild_acts`), and the grounds `closed_by_packet` sets aside too.

Checked for the born-closed and reset-token steps (branch `phase-cl-gone2`): the changed modules on seeds 0-4 under the cap (worst 8.0M or less), `cargo test`,
the cheap gates but `carryovers` (a docs/roadmap.md cell) and `proof-callers` (`amps_named::lemma_named_counted`, `lemma_from_counted`, the step above).
