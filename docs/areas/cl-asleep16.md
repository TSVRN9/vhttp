# cl-asleep16: `lives_asleep_rest`, after cl-asleep15

Branch `phase-cl-asleep16`, from `phase-srv-int` with `phase-cl-asleep15` merged.

## Done

**`master::close_wanted` asks no close once the end is over** (ruled, RFC 9000 §10.2: "Once its closing or draining state ends, an
endpoint SHOULD discard all connection state"). One conjunct, the negation of `gone_ok`'s first clause:
`!(end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a))`. Witnesses in `critic/close_over.rs`: owed one moment before the
end (`lemma_close_before_end_rejects`), not owed at it (`lemma_close_owed_after_end_rejects`). The critic lemmas that show a close
owed now ask that the end is not over. No server change, and no case left the premise by this alone: it narrows what is owed.

## Checked

Seeds 0-4, in one `cargo verus focus` run per seed (rlimit 4) of `shell/critic`, `critic::{drops, debt, held, clauses, ends, fixed,
close_over, premises}`, `uses_close`, `uses_held`, `uses_rest`, `assembly` and `master::progress`: all pass, the dearest 5.3M
(`critic::debt::lemma_close_debt`, which needs its `hide(end_at)`). `cargo test -p shell`; `textgate`, `proof-callers`,
`conflict-markers`, `stub-gate`, `check-quotes`, `duvet`, `clean-tree`. `carryovers` fails on the roadmap's cl-rulings row, not
touched here. No crate was run whole.

## Item 2, second route: what reading found (nothing tried in proof)

- **The quic guarantee for a processed Handshake packet is already there.** `held::hs_logged` (in `conn_inv`): a `Closing` connection
  with no Initial keys and no completed handshake has a Handshake packet recorded, and then its path is validated. No new clause is
  needed for that.
- **It is false of a Handshake packet refused on opening, and cannot be made true without a change to `master`.** `close_on_error`
  (`conn/rx.rs`) closes and neither discards the Initial keys nor validates the path, which RFC 9000 §8.1 allows ("Once an endpoint has
  successfully processed a Handshake packet ..."). `master::validated` counts `Opened` acts only, so a server that validated there and
  sent its close past three times what came would break `amp_ok`.
- **History that the room argument misses.** The server has sent its flight and used the limit; a short datagram brings a Handshake
  packet that is refused (say, reserved bits set); the server closes and the close is held back. `must_close` is true of the acts,
  so "a close held back is never owed because nothing had to end" does not hold. The deadline route does cover it: once the closing
  period is over, `close_wanted` asks nothing.
- **Closing periods do not differ on `max_ack_delay`.** `quic`'s `pto_max` takes `PacketKind::OneRtt` in every space, as
  `three_ptos` does, and `gone_kept::lemma_pto_left` proves the two read the same `max_ack_delay`. What the first note below says of
  the deadline route ("`quic`'s probe timeout in the Initial and Handshake spaces has none") is not about the closing period; the gap
  left is `gone_tls::tls_failed_at`'s (docs/areas/cl-gone.md, "Left").
- **So item 2 looks cheaper by the deadline:** a `Closed` slot had its timer run out, `gone_kept::lemma_end_late` bounds that deadline
  from below by `kept_for`, and no `quic` or `master` change is needed where `lemma_end_late` applies.

## Item 3, a start

`quic` already fixes the end exactly where the period is set (`Lifecycle::enter_closing`: `now + 3 * pto`). What is lost above it is
`quictls::ends::ended_in` (`>=` only) and `close_body`'s `shut_after`. For a connection with one path `lemma_pto_left` should hold as an
equality, which is the first piece of the upper bound against `end_at(.., true)`.

## Not done, and what each needs (by reading; nothing here was tried in proof)

### 2. `Close` with none sent, client stayed
What the premise still asks, of a slot whose client stayed: a `Closed` one that logged no close. (`Closing` with no close is
`close_held`; one that sent a close is `has_close`; a drained or reset one is excluded.) Two ways to prove it.

- **Deadline** (`quic`'s closing deadline no earlier than `end_at(.., false)`). `gone_kept` and `gone_took` give it for some ends only;
  the list of the others is docs/areas/cl-gone.md, "Left". One of them may be false as stated: `kept_for` has the client's
  `max_ack_delay` in every space, `quic`'s probe timeout in the Initial and Handshake spaces has none (`gone_tls::tls_failed_at`
  asks it to be 25 ms or less).
- **No such run: a close that a violation owes is never held back.** An Initial packet is processed only in a datagram of 1200
  bytes (`taken_ok`, `refused_ok` through it), the server had sent at most three times what came before (the amplification clause),
  and sends nothing but a close after: 3600 bytes of room. So a view that is `Closing` with no close and lacks room
  (`uses_held::lemma_view_short`) has `!must_close`, and what comes later takes nothing in, so `must_close` stays false. No deadline
  is needed. What the proof needs, none of it there:
  1. `must_close(a.push(x)) ==> must_close(a)` for a `still_act` `x` with no close sent (`still.rs` has the forward direction;
     `folds_same` is symmetric);
  2. the unit that took the open connection to `Closing`: its acts with a packet are of `hears`, so a `Datagram` or a `Pump`
     (`gone_kept::lemma_unit_parts`);
  3. that datagram counted in `bytes_from`, and no `Sent` act after its packet;
  4. a datagram under 98 bytes can close by a refused Handshake packet. `quic` validates the path then (`conn/rx.rs`, "RFC 9000
     §8.1: the handshake's path is validated by the Handshake packet that ends the connection too"), but no `ensures` that the
     shell sees says so: a `Refused` act is not in `rx_log`, from which `lemma_view_short` has `!hs_taken`.
  cl-asleep14's note reaches the same room argument for the SHOULD-only reasons.

### 3. `Wake` of a `Closing` or `Draining` slot
`due_at` of an ending connection is `end_at(.., true)`, so the slot's deadline must be no later than it. Only lower bounds are proved
(`gone_kept::lemma_end_late`). The upper one should not meet the `max_ack_delay` gap above (`quic`'s period is the smaller), but needs
the acts' `rtt` at the unit that ended it for every way to end, as cl-asleep15 says.

### 4. `Close` with no packet number left
`phase-cl-joinlives` did not hold cl-asleep14 (6277de602) when this stopped, so it was not merged.
