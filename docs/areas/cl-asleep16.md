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
