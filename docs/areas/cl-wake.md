# cl-wake: the deadlines of a connection, exactly (E3, E5)

Rows mm-wake-backoff and e5-deadlines. Follows [cl-r7](cl-r7.md).

| Piece | State |
|---|---|
| `due_at` and `gone_ok` with the PTO's backoff (MM-180) | turned round by cl-falsify: no backoff, in the server either (docs/rca/2026-12-26-idle-timeout-that-never-comes.md) |
| the closing period of a connection that ended within a packet: `ended_for` | done (MM-181, MM-182, docs/rca/2026-12-26-closing-packet-cut.md) |
| a life's last wait: `waits_open` in `woken_by` | done (MM-183): of a connection that nothing had ended the wait has its bound, though it did nothing after |
| the clock's last value in `times_up`, `waited_at` | done (MM-184): no clock read is it (`clock_ok`, `lemma_clock_low`), so the ground is gone |
| how long a connection is kept that ended by itself: `gone_kept` in `recovery_proved` | done (MM-185) of a life with one address (`gone_kept.rs`, `gone_tied.rs`) |
| the same of one that ended for a packet it refused | done, in `gone_kept` |
| the same of one that ended for the last packet it took: `gone_took` in `recovery_proved` | done of a life with one address, if the packet was its datagram's first and TLS had not been called since the last datagram sent (`gone_took.rs`, `gone_first.rs`) |
| a Handshake packet that ends the Initial space ends the backoff: `ends_initial` in `kept_cut` | gone with the backoff itself (MM-186, docs/rca/2026-12-26-closing-packet-cut.md) |
| how long one is kept that ended for a later packet of a datagram, or with TLS called | open: row e5-deadlines (1) |
| `waits_until` by the round trip when the challenge was sent | done: a bound, and `Act::Path` says that the server went back (docs/rca/2026-12-28-wait-given-by-the-clock.md); that a run writes that act is row mm-path-timer |

## How long an ended connection is kept

`gone_kept`: the last thing an open connection did was to send, it heard nothing after, and its state is gone. Then there is a point after which it did nothing an open connection does, and from the time of that point to the
drop there are three PTOs (RFC 9000 §10.2), without the backoff of the probes; the first CONNECTION_CLOSE, if it is later among the acts, went out at that same time, unless §8.1 held it back. Without the last part a server could call the
last word before a long silence the end, close after the silence, and forget the connection at once. The other ways out are the time that was up (`waited_at`), the client's reset token, no packet number left, and a path that was asked for.

The proof, from below:

1. quictls: `ended_in` (the call that ends a connection gives the period its end, three PTOs from the call), `undisturbed` (a call that heard nothing leaves that PTO), and every call's step says that recovery is where its history led (`conn_ld_ok`).
2. `gone_kept.rs`: the unit of the run that ended it (`lemma_ends_unit`); it heard nothing (`lemma_none_heard`), so the PTO is that of the life's acts (`lemma_end_late`); `gone.rs`'s `kept_till` carries the end of the period to the drop.
3. `gone_tied.rs`: a clock read finds a closing connection with its close sent or held back, and one that drains or is over sends nothing (`Else.mute`), so the close is of the turn that ended it (`lemma_tied`); `lemma_lift_kept` joins them.

`gone_took`: the last thing an open connection did was to take a packet, the first that was processed of its datagram; and its state is gone. Then the same three PTOs passed since that packet, by the PTO that some first frames of
it left (`ended_for`), and the first close went out then. A packet that has the client's connection IDs retired (`retire_prior_to` above 0) is excused: with the last of them gone there is nowhere to send, and the connection is over at once.

1. quictls, `qsg/heard_one.rs`: the call that ended the connection and took one packet did the steps of its first frames and no other that a frame decides (`took_first`), and TLS and the client's parameters stand where they stood.
2. `gone_took.rs`: what those frames made of the round trip is what the acts say of the packet cut there (`lemma_left`, `lemma_left_kept`).
3. `gone_first.rs`: the packet is the first act of the unit that ended the connection (`lemma_first_act`), so 1 and 2 give the PTO (`lemma_first_pto`), and `gone_lift.rs` the rest, as above.

`critic/gone.rs` refuses the server that forgets a connection right after its response (`lemma_hasty_kept_rejects`, a history) and one that closes and forgets, or closes late (`lemma_forgot_soon_rejects`); and one that forgets soon after the last packet it took (`lemma_took_soon_rejects`).

## Left of `woken_by`

A wait that the connection did not outlive has no bound where the acts before it have a ground of `gone_else`. One of them is there in every handshake: before a packet follows the client's first
Handshake packet, a close may have been held back by the amplification limit (`unproved`), and the acts do not show a close that was not sent. So the last wait of a client that left in its handshake has
no bound (row e5-deadlines).
