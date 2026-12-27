# cl-closed: what a connection that is no longer open owes

For item (1) of row `owes-lift` and the part of row `moves-lift` on a connection no longer open.

## Proved

`shut_owes::lemma_shut_ending`: at any clock read, a slot whose connection shows its end (`end_shown`) leads a life that is `master::ending` by its
acts until that read, loss recovery's acts among them or not. So it owes no duty that needs a live connection. It shows its end by a CONNECTION_CLOSE
that it sent (`closed_sent`), a packet it took with the client's (`peer_end`), or by draining with no close of its own (`quiet`).
`drain_told::lemma_told_upto` is the last: without the client's close, a drain so has an `Act::Reset` in its life (the converse of `client_reset`).
`moves::lives_asleep` no longer says that of these three; `soon::lemma_owes_open` takes it from the lemma.

## Not proved

A connection that is not open and shows no end, by how it left Open:
- Closing, or draining, with its close held back and none sent (less than `CLOSE_DATAGRAM_MAX` may be sent): `may_answer` is false then. `lapsed` needs
  `may_close` besides, or `must_close` makes it `ending`; a close for what `broken` has and `must_close` has not (a SHOULD) is in neither. Read off the
  definitions, not shown by a run.
- Closed by a timer (idle, handshake deadline, a failed path), with no ID left to send with, or with its keys spent. `lapsed`'s idle arm reads `idle_at`,
  which `gone_waited` relates to the server's timer only for a client that stayed at one address.

And of item (1) of `owes-lift` still: `Duty::Close` of an `ending` connection (a close in each space whose keys there are), `Duty::Wake`, and the waits of
an Open connection whose acts give a reason why it might be over (`end_known`). For the last, `resting`'s proof needs only that the slot is open at the view:
`open_then` is how `rests` says so of acts, and a disjunct "or the connection was in fact open" is what the lives cannot say.

## Checked at the handovers

Seed 0 of the whole shell crate; the changed modules and their users on seeds 0-4; the workspace tests; textgate, proof-callers, rfc-quantity, check-quotes,
duvet, carryovers, requirements. Not run: `prepush.sh`, a whole five-seed run, ct-check, ct-binary, gate-demos, mutants.

At the second handover (the drain case): `quic`, `quictls` and `shell` whole on seed 0; `quictls::ends` and the changed shell modules and their users
on seeds 0-4 (`drain_told::lemma_unit_as` is at 80% of the cap on each); the workspace tests and the same cheap gates. The same were not run.
