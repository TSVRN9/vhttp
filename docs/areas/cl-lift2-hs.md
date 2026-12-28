# cl-lift2-hs: the handshake duties of row owes-lift

## Done
`master::lifted` has Duty::Crypto before the handshake is complete also for a byte never sent while other CRYPTO data is out, as long as nothing can
hold it (`crypto_unheld`, master/rests.rs): 256 bytes or more of the level were never sent, and no ACK frame received names a CRYPTO packet of it.
That is the server's first flight before the client's first ACK of it. The statement (`asleep_ok`) is unchanged; `lifted` only speaks of more, and
`critic::rests_begun::lemma_waited_unasked_rejects` takes any `under_way` duty, so it refuses a server that sleeps on such a byte.

- quic: `ctx_sound` also says that a live Handshake context is flushed, has no flow control and holds at most `CRYPTO_SEND_CAP`;
  `crypt_kept::lemma_hs_fresh`: with nothing due and `FLOOR` bytes unsent, the client acknowledged some byte.
- shell: `home_crypto::lemma_byte_unheld`, `lemma_low_named`.

At every clock read, slept or not (`uses_hs::lemma_hs_done`; the premise `uses_rest::lives_asleep_rest` leaves it out as `hs_settled`): an open
connection whose client had not moved (`stayed_till`), queued or not, owes no duty of `under_way`: no probe of the Handshake space, and no CRYPTO byte that
loss recovery does not keep back (`byte_free`):
- its queue holds no packet found lost, and if it holds any the table of packets sent has fewer than 992 (`home_crypto::rec_free`); and
- the queue is empty, or the byte was sent before, or nothing can hold it (`home_crypto::byte_lets`: `crypto_sent`, `crypto_unheld`).

The polls before the clock read ended (`polls_end`), and the run cut there is one of the history as it was. quic: a packet that waits in recovery's queue
and is not lost was acknowledged by a step (`crypt_kept::lemma_queue_acked`), so a byte in it is not owed.

## Found: the premise is false while recovery's queue is not empty (row moves-lost-queue)
Read off the code, not shown by a run. A turn takes one datagram or one step of the backlog, and such a step takes one record from recovery's queue
(`pump_rec_b`). While the queue holds a packet found lost nothing goes but a probe (`cwnd_gate`). So:
1. The server's first flight has CRYPTO data in Handshake packets 0 to 4, and all of them went. The client's Handshake ACK names only packet 4.
2. The turn that takes it finds 4 acknowledged and 0 and 1 lost (packet threshold 3). Three records wait in the queue, and the connection is in the backlog.
3. The next turn reads the clock with the queue not empty. By the acts, packet 0 is lost, no other packet has its bytes and a full datagram may go: `Duty::Crypto` is
   owed. `moves::keeps` counts only what was received as in hand of the backlog, so `lives_asleep_rest` (and `moves::lives_asleep`) refuse this lawful run.
The bytes go once the queue is worked off, a turn or two for each record. A wait is not concerned: nothing is queued then.
Mend: the server, not the statement (`keeps` is not to be widened): a clock read must not leave a lost packet waiting in recovery's queue, for
instance by working the queue off in the turn that fills it, within that turn's bounds, or by letting data that other loss did not touch go while a
record waits, as RFC 9002 §7.6.2 allows. Neither is designed yet. It is no matter of the handshake alone: a stream's lost bytes are held the same way.

## Left
- The duties of `under_way` at a clock read when the client had moved: a datagram that named the connection came from another address, though before the
  handshake is complete the connection opens no packet of it. The acts are at home all the same (`early_home`: `homebody`); but every `home_*` lemma asks
  `home_rtt::stayed`, whose second half is of every datagram that came for the life. It has to ask that only of those the connection took.
- A byte never sent once a CRYPTO packet was acknowledged, or with fewer than 256 left. quic may hold it behind 4 short pieces or 64 ranges
  (`SendStream::lemma_new_held`). `able` has no such excuse, so it needs a ruling and a `kept_back` of CRYPTO frames. The proof then needs of quic,
  for the Handshake context, what `streams::told` has of a stream: each of the 4 places holds a piece that was sent as a frame (`cuts_said`), and a
  byte whose acknowledgement recovery reported is `ackd` (`tx_known`). `conn_crypt` has only the other direction (`low_heard`).
- Before the client's first Handshake packet: CRYPTO data of the Initial level (the CRYPTO lemmas are of the Handshake level only); the duties where
  `master::bytes_from` leaves room though the datagrams the acts opened or refused do not (`heard_room`; row owes-pathless keeps the two apart).
- `due_at` dates an unanswered packet by `time_of(h, a.take(i))`, which is 0 for a life's first act: for the first Initial the statement asks the
  wait to end by time 0, so `first_ack_by` has only later ones. Needs the statement or `time_of` looked at.

## Before the first Handshake packet (`early`)
A path counts at least the bytes of the datagrams its life was given (`shell::amps_low::lemma_lows_upto`), so `lifted` has, at a wait, the probes and
Handshake CRYPTO data (`home_first`) and the wakes for an Initial ACK and the Initial and Handshake probe timeouts (`home_first_wake`).

## Checked
quic and shell whole on seed 0 (`scripts/quick.sh`; dearest `quic::conn::Connection::rewrite_stale` 7,524,521 and
`shell::critic::goodbye::lemma_period_over` 7,816,231, neither edited here; not measured on the base). The cheap gates of prepush.sh. Not run: seeds 1-4
of the changed modules to the end, `cargo test`, ct-check (no exec code changed), mutants.

Handed over at 2b88dd4f9940e0e475cee6df7e893c0cc695abba (uses_hs merged; cheap gates textgate, carryovers, requirements, proof-callers, check-quotes pass on it).

## Stopped here (usage limit)
Done: everything above, merged and pushed. On the merged tree: `scripts/quick.sh quic` passed (before the last three docs commits, which change no code),
and `scripts/dev.sh` passed on the merged clock-read and amplification modules before the starved-datagram fix and the wake duties were merged in.
NOT checked: `scripts/quick.sh shell` on the final tree (stopped before it reported), quictls whole, seeds 1-4 of the merged tree, `cargo test`.
No `Ready` for the final tree: run those first. The last checked handover is 2b88dd4f9 (gates only; see above).

WIP, next step:
1. `scripts/quick.sh shell` on the head; if `closed_h3::lemma_apps_upto` goes over 8M (a worker saw it in a batch run), see whether the base does too.
2. `scripts/quick.sh quictls`, `cargo test --workspace`, `scripts/rlimit-seeds.sh` for quic and shell.
3. Then the open items under Left, and rows moves-lost-queue, owes-pathless, unlucky-too-wide.
