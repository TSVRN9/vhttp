# cl-asleep4: `lives_asleep_rest`

Takes over from cl-asleep2 (`docs/areas/cl-asleep2.md`, whose last section says what each item needs).

## Done

- A path the client comes back to, or the timer falls back to, short of its 1200-byte probe, gets it
  (`docs/rca/2026-12-28-probe-owed-on-a-path-come-back-to.md`). For the timer's case `conn_step_on_timeout`'s "the
  timer starts no challenge" had to become "at most one, on the path fallen back to" (`conn_paths_timer`).
- An open connection owes no `Close` at any clock read (`shell::uses_close::lemma_open_no_close`), and
  `uses_rest::lives_asleep_rest` no longer asks for it.
- An open connection of a client that had not moved owes none of `uses_rest::again_owed`: what was sent once, and
  that every packet decided is counted (cl-close-asleep's `queued.patch`). It first needed recovery's queue empty;
  cl-lostq proved that no record waits there at any clock read (`settled::clocked_ok`, row moves-lost-queue closed,
  merged from phase-srv-int e1526eb95), so the condition is gone and nothing is left open about that queue.
- `unshown`'s packet counts leave out what `master::spent` says (`docs/rca/2026-12-28-unacked-numbers-excuse.md`;
  the 2^32 unacknowledged numbers tried there were wrong, `quic` refuses at 2^31 before any acknowledgment).

- An open connection of a client that had not moved owes no `Challenge`, the second one of 1200 bytes included: it
  follows an answered one, and such a client sent no PATH_RESPONSE (`uses_rest::lemma_no_wide`). No invariant over
  the run was needed for it.
- A connection the client closed owes no `Close` (`gone::peer_end`, `shut_owes::lemma_shut_ending`), and one that logged
  a close in a space owes none in that space (`shut_owes::closed_in`, `lemma_close_sent_in`).

## What `lives_asleep_rest` still asks

A duty owed at a clock read must be `keeps` (queued, for what a clock read uses; a due timer, for what waits for time).

| Arm | Duties | Who |
|---|---|---|
| open connection: what rests on work left, a client that moved | sent ones | here / recpaths |
| `owes_wide` of a client that moved | `Challenge` | here |
| `Echo`, `Done` with all records in use | | echofull |
| `NewId` | | newid |
| no longer open: `Close` in a space it logged none in, and with no close sent, but for `uses_held::close_held` | `Close` | here |
| no longer open: `Wake` | `Wake` | here |
| no longer open, shows no end and is `unshown` (`told_retire`, `token_came`, packet counts, `asked_path`, `went_still`) | all, and what a clock read uses | goneids (`told_retire`, for `gone_ok`); rest here |

Proved away here (2026-12-28): of a connection that is no longer open and shows its end, is ending, lapsed or without a path by its acts, or is not `unshown`, only `Wake` and `Close` are asked.

## `Close` with none logged (narrowed, `uses_held`)

No server bug: a first close held back by the anti-amplification limit stays owed and goes on the first poll after datagrams,
undecryptable ones too, raise the limit (`closing_packet::a_held_back_first_close_goes_later`).

Proved away (2026-12-29, `uses_held::close_held`, out of `lives_asleep_rest`): of a connection that closes with no close sent, whose client
stayed at one address until the clock read and has not proved it (`!master::validated`), and to which no more than 2^64 - 292 bytes went, no
`Close` is owed: `quic` found the path short of 292 bytes of budget (`gone::lemma_clock_holds`), and the path counted as sent what the acts
sent (`amps`) and as received no less than `master::bytes_from` (`amps_named`), so `master::may_answer` is false. (The bytes side is the
absurd case that `quic`'s saturating count leaves: it is a side condition of the exclusion, the statement is unchanged.)

Proved away too (2026-12-29): a closing connection with no close, client stayed, that **took a Handshake packet, the one that
closed it included** (`uses_held::hs_taken`). `quic` has that path validated (`held::lemma_held_back`), so no such state is met at
a clock read at all. The part new in `quic`: `took::hs_ok`, a Handshake packet processed is recorded or, if it closed the
connection, `hs_path` is validated (`took_one`, `dgram_in`), kept by every operation in `held::hs_logged`
(`rx_gone::shut_gated_b` validates for it, and where the Initial space was gone an earlier packet had, `timers::lemma_hs_before`).
No server bug.

Proved away too (2026-12-29, `uses_held::lemma_unproved`): a closing connection with no close whose client stayed, `validated` by the
statement or not. It took no Handshake packet (above), so no act opened one (`lemma_hs_told`, `pkts_told`), and a client that stayed
sends no PATH_RESPONSE: the statement does not call it validated either. So the whole case "closing, no close sent, client stayed" is out
of the premise (the bytes side condition above still stands).

Proved away too (2026-12-29, `uses_held::space_out`), whether a close went or not, in any phase, for a client that moved too: no `Close`
of 1-RTT before TLS says the handshake is complete, none of Handshake once it did, none of Initial once it did or a Handshake packet was
taken (`master::space_done` and the `hs_complete || tls_over` of the 1-RTT debt, read off the slot's own TLS state).

Proved away too (2026-12-29, `shut_owes::lemma_shut_ending`, `resets::quiet`): of a connection that drains with no close of its own, the client
closed or reset it (RFC 9000 §10.3.1: `drain_told` has the `Act::Reset`), so it is `closed_by_them` and owes no `Close`, moved clients included.

Still asked of `Close` on a connection that is not open:
1. Initial or Handshake before the handshake is complete, or 1-RTT after it, with no close logged in that space, on a connection that is
   - closing with no close sent, whose client moved (`current_path` is the active path's address only for one that stayed, and `amps_named`
     ties `bytes_from` to path 0), or
   - Closed, or Draining with a close that never went (reset while closing), with no close sent, or
   - after a close: Handshake where `quic` had no Handshake keys as it sent. It does not go the way Initial did, by `quic` alone:
     `quic` knows of the keys by the Handshake bytes TLS wrote (`hs_keyed`), and `quictls` keeps only the converse of what is needed
     (`wrote_ok`: bytes written, so keys installed). Needed, none of it proved: TLS's record has secrets only with Handshake bytes sent
     (`wire.hs`, `wire.tx_h`); `quic`'s copy of those bytes is the record's also once the connection is no longer going (`v_tls_going`
     says it of a live one, and the keys are installed before the bytes are written); and a close without a Handshake packet, so a
     connection with no Handshake bytes, gets none afterwards.

**`lives_asleep_rest` is false for one kind of run: `Close(Handshake)` after a ClientHello we refuse. Needs the owner's ruling**
(2026-12-29; test `quictls/tests/server_g.rs` `bad_tp_closes_in_initial_only`; the duty read off the definitions, not machine-checked).
The client's first datagram carries a whole ClientHello whose transport parameters are invalid. TLS answers in one call with PeerParams,
ServerHello, the Handshake secrets, the flight and the 1-RTT secrets (`tls::flight::theorem_flight_order`). `quictls` refuses at the first
event: no ServerHello goes, no Handshake keys are installed, and the close is one Initial packet. The statement reads TLS's answers
(`keys_of`), so `close_wanted(Handshake)` holds at the next clock read (`must_close` by `broken`'s transport parameter arm, no close logged in
the space, not `space_done`), and `may_answer` holds after a 1200-byte datagram. The pre-check that refuses the whole batch (bytes left
unread at the key change, `trailing_initial_bytes_pv`) is the same case.
The server does what the RFC asks: §10.2.3 wants a Handshake close where the client may have Handshake keys, and it cannot without a
ServerHello. `close_wanted`'s own comment says as much ("the client has the keys, or gets them from the handshake bytes sent"); its formula
does not ask it. Two ways out: (a) the owner makes the formula ask it (a Handshake close is wanted only once a Handshake or ServerHello byte
went) - a narrower demand, so not ours to make; (b) the server installs the Handshake keys and queues the flight on a refusal too, and
sends a Handshake close nobody can read - no statement change, a change of `quictls`' apply step. Neither is done.
(b) looked at again (2026-12-29, read off the code, nothing built). The RFC does not forbid it (§10.2.3: "a server SHOULD send a
CONNECTION_CLOSE frame in both Handshake and Initial packets"; MAY use a lower level). On the transport-parameter refusal it looks open:
`on_secrets(Handshake)` and `on_send(Handshake)` before `on_params`, in `apply_events` (the bytes must go in while the connection is Open:
`quic` queues nothing afterwards, and knows of the keys by them, `hs_keyed`). On the bytes-left-unread refusal it is not: `on_secrets` of the
Handshake level requires the client's Initial CRYPTO bytes consumed (RFC 9001 §4.1.3's invariant, `qsg/apply.rs`), which is what failed
there, and `key_changes` promises that its refusal installs nothing and leaves `keys` and the log as they were. (b) would weaken those, so it
is not done, and doing the first path alone would leave the statement false and narrow nothing: **(a) is what covers both runs.**
The other runs of `Close(Handshake)` after a close (the batch applied) are unproved, not known false.

**Initial after a close: not asked any more** (2026-12-29, `uses_initial`). `close_carries_at` now says an Initial packet goes while that
space is in use and the handshake is not complete (RFC 9000 §10.2.3; the code already did this). `held::hs_logged` keeps of every connection
that a close went without an Initial one only where the handshake is complete or a Handshake packet came (`close_first`), and either ends what
the statement owes of the space. So no `Close(Initial)` is asked once any close went, in any phase, moved clients too.

**Draining with a close that never went: it happens, and the server is right** (2026-12-29, `quic/tests/closing_packet.rs`
`a_reset_drops_a_close_held_back_on_a_new_path`). A closing connection whose first close the amplification limit holds back, on a path the
client moved to, takes a Stateless Reset, drains, and never sends it. RFC 9000 §10.2.2 and §10.3.1 forbid sending there, so no server change.
The statement needs none either, and no ruling: it excuses a `closed_by_them` connection, and `reset_ok` does not ask the connection to be
open. It is the server's account that records `Act::Reset` only for an open one (`exact::reset_now`). The work, not started:
quictls promises a closing connection that drains only `token_told` (`resets::drained_by`), so it first has to promise `reset_told` there;
then `said_acts` records the `Reset` for Closing too, with `client_reset`, `own_reset`, `reset_out`, `drain_told`, `h3_run` and `closed_h3`
following. Once that holds, every Draining connection is `closed_by_them` and owes no `Close`, spaces left out included.

Tried (2026-12-29), stopped, no code changed. Two obstacles:
1. `quic` cannot promise `reset_told` for a closing connection from `conn_inv`: the frames and connection IDs it reads it off are tied (`rfc_conn::q_tied`)
   while the connection is open only. Dropping `lemma_reset_told`'s `Open` requirement fails at its `assert(peer_tied(..) && rets_tied(..))`. Needs a clause of
   `conn_tied` for `Closing` (each ID held was given by a received frame and not retired), kept by every operation; `used_sent` already holds in every phase.
2. In `shell`, `gone_reset::lemma_reset_drains` says the unit that ended a connection with a `Reset` took it from open to draining, which would be false;
   `gone_lift::why_state` and `gone_first` read it.
Recording the act changes no statement text, but other clauses then apply to that life: `master::gone_kept` and `gone_took` lose the excuse
`token_came && !was_reset` (`master/gone.rs`), `errors.rs` allows `NO_ERROR` through `closed_by_them` and lifts `must_close`'s demand, and
`sent.rs` forbids any later send (`after_theirs`, `!was_reset`).

`quic` itself puts a close in every live space (`lifecycle::close_spaces`: all live ones until the handshake is complete, then 1-RTT);
`close_carries_at` promises the highest and the Initial one. So item 1's last case is a gap in the promise, not in what the server does.

Ownership (coordinator, 2026-12-29 10:12 UTC): `Wake` of a connection that is not open, and the queued open connection's duties that
rest on work left, are session echofull2's (`phase-cl-queued`). This area keeps every `Close` arm and `owes_wide` of a moved client.

## Open

- `owes_wide` of a client that moved.
- `Close` of a connection that is no longer open: what is left of it is listed above.
- RFC 9000 §10.2.3: before the handshake completes the server sends no 1-RTT CONNECTION_CLOSE (SHOULD). The master
  statement does not owe one there (`k is OneRtt ==> hs_complete`), so no premise rests on it. A tried fix
  (`c6c041f8c` on `phase-cl-asleep4-close1`, quic only) does not reach the wire: quictls forgets the 1-RTT keys of a
  connection neither complete nor open, and its entry points ensure it (`v_one_rtt_forgotten`, RFC 8446 §6).
- That a connection quic ended for running out of numbers is `master::spent`; `master::gone::end_told` still has the
  loose count.
- The queued connection's duties that rest on the work left.
- `shut_silent::unshown`.

## `unshown`'s `told_retire` arm (row left open; no server bug shown)

quic's silent end (`conn/cids.rs` `strand_active`) is reachable by legal frames: the client repeats a
NEW_CONNECTION_ID it sent, with Retire Prior To raised, and the only ID left was used on a path not validated
(`stranded.rs` `a_repeat_that_retires_the_last_id_of_a_validated_path_ends_the_connection`). Silence is right there:
no validated path has an ID to send with (RFC 9000 §9.5, §10), and `master::no_path` says the same, so no fix.
A new (not repeated) frame cannot strand: it brings an unused ID (read off the code, not proved).

Dropping the arm needs `no_path` proved at that end. It does not follow as things are: an address the client proved
and the server's bounded path table forgot may still have an ID of the statement's (`cid_for`), though the server has
no path to it. A narrower arm ("the last packet's frame repeats a sequence number already received") is the next step;
it needs quic to say that a connection closed by retiring had every entry used, and that its received IDs are frames of
`rx_log`, carried through `quictls` and `shell::gone`.

## Checked

Seed 0: the whole `shell` crate (before the `Challenge` step: its module and direct users); `quic` and `quictls` by changed module and direct users only. Tests of quic, quictls
and shell; textgate, proof-callers, duvet, check-quotes. Not run: five seeds, `verify.sh`, mutants.

The `ending or lapsed or without a path` part of that exclusion (`done_for`) is convenience only: `owes` is false there by the debts' own `live`, so the premise is equivalent with or without it. The run facts are in `end_shown` and `!unshown`.

Seeds 1 to 4 of the modules changed since phase-cl-asleep3 (at 53bb82ffc): all pass, largest 7.16M (`shell::resting::lemma_again_duties`, seed 1).
