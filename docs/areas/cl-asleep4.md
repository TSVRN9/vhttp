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

Proved away too (2026-12-29): a closing connection with no close, client stayed, that **took a Handshake packet before the last
packet it took** (`uses_held::hs_early`). `quic` has that path validated (`held::lemma_held_back`: `hs_logged`, `hs_proved`,
`road_ok`), so no such state is met at a clock read at all.

Still asked of this arm:
1. a validated client whose only Handshake packet is the very last one taken, the one that closed the connection. No server bug:
   `rx.rs` `shut_gated_b` validates the path for it (`validate_closed_b` while Initial was live; else it was validated before).
   No ensures says so. What is needed: `quic` keeps, of a closing connection, that a Handshake packet in `rx_log` has
   `hs_path` validated. It can go beside `held::hs_logged` in `conn_inv` (from an open connection it follows from `rec_tied` and
   `hs_proved`; `lemma_hs_kept` needs that no op unvalidates `hs_path`), but the datagram step needs a new ensures of the last
   packet carried from `shut_gated_b` through `took_one`/`dgram_in` to `on_datagram`;
2. one whose client moved: `current_path` is the active path's address only for one that stayed, and `amps_named` ties `bytes_from` to path 0;
3. one over some other way (Closed or Draining, no close), and the spaces a sent close left out (below).

Status 2026-12-29 11:41 UTC: item 1's quic part is written and on side branch `phase-cl-asleep4-road`, not yet Ready: its modules
verify bar a witness lemma's precondition in `conn_vocab/sat.rs`; the `quictls`/`shell` checks have not run.

Ownership (coordinator, 2026-12-29 10:12 UTC): `Wake` of a connection that is not open, and the queued open connection's duties that
rest on work left, are session echofull2's (`phase-cl-queued`). This area keeps every `Close` arm and `owes_wide` of a moved client.

## Open

- `owes_wide` of a client that moved.
- `Close` of a connection that is no longer open and not closed by the client, in a space where it logged no close:
  - the spaces the close datagram leaves out are discarded or have no keys. `quic`'s `close_carries` gives only the
    highest live level (its builder knows all of them, `close_tx`); the shell also has to tie `quic`'s live and keyed
    spaces at the send to `discarded` and `keys_of` of the acts.
  - one that logged no close at all: a first close the anti-amplification limit holds back (`may_send_close` lets it go
    on any later datagram) against `may_answer`, and one that ended without a close.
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
