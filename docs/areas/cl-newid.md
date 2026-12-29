# cl-newid

Row owes-lift, items (3) NewId and (7) Retire.

## Done: Retire (7)

`master::lifted` takes `Duty::Retire` as it is; `retires_said` is gone. No change of the server.

- quic holds that each RETIRE_CONNECTION_ID that waits for its acknowledgement is in a 1-RTT packet in flight, or in one detected whose report waits
  (`ld_set::waits_held`, in `conn_held::held`).
- `master::retires_out`, the excuse of `owes_retire`, counts the IDs with such a frame on its way, neither acknowledged nor lost (`flies_with`), so what the
  server holds waiting excuses the next one. An ID sent again after an older packet was acknowledged counts (RFC 9000 §5.1.2: "allow for sending and
  tracking"). `critic::drops::lemma_retirement_unsent_rejects`: with every earlier packet acknowledged or lost, the next one is owed.

## Open: NewId (3)

Read off the code, not shown by a run. `id_draw_repeated` excuses the server while a draw since the client was last heard from repeated an ID or a
token. `issue_cids` runs when the handshake completes, on each RETIRE_CONNECTION_ID and on a timer, so a datagram after a refused draw draws nothing:
the excuse ends and the ID is still owed.

Tried: `issue_cids` at the end of `on_datagram_body_b` (`cl-newid-issue-on-datagram.patch`, not applied; it does not verify). The budget fits
(`c_dgfix`), and 11 of the body's clauses hold of the state after it (`lemma_issued_after`). Seven do not as written: `conn_frames_judged` and `took_all`
say the state after the datagram is the state after its packets (`rxq_of(new) == rxq_of(v)`, `rx_same`), which issuing an ID ends; `streams_rx`,
`rs_left`, `rx_steps`, `crypto_came`, `error_ends` were not looked into. So the change rewords public ensures of `ConnApi::on_datagram` and what reads
them in h3s, quictls and shell.

## The server's change (2026-12-28)

A datagram now draws: `Connection.redraw_at` is armed at the end of `on_datagram` while IDs are short (RCA
docs/rca/2026-12-28-owed-id-waits-after-a-refused-draw.md), and the shell serves the slot's due timer after the datagram, in the same turn
(`server::serve_again`, `Units::spare`). `NewId` is not in `master::lifted` yet.

Rulings:

- The redraw is a timer of the connection: it is one of `timers_later` and `next_timeout`'s terms (RFC 9000 §5.1.1, "SHOULD ensure"). The text of
  `next_timeout`'s and `on_timeout`'s ensures is as it was; `on_datagram`'s gained one clause, every other op's frame keeps `redraw_at`.
- `fair::work_end` no longer asks that a timer was due at the turn's start before the work's connection's timer runs again: the work arms one.
- `x_two` and `x_half_max` have `x_spare`, four table lookups, and the second half's timer also in a turn with none due. `x_turn` is as it was.
- `conn_sat_open`'s "leave the view as it is" ops are shown at `zu` with no redraw armed.

## To lift NewId

- quic: every ID issued is waiting, in flight or acknowledged (as `ld_set::waits_held` has of RETIRE_CONNECTION_ID).
- The server: a slot short of IDs has its redraw armed, or a draw since the client was last heard from repeated one. `serve_again` leaves a due timer
  unserved only where its part of the pool is not four new IDs (`part_fresh`), which is such a repeat; a stopping server's step takes no datagram.

Checked at 8ea373394: quick.sh (seed 0) on the changed modules and their direct users, cargo test, the gates, ct-check. Not run: seeds, whole crates.

## Two places where the statement refused a lawful server (closed)

The owner ruled both on 2026-12-28 (relayed by the reviewing session; `cb67daabd`, the change of `84c86fd30`):

1. **The lifetime cap** counts every ID sent (`seqs_issued(frames_out) < ISSUE_CAP_LIFETIME`), not those kept.
2. **A repeat within one draw** excuses, as one of an earlier draw does (`id_draw_repeated`).

## Where the lift stands (2026-12-29)

Done:

- A short open connection always has a redraw armed, at every view of every run (`shell::redrawn::lemma_armed`). A draw that leaves an ID
  short arms it `REDRAW_WAIT` later (RFC 9000 §5.1.1; no busy loop).
- A connection that holds the IDs it wants owes none by the history (`shell::id_quiet`).
- `lives_asleep_rest` asks no `NewId` of a connection not queued, open, with room to send and no redraw armed (`uses_rest::unarmed_duty`).

`lives_asleep_rest` asks no `NewId` of a connection queued or not (`uses_rest::unarmed_duty`, `lemma_unarmed`). No room and spent packet
numbers need no excuse: a duty that is owed can go (`able`).

Left in the premise: `NewId` **while a redraw is armed**, that is, between a refused draw and the retry that succeeds.

### The corner, and the run that keeps it (2026-12-29, read off the code)

Excusing that needs: a refused draw is `id_draw_repeated`. Equal bytes across a turn's two pools are kept apart already (an earlier note here
said otherwise): a datagram's pool is redrawn where it meets the route table, which holds what the timer's unit issued, and the part the timer's
second run draws from is checked against the second pool (`units::clashes`). Left: two different IDs whose reset tokens are equal. The excuse
takes equal tokens only against an ID drawn in an earlier turn or at another place of the same pool.

Arming a redraw later where a call drew (instead of at once) does not keep a connection from both pools of one turn:

1. Turn T, connection c open, handshake complete, short of an ID, a timer of it due.
2. The timer's unit: `on_timeout` issues x, drawn from the first pool; the poll puts x in the table.
3. The same turn's datagram, for c, holds RETIRE_CONNECTION_ID. `issue_cids` draws y from the second pool (rx_frames): y != x, token(y) == token(x).
4. y is refused. x was not drawn before T and is no candidate of y's pool, so `id_draw_repeated` is false, and `NewId` is owed at the wait.

For the owner, either: a RETIRE only arms the redraw and `on_timeout` draws only where it is due (then a connection's draws of one turn come from
one pool), a server change not made; or "another place of the same draw" in the excuse means the whole `Rand` event of the turn. The run needs a
collision of 16-byte HMAC outputs.

So `NewId` is in the narrowed premise's excuses and not in `master::lifted`, which reads the acts alone and cannot say "no redraw armed".

`api_spec::conn_vocab::unfold` fails on `lemma_unfold_v_crypto_held_ok` since the merge of `phase-cl-rulings2`, with and without this
branch's changes (a generated lemma whose text did not change).

Checked at b406c485f: quick.sh (seed 0) on the changed modules and their direct users, cargo test, textgate, deps-gate, escape-gate, stub-gate,
proof_callers, sc_conn_view --check. Not run: seeds, whole crates, ct-check, prepush, mutants.

Checked at 8920aca8d: scripts/dev.sh on every changed module on Z3 seeds 0 to 4 (145 runs, all ok, none at 90% of the cap), quick.sh on the modules of
this step and their direct users. Not run: whole crates, so no seed gate of a crate; ct-check, prepush, mutants; cargo test since 6b9f7e436
(proof-only changes).
