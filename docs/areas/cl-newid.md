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

Left in the premise, of `NewId`:

- **While a redraw is armed** (a draw was refused; a repeat of 8 random bytes). `debt` excuses these by `id_draw_repeated`, but proving that
  needs the history form of the refusal, which fails in a corner: the draw that clashes and the ID it clashes with come from the two pools of
  one turn's `Rand`, which the excuse does not cover (neither "drawn before this turn" nor "another place of the same pool"). No server reaches
  it but by an 8-byte collision. To close: the excuse widened to the whole `Rand` event (needs a ruling), or the premise kept as it is.
- **A queued connection**, and one without room to send (`may_go`) or spent.

So `NewId` is in the narrowed premise's excuses and not in `master::lifted`, which reads the acts alone and cannot say "no redraw armed".

`api_spec::conn_vocab::unfold` fails on `lemma_unfold_v_crypto_held_ok` since the merge of `phase-cl-rulings2`, with and without this
branch's changes (a generated lemma whose text did not change).

Checked at b406c485f: quick.sh (seed 0) on the changed modules and their direct users, cargo test, textgate, deps-gate, escape-gate, stub-gate,
proof_callers, sc_conn_view --check. Not run: seeds, whole crates, ct-check, prepush, mutants.
