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

- A draw that leaves an ID short arms the redraw `REDRAW_WAIT` later (RFC 9000 §5.1.1; no busy loop).
- A connection that holds the IDs it wants owes none by the history (`shell::id_quiet`).
- `lives_asleep_rest` asks `NewId` only of an open connection short of an ID (`uses_rest::full_duty`, `lemma_full`): one that holds all
  it wants owes none, queued or not. No room and spent packet numbers need no excuse: a duty that is owed can go (`able`).

Left in the premise: `NewId` **of a connection short of an ID**.

### The server's change for it (2026-12-29, ruled by the coordinator)

`RETIRE_CONNECTION_ID` and the completion of the handshake only arm the redraw, due at once; `on_timeout` alone draws, where it is due. So
one connection's draws of a turn come from one pool, and `quic` says again what a draw that left an ID short was refused
(`conn_paths::v_short_refused` on `on_timeout`; `quictls::redraw::lemma_short_timeout`). The replacement goes out in the same turn
(`server::serve_again`). The quic tests run the due timer after the handshake completes.

### Why `NewId` still cannot leave the premise (read off the code, not shown by a run)

Checked at b406c485f: quick.sh (seed 0) on the changed modules and their direct users, cargo test, textgate, deps-gate, escape-gate, stub-gate,
proof_callers, sc_conn_view --check. Not run: seeds, whole crates, ct-check, prepush, mutants.
The table that draws are held against also holds each client's original destination ID, which the client chose. A draw that equals one is
refused by the shell, not by the connection, and `id_draw_repeated` does not count it: it takes an ID drawn in an earlier turn or at another
place of the same pool. `master` counts it as bad luck for `moves` (`id_known` has `odcid`; `unlucky`), not for `asleep_ok`.

1. A client's first datagram names the 8-byte ID x, and its connection stays.
2. Turn T, no timer due at its start, so the timer's pool is not drawn. Its datagram, for c, holds RETIRE_CONNECTION_ID; c arms the redraw.
3. The OS drew x in the second range of the timer's pool. `serve_again` sees the part is not fresh and leaves c's due timer.
4. At the next clock read c owes `NewId`, and no draw since it was last heard from repeated anything.

No order within the turn closes it: drawing that pool whether or not a timer is due needs more such collisions than the spares (13), not
none. Either the statement excuses it (a turn since the client was last heard from was `unlucky`, as `moves` does; then the server draws the
pool in every turn), or the premise keeps it.

### The run invariant for the rest (in work, ordered by the coordinator 2026-12-29)

Aim: `lives_asleep_rest` asks `NewId` of an armed connection only in the case above, named alone (a draw of the timer's pool since the client
was last heard from held an ID a client chose). The owner is asked about that case; nothing of `master` changes.

For an open connection short of an ID: a draw since last heard was refused a real repeat, or that case, or its datagram of this turn has armed
a redraw that is not yet drawn. The last holds only inside a turn.

1. quic, done: `v_short_refused` on `on_timeout`; `on_datagram` arms at `now`; new `v_due` (short and open: redraw due) and `v_due_kept`, a
   conjunct of `cids_kept`, `conn_cids_by` and the `on_handshake_complete` step, so every call but `on_timeout` keeps a due redraw due.
2. quictls, done: `redraw::lemma_short_timeout`; each `lemma_armed_*` but the timer's now gives `v_due_kept` too; `lemma_armed_receive` also
   gives that a datagram with a packet (`rx_of_kp(..).0.packets.len() > 0`) leaves `v_due`. A pump takes no frame.
3. shell, done: `redue::lemma_due`: at every view of a run, an open connection short of an ID has its redraw due, or a timer unit refused its
   draw and no datagram with a packet has reached it since. No turn information is used.
4. Session newid2 (2026-12-29), the two things the narrowing to a due redraw needed, done:
   - *heard by the log.* `v_due_kept` says too that a longer `rx_log` leaves the connection due; `redue::heard` is that the unit made
     `rx_log` longer. `quictls::redraw::lemma_short_timeout` gives that the timer's step logs no packet.
   - *no ID from a datagram.* `conn_step_pass`/`on_datagram` and the completion issue no ID (`cids.issued_g` kept, in `v_due_kept`), so an
     ID of a turn is drawn by the timer alone (or at birth). Ruled: the exact fact, no excuse widened.
5. Left, in this order:
   - *IDs by the history.* Every ID of a slot not born in this turn was drawn before the turn, or is a candidate of the turn's first pool.
   - *fresh at the timer.* A timer unit's four IDs are none the slot has (needed for one case: a first-run ID and a second-run one at one
     position of the pool). To be proved in `units` from `fresh_pool`/`part_fresh` and the table.
   - *refused and unheard owes none.* `redue::lemma_due` + the two above give `id_draw_repeated`; a heard packet is an `Act::Opened`
     only if `rx_log` grew (`rx_pkts == got_pkts(log)`). Then `uses_rest` asks `NewId` only of a redraw due at the clock read.
   - *due at a clock read.* It was left unserved by `serve_again` (part not fresh) since last heard: needs that fact carried in the run
     from `server.rs`. A clash with a drawn ID is excused; with a client's original DCID it is the case named above, left to the owner.

### The odcid case: built (2026-12-29)

Relayed by another session: the owner approved that a draw matching a client-chosen ID excuses, and ruled "live connections only" (the first
DCID of a life `alive` at that draw, this connection's included: all the server's route table refuses). No RFC sentence asks more.

- `master::progress`: `client_id_drawn` (same turns as `id_draw_repeated`), `may_leave` (only `Duty::NewId`), `asleep_ok_in` (`asleep_ok`
  among all the lives).
- `master`: `accounts` asks `life_ok_in`, and `chances` does not count a turn that may leave the duty. `debt`, `owes`, `asleep_ok` and
  `life_ok` read as before; what `life_ok` asks apart from waits is named `life_acted`.
- Critic: `silences::lemma_unmatched_draw_no_id_rejects` (a server late after draws that matched nothing, a gone connection's ID included, is
  refused); `busy::lemma_never_answered_rejects` now asks `none_left` of its stretch.

`life_ok` implies `life_ok_in`, so the server's proof stands unchanged: the premise `lives_asleep_rest` does not yet use the new case.

To close the `NewId` arm, left:
- *IDs by the history.* Every ID of a slot not born in this turn was drawn before the turn, or is a candidate of the turn's first pool.
- *fresh at the timer.* A timer unit's four IDs are none the slot has. To be proved in `units` from `fresh_pool`/`part_fresh` and the table.
- *refused and unheard owes none.* `redue::lemma_due` and the two above give `id_draw_repeated`; an `Act::Opened` comes only if `rx_log`
  grew (`rx_pkts == got_pkts(log)`).
- *due at a clock read.* `serve_again` left it unserved since last heard: that fact is to be carried in the run from `server.rs`. A clash with
  a drawn ID is `id_draw_repeated`; with a live client's first ID, `client_id_drawn` (check the table drops that ID with the life).
- *the excuse.* `lives_asleep`/`moves` ask `asleep_ok_in`, `uses_rest` excuses `NewId` as a whole, and `full_duty` goes.

Checked at 99520e003: quick.sh on seeds 0-4 on the changed modules (`shell/master` among them; `api_spec::conn_step` holds only specs), seed 0 on the
other 71 modules that name `accounts`, `life_ok`, `chances` or `asleep_ok`, cargo test, the text gates, mutants.sh check. Not run: whole crates, mutants,
ct-check, ct-binary, interop, gate-demos.

Done since (Ready 011523675): `drawn_pool` says two ranges hold the same bytes only where two candidates of the pool do (`pool_repeats`), so two
equal draws of one timer are a repeat as `id_draw_repeated` counts it.

Next brick, from reading only: a refused timer draw gives `id_draw_repeated`. It needs each ID of `ever_spec` to be a draw of the history
(`ever_spec` is `issued_g` where `reset_inv`'s log is fresh, as `units_g::qsg_needs` shows inside a unit; `turn_lives::lemma_drawn_known` dates a
draw; `unlucky::lemma_held_drawn` has the same-turn split for a dropped datagram).

### Session newid3 (2026-12-29)

Done:

- `shell::new_ids::lemma_ids_before`: an open connection past its handshake holds only IDs drawn before the turn, or of the turn's first pool.
  A connection the turn's datagram opened has not completed its handshake (`quictls::qsg::born_unkeyed`).
- `shell::new_ids::lemma_refused_repeats`: a refused timer draw repeats an ID or token drawn before the turn or of the same pool
  (`new_ids::repeats`, the body of `id_draw_repeated` at that turn).
- For them: `unit_turn` of a timer asks `routes_held` and `timer_fresh` (its four draws are new to the table; `server.rs` proves it);
  `conn_inv` and `conn_step_on_timeout` say `local_cids.issued() == issued_g`.

- `shell::new_ids::lemma_unheard_repeats` (done): a slot refused a draw by a timer and not heard since is `id_draw_repeated`.

- `uses_rest::lemma_waiting` (done): a connection short of an ID that was refused a draw and not heard from since leaves the
  premise (`waiting_duty`, `new_ids::short_refused`; every short one whose redraw is not due is such, `redue::lemma_due`).
  `lives_asleep_rest` asks for `NewId` only where the redraw is due and no refusal was since the last packet: the slot
  `serve_again` skipped.
  Pitfall met: an `assert` that cannot be proved (`run_ok` under `reveal(told_ok)`, which holds only `server_ok_run`) showed as
  `rlimit` at 150%, never as a failed assertion.

Left then, done by newid4 (below): the skipped slot and the excuse.

Checked at 6344f8472: quick.sh on seeds 0-4 on the changed modules (quic `api::conn`, `conn::bridge`, `conn::api_lemmas`, `conn::api_impl`,
`api_spec::conn_vocab::sat`; quictls `redraw`, `qsg::ops`, `qsg::born_unkeyed`, `qsg::born_rtt`; shell `theorem`, `compose`, `server`,
`new_ids`, `redue`, `master_proof`, `turn_lives`, `units`, `gone_tls`, `units_g::impl_units`), the direct users with dev.sh on seed 0,
cargo test, the text gates, mutants.sh check. Red and not of this branch: carryovers and the requirements ratchet (shallow clone). Not run:
whole crates, mutants, ct-check, ct-binary, interop, gate-demos. `shell::gone_tls::lemma_over_grown` sits at 94.5% on seed 0.

Checked at c2ba8a209: quick.sh on seeds 0-4 on shell `new_ids`, `uses_rest`, `assembly`, `uses_hs`, cargo test, textgate,
proof-callers, mutants.sh check. Not run: as above.

Checked at 023034510 (the `Deferred` record): dev.sh on every shell file that names `Deferred` (408 verified), seeds 0-4 on
`server::serve_again` and `server::lemma_left_due`, cargo test, textgate, proof-callers, mutants.sh check (U2-M1 re-offset). Not run:
quick.sh over the whole list of `unit_step`'s users (all of shell; it runs out of memory). `shell::ended::lemma_end_initial` sits at
93.5% on seed 0.
73a4b82f8 (the condition narrowed to the second part): dev.sh on every shell file that names `Deferred`, seeds 0-4 on
`server::lemma_left_due`, textgate, proof-callers, mutants.sh check.

For the excuse of a redraw left due: a client's ID of a connection opened by the same turn's datagram is in the table but not
`alive` at the draw, so the lemma must use that the touched slot, short, was not opened by this turn (one datagram a turn).

### Session newid4 (2026-12-30): `NewId` of a short connection leaves the premise

- `server::serve_again` records a redraw left due (`Unit::Deferred`, `redue::noted`) and every turn leaves that record
  (`redue::turn_left`, proved of `server::halves`).
- `redue::marked`: at a view, each open connection short of an ID has its ground (`grounded`): refused a draw and not heard from since
  (`unheard_since`), or left due and recorded in a turn since which it was not heard from (`left_by`). It is part of the schedule
  (`fair::woven_at`, `moves::woven_at_ok`), kept by each unit, turn and `Server::stop` (`marks`).
- `left_id::lemma_left_told`: a record gives `id_draw_repeated`, or `client_id_drawn` (a live client's first ID, one of the same turn's
  datagram included). `uses_rest::lemma_short` then has what `may_leave` allows, which `lives_asleep` asks for already; its critic is
  `critic::silences::lemma_unmatched_draw_no_id_rejects`.
- `lives_asleep_rest` asks no `NewId` of an open connection short of one (`uses_rest::short_duty`). `waiting_duty` is gone.

Still asked of `NewId`, each a gap (open):

- **At the last clock value** (`last_now == u64::MAX`): `redue::wait_over` is false there, no timer says a wait is over, so no record
  and no ground. 584 000 years of microseconds.
- **A connection that holds the IDs it wants and whose client moved**: `full_duty` (so it stays) excuses only one that had not moved
  (`stayed_till`), as `rested_duty`, `queued_duty` and `again_owed` do for every other duty: the history's loss recovery is followed on one
  path (`home_*`). To drop it: quic holds that every ID issued is waiting, in flight or acknowledged (as `ld_set::waits_held` has of
  RETIRE_CONNECTION_ID), with no word of the path.
- **A connection no longer open** that shows none of its end, is not `done_for` and is `shut_silent::unshown`: of the others only `Wake`
  and `Close` are asked since batch 13.

Merged batch 13 (`163c3f857`): `redrawn.rs` stays gone (`redue` has its place). Batch 13's `Unit::Told` issues no ID and leaves its
connection not open: `redue::lemma_unit_due`, `lemma_unit_issued` and `marks::lemma_aside_unit` take it, `server::datagram_step` says it
issues nothing (`others_hushed` in place of `flushed::others_kept` for `marks::lemma_half_noted`, since the told connection changes too).
`quictls::redraw::lemma_armed_reset` says a reset opens no connection again.

Changed on the way, for the budget or a seed: `gone::lemma_over` (its one unit split off), `server::work_rest` (`work_sent`),
`left_id` (the view of a redraw left due), `id_draw_repeated` (now `last_heard` and `repeated_since`, the same text).

Checked after the merge: quick.sh on every module that differs from `163c3f857` and on `gone_tls` (`quic api_spec::conn_step` has no
fn to check), dev.sh on the shell ones together, seeds 0-4 with dev.sh of the fns the merge changed (`server::datagram_unit` 99.3% and
`tell_sweep` 98.1% at their worst), cargo test of quic, quictls and shell, the text gates, mutants.sh check. Before the merge, dev.sh on
seed 0 also ran on the 124 shell modules that import a changed one; not rerun since. Not run: whole crates, verify.sh, mutants,
ct-check, ct-binary, interop, gate-demos. doclint, carryovers and the requirements ratchet were red before the merge and not of this
branch; not rerun.


### Session newid5 (2026-12-30): two of the three cases

- **A moved client that holds the IDs it wants** (`full_duty`): quic already held that every ID issued is carried or acknowledged once
  (`ld_set::set_held`, `conn_out`), so no new invariant. The shell's use of it was read on one path only; it is now said on any path
  (`moved_ids::lemma_marked_kept`, `lemma_theirs_any`, `lemma_unwanted_at`; `home_owed::lemma_tied_any`, `home_held::lemma_record_tied`,
  `home_unit::lemma_told_log`). A connection with no NEW_CONNECTION_ID waiting and wanting none owes none wherever its client went.
- **The last clock value**: the server armed `u64::MAX`, which is none armed, for a redraw due at once
  (docs/rca/2026-12-30-redraw-armed-at-the-last-clock-value.md). `arm_due` arms `u64::MAX - 1` there, `v_due` and `redue::wait_over` say
  armed and due, `redue::marked` and `turn_left` hold at every clock read, and `short_duty` names no clock. Decided: a draw refused at the
  last value waits for no timer (`REDRAW_WAIT` later is none), as no later moment exists; the excuse is `unheard_since`.
  A timer unit leaves no redraw due at any clock (`quictls::redraw::lemma_short_timeout`: the connection's `on_timeout` leaves its timers
  later, and h3's pump keeps `redraw_at`), which is what `wake::redraw_calm` carries through the turn.

Still asked of `NewId`, each a gap (open):

- **A moved client's connection with a NEW_CONNECTION_ID waiting to be sent**: needs the path side, that the acts' room to send on the
  path followed means quic has nothing unsent (`uses_rest::fit_tied` has it as antecedent only; recpaths8's and asleep11's).
- **A connection no longer open** (asleep12's and asleep13's).

Checked for the first case (`e5663c30e`): quick.sh on `moved_ids`, `id_quiet`, `home_owed`, `home_held`, `home_unit`, `home_new`,
`uses_rest`, `rest_held`, `rest_echo`, `assembly`, `home_retires`, seeds 0-4.

Split for the rlimit (`server`): `datagram_unit` (99.3% of the limit) hands its reasoning after the datagram to `lemma_datagram_done`,
`tell_sweep` (98.1%) to `lemma_sweep_done` with a narrower tally lemma (`wire::lemma_tally_quiet`), and `part_work` (8.79M on the base) wraps its
two calls (`unit_atom`, `sent_atom`, each returning one opaque predicate) with the rest in `lemma_part_whole`.

Checked for the second case and the splits (`6c3428cc5`): quick.sh, seeds 0-4, on `quic/api_spec::conn_paths`,
`conn_vocab::sat`, `conn::{api_impl,bridge,rx,tls}`, `quictls/{redraw,cids}`, `quictls/qsg::{apply,feed,keychg,kp,ops,pump}`,
`shell/{dropped,fair,marks,moves,new_ids,redue,server,units,units_g::impl_units,uses_rest,wake,wire}`.
