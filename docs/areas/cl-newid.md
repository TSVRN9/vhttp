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

Left in the premise: `NewId` **while a redraw is armed**.

### The server's change for it (2026-12-29, ruled by the coordinator)

`RETIRE_CONNECTION_ID` and the completion of the handshake only arm the redraw, due at once; `on_timeout` alone draws, where it is due. So
one connection's draws of a turn come from one pool, and `quic` says again what a draw that left an ID short was refused
(`conn_paths::v_short_refused` on `on_timeout`; `quictls::redraw::lemma_short_timeout`). The replacement goes out in the same turn
(`server::serve_again`). The quic tests run the due timer after the handshake completes.

### Why `NewId` still cannot leave the premise (read off the code, not shown by a run)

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
4. Left, and what the reading of it showed (2026-12-29 12:35 UTC). The narrowing to make first: with a refused and unheard connection shown to
   owe nothing, `uses_rest` asks `NewId` only of one whose redraw is due at the clock read (the skip case, the client's ID in it). No turn fact
   is needed for that. It needs two things that are not there:
   - *heard by the acts.* An `Act::Opened` comes from the connection's log (`exact::heard_next`), in a datagram's unit or a pump that refeeds
     the stash; `redue::heard` reads the datagram's packets. So quic/quictls are to say "a longer `rx_log` leaves a short connection due", and
     `heard` is to be said over the log.
   - *the draw by the history.* `id_draw_repeated` wants the clashing ID drawn in an earlier turn or elsewhere in the same pool. An ID issued
     earlier in the same turn from the work's pool is neither: at unit level nothing says a datagram's unit issued none (the step relation lets
     it). Either `conn_step_on_datagram` says `local_cids` issues none (true of the code now, one more chain through quictls), or the excuse is
     taken only for a clash with an ID issued before the turn or in the timer's own input.
   Then, apart: the case that stays (due at a clock read) split into a drawn ID and a client's, with `serve_again`'s ensures.

State: `lives_asleep_rest` is not narrowed, so no Ready. All pushed work: seed 0 of the changed modules and their users; `cargo test` 164 ok;
seeds 1-4, `proof_callers` (`redue::lemma_due` has no caller yet) and the other gates not run. Stopped here for the coordinator: carry on with
the two items above (several hours), or hand over the server change as it stands.

So `NewId` is in the narrowed premise's excuses and not in `master::lifted`, which reads the acts alone and cannot say "no redraw armed".

`api_spec::conn_vocab::unfold` fails on `lemma_unfold_v_crypto_held_ok` since the merge of `phase-cl-rulings2`, with and without this
branch's changes (a generated lemma whose text did not change).

Checked at b406c485f: quick.sh (seed 0) on the changed modules and their direct users, cargo test, textgate, deps-gate, escape-gate, stub-gate,
proof_callers, sc_conn_view --check. Not run: seeds, whole crates, ct-check, prepush, mutants.

Checked at 8920aca8d: scripts/dev.sh on every changed module on Z3 seeds 0 to 4 (145 runs, all ok, none at 90% of the cap), quick.sh on the modules of
this step and their direct users. Not run: whole crates, so no seed gate of a crate; ct-check, prepush, mutants; cargo test since 6b9f7e436
(proof-only changes).
