# cl-recpaths: loss recovery's acts of a client that does not stay at one address (row mm-rec-paths)

Base: phase-cl-acts2. What is left of the premise `acts_allowed` for such a client is named in crates/shell/src/act_ok.rs
(`verdict_left`, `order_left`, `window_left` where `!stays`). Each step below takes one conjunct out of them.

## The invariant (crates/shell/src/paths_home.rs)

- `path_told(a, s, q, to)`: recovery's path `q` to address `to` has `rtt`, `cc` (the window part) and `flight_bytes` of the acts.
- `paths_told(a, s, m)`: that for every path in the slot's table `m`; an address with no path has nothing (`path_unmet`).
- Shared by all paths, proved already of every open connection: `pto_count` and the discarded spaces (`home_tally::lemma_home_tally`),
  `judged_run::judged_at` (`all_judged`, `decided::agrees`: what is decided, counted and waiting).
- `pto_at`, `fate` and `lost_ok` read the current path; that it is quic's active path is row mm-path-act (session pathact).

## Lemmas: signatures

Each `_end` lemma is over the whole lives of a run (`exact::lives_are`, `ls`), with the premises of `fits_run::lemma_fits_end` but
`one_address`, and `0 <= j < ls.len()`. Each is to have a form at a view (`k`, `c`) for the waits of `uses_rest`, written when its caller is (step 1 has
`burst_run::lemma_spent_upto`).

| Step | Lemma | Ensures, of `whole(run, units, ls)[j]` | Takes out of | Needs `paths_told` |
|---|---|---|---|---|
| 1 | `paths_burst::lemma_burst_end` | `burst_fits` | `window_left` | no |
| 2 | `paths_kept::lemma_kept_end` | `lost_counted` | `window_left` | no |
| 3 | `paths_counted::lemma_counted_end` | `counts_right` | `verdict_left` (`Counted` that does not grow) | no |
| 4 | `paths_rtt::lemma_paths_told` | `paths_told` at each view of an open slot | nothing alone | is it |
| 5 | settled, `Acked`, `Lost` | `rulings` over several paths | `order_left`, `verdict_left` | yes |
| 6 | `Pto`, `Persist` | `pto_due`, `lasts_anew`, `probes_let` | `verdict_left` | yes |
| 7 | the window | `flight + ps <= cwnd` on the path, `grows_met` | `window_left`, `verdict_left` | yes |
| 8 | where it goes | `to == current_path` or probing | `window_left` | row mm-path-act |

## Done

- Step 1 (`paths_burst::lemma_burst_end`): `burst_fits` of every life, in `act_ok::life_had`. `window_left` of a client that does not stay
  asks nothing of the burst limit. No server fix was needed.
- Step 2 (`paths_kept::lemma_kept_end`): `lost_counted` of every life. Of a client that does not stay, `window_left` asks that the losses
  are counted only of a datagram that may take of the records kept for probes (`takes_reserve`); of any other, `persists_counted`
  (mm-persist-all, as of a client that stays) is enough.
- Step 3 (`paths_counted::lemma_counted_end`): `counts_right` of every life. Of a client that does not stay, `verdict_left` no longer
  holds a `Counted` that does not grow the window. A `Counted` that grows it still waits on `grows_met` (step 7).
- Steps 1 and 2 are handed over (`Ready:` commits of this branch).
- Left of step 2: whether the `takes_reserve` escape can go. Recovery's gate blocks every non-probe packet while a lost record waits, so it
  should (not proved). The gap this note had here, a transmit that ends the connection dropping that unit's recovery acts, was closed by
  cl-quits: its acts are woven up to the close (`ending_home::lemma_ending_split`), and the `_end` lemmas go through that.

## Where the server and the statement differed with several paths (M1, M3; branch phase-cl-recpaths-late)

docs/rca/2026-12-28-abandoned-challenge-answer.md. Both fixed in the server; the statement is unchanged.

- M1: a path keeps the data of its last `MAX_PAST` = 8 challenges no longer waited on, and an answer to one validates it.
- M3: only a newly usable path enters quic's fallback history, as `master::last_valid` has it.
- For step 4 (`paths_rtt`): beyond 8 the two still differ (row mm-past-full).
- Ruling (coordinator, 2026-12-28): the server forgets the path when the challenge would not fit, never the current or the last validated
  one, with `master.rs` as it is. Not built: `master::drop_ok` allows `Act::Dropped` only of a path never validated, not current, when
  `addrs(h, a).len() >= MAX_PATHS`; a client that flips between two addresses reaches the bound with two. And the current path reaches it:
  a client that stays at an address and answers no challenge. Sent back to the coordinator.
- What the gap is: `validated` and `confirms` only turn once, so an answer ignored on a path already validated changes neither (it may
  still change `carried_full`). The gap is of paths never validated.

## Step 4 (`paths_rtt`)

On branch phase-cl-recpaths-rtt (not merged: its lemma has no caller yet): bytes in flight of every path and the unmet addresses,
at every view. Not proved: round trip and window. They need `current_path(acts) ==` the active path as a datagram arrives (row
mm-path-act) and that `master::confirms` and recovery's `LdAct::Reset` happen at the same packets, where no path's kept list
overflowed (row mm-past-full).

- Fixed on the way (handed over on phase-cl-recpaths): an ACK after a NEW_CONNECTION_ID that moved the connection took the new path's threshold
  (docs/rca/2026-12-28-ack-after-a-move-took-the-new-paths-threshold.md).

## Row mm-past-full on the widened `drop_ok` (branch phase-cl-recpaths-drop): analysed, not built

The statement side is merged here (rulings2 cb67daabd). The server does not yet forget a path.

**Where a kept list can overflow** (read off the code, not proved). A ninth entry is pushed at three places: `abandon_at` (a challenge's time
is over), `start_challenge` replacing a sent one, and `on_response`'s unpadded arm (only on a path then validated, which the gap is not
about). A replacement is never on the current path: the current one is asked only when `Unvalidated`, that is with none out. So the current
path meets it only in `on_timeout`, and there `fall_back` moves away at once or closes. No run is left where the server would have to forget
the current path, provided two things that are not checked: the server's 3·PTO is never shorter than `master::waits_until` (else
`current_path` still names the path when it is dropped), and a non-probing packet from it after that time does not keep it current.

**What the server side needs.**
1. `quic::path`: forget a path's kept challenges before the push (no change to its `AmpBudget`: no new credit).
2. Recovery: reset the path's slot (round trip, window, its packets out of bytes in flight), as `master::before_drop` reads it.
3. The shell logs `Act::Dropped` there (`woven`).
4. The address table: a forgotten address is out of `master::addrs`, so a new address must not be shut out while the server's table holds it
   (`takes_from`). That needs `replace_path`, which nothing calls, and IDs of `MAX_PATHS` and up, against `slot_paths::addrs_apart`
   (`p < MAX_PATHS`), which `paths_home::paths_told` now asks.
5. Every proof that no life has `Dropped`: `act_ok`, `amps`, `home*`, `kept_paths`, `room_told`, `placed`, `opened_from`, `heard_out`,
   `packets_left`, `woven`.

### After the coordinator's design (keep the slot, reuse its `PathId`), 2026-12-28

- **Done**: the server's give-up time (point 1 of the two unchecked). docs/rca/2026-12-28-challenge-given-up-early.md.
- **Point 2 fails**: `expire_paths` runs only from `on_timeout`. A datagram taken at or after a challenge's time, before the timer, finds it
  still out; `master::came_from` then holds (the path is not `path_failed`, `current_path` stays on it) while the timer later abandons it
  and falls back. If that repeats, a ninth challenge ends on a path `current_path` still names, which `drop_ok` forbids: a run left. A fix
  to try: expire paths before a datagram's packets are taken. Not built, no test yet.
- **Forgetting in recovery needs a ledger change**: `master::flies` leaves out packets from before the drop, but `master::settled` still has
  them acknowledged or lost, so their records must stay; recovery's `bytes_in_flight` is by invariant the sum of the records' sizes
  (`api/recovery.rs`, P-acct). So forgetting must set those records' sizes to 0 and start a new epoch (no `LdAct` does that), and
  `shell::recs::tied` (a record has its packet's size) must except them.

### Read before building (2026-12-28, second look): the server's drop cannot be proved yet, nothing built

- **(a) is narrower than above.** A turn already runs a due timer before its datagram, at the same clock (`Server::turn`, `halves`). It runs one:
  slot `at` (the rotation's) if due, else the first due (`UnitsG::on_timer`). So a datagram is taken past its connection's deadline only when
  another slot is served that turn, or the draw starves the timer. Closing it needs the datagram's unit to run that slot's timer first: two
  quic steps in one unit, so `unit_ok` of `Unit::Datagram`, `second_half` and its cost bound change. `Connection::on_datagram` cannot do it
  under its ensures as they are (a fall back may end the connection, which they forbid of an empty datagram). Serving the datagram's slot in the timer half when
  slot `at` is not due would be cheaper and leaves the case of two due slots. No run or test built.
- **(a) is not enough.** `master::waits_until` can be earlier than the server's give-up (`wait_of` takes the longest PTO of all paths;
  docs/rca/2026-12-28-challenge-given-up-early.md, "What is left"). A non-probing packet from X in between keeps `current_path` on X for
  good (`came_from`), and the timer then moves the server off X. `drop_ok` forbids forgetting X there, however many challenges it has had.
- **So the shell cannot prove `drop_ok`'s `to != current_path`** from the server's active path (row mm-path-act, `to == was`, waits for row
  mm-path-backoff). (b) and (c) have no caller that can be proved until then; they are not built.
- **A rule that may avoid needing mm-path-act (not proved, not checked further):** forget X only after a packet that moves the connection
  came from another address since X's last one. `current_path` is then not X: it is that address, a later one, an `Act::Path` (to show:
  never X) or the last validated, and X was never validated.
