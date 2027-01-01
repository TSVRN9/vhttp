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

## Step 4 (`paths_rtt`, `paths_load`): flight and the unmet addresses proved; round trip and window not

Proved, at every view of an open slot, however often the client moved (`paths_rtt::lemma_paths_flights`):
- recovery keeps a round trip and a controller for every path of the slot's table (`quic::api_spec::ld_begun`,
  `quictls::qsg::paths::lemma_begun_receive`, `paths_load::lemma_begun_upto`);
- each such path's bytes in flight are what the acts have to its address (`paths_load`, over `ld_aloft::lemma_load_on`);
- an address with no path has `rtt_init()`, the initial window and nothing in flight;
- no two paths of the table are to one address (`slot_paths::addrs_apart`).
Premise: `home_lasting::all_lasting` of the life's acts (step 6), for the window of an address with no path.
No premise about abandoned challenges is needed for these. The induction over views does not use the weave, so a change
to `woven::whole_one` for units that close a connection does not touch it.

Not proved: `s.v.rtt[q] == rtt(..)` and `same_window(cc(..), s.v.cc[q])`.
- A packet with two or more ACK frames: whether a later frame gives a sample depends on what an earlier one declared lost
  (`master::fate`), which reads the delay of `current_path(acts before the packet)`; recovery uses the path active as the
  datagram arrived. So the round trip needs `current_path(acts before the datagram)` to be the active path then
  (not proved for a client that moves: `roads::roads_told` says it only of units with a packet to follow; a validation
  that fails and takes the connection back is not in it).
- (Fixed: an ACK after a NEW_CONNECTION_ID that moved the connection took the new path's threshold; recovery now takes
  the path active as the datagram arrived. docs/rca/2026-12-28-ack-after-a-move-took-the-new-paths-threshold.md.)
- Both the round trip and the window reset on `master::confirms`, recovery on `LdAct::Reset`. Which addresses are
  validated is proved equal at every view of an open slot, however often the client moved
  (`paths_valid::lemma_paths_same`: `master::validated` by the slot's acts iff its path table has a validated path with
  that address). The one case left out is `paths_valid::answers_kept`: a unit that the acts have first validate an
  address by a PATH_RESPONSE, whose challenge the server's path for it no longer holds (`path::MAX_PAST`, row
  mm-past-full; also a second path with the same eight random bytes).
- Frame by frame (branch phase-cl-recpaths-frames). Proved of the server: a PATH_RESPONSE received moves the paths and recovery
  as `quic::api_spec::ld_resp::resp_step` says (no path validated and recovery left, or `Reset` for the one it validated, its
  epoch below `u32::MAX`), and `Connection::on_frames_b` gives `ld_resp::frames_moved` of the frames of a packet taken, with the
  path table between each two (`lemma_moved_chain` makes the states explicit).
- Proved of the shell, from such states: `paths_resp::lemma_chain_told` gives `paths_walk::frames_told` of a 1-RTT packet. Its
  premises: the states are a `moved_chain`; where the packet begins `frame_agree` (the table's paths are the slot's addresses,
  each validated iff the acts validated it, no challenge held but one the acts sent there, the handshake's path validated); and
  `frame_kept` at each frame: an address that the acts first validate by it had its challenge held by its path and no other
  (row mm-past-full, or the same eight random bytes drawn twice).
- Proved (`paths_agree::lemma_view_agree`): `frame_agree` at the view before a datagram, of an open slot that processed a
  Handshake packet, under `answers_kept`; `lemma_held_asked`: every challenge a path still answers for was sent to its address;
  `lemma_agree_opened`: the same with a 1-RTT packet of no frames opened.
- Proved (`on_packet_b`): `quic::api_spec::ld_resp::pkt_moved` of a packet processed: `frames_moved` of its frames, then steps
  of no frame and `paths_took` of no frame.
- The chain (row mm-rec-paths; `entry_ran` has no path table, so an ensures on it cannot give `frames_told`):
  `quic::api_spec::ld_resp::pkt_end` / `dgram_moved` carry `pkt_moved` through `on_gated_one_b`, `on_datagram` and
  `dgram_took`; `quictls::api_spec::qs_ran::log_moved` chains them over the log from the view's history and table, a gap
  between packets being `ld_resp::gap` (no frame decides a step, no PATH_RESPONSE moves the table) or nothing.
  `receive`'s ensures carry it for its first pass and its refeed (`conn_moved`), and `qsg::rans::lemma_moved_receive`
  states it of the whole call, additions only: a connection open after `receive` has `log_moved(old.ld, new.ld,
  old.paths.paths, new.paths.paths, new.log, old.log.len(), clamped(now, old.now), old.hs.hs_path, path)`.
  `lemma_moved_ran` gives `log_ran` from it. Not stated of `accept` or of the stash's refeed in a pump.
- Proved of the shell from the chain (`paths_agree`): `lemma_view_near` (the table and the acts agree at the view before a
  datagram, but perhaps on the handshake's path: `near_agree`), `lemma_view_agree` (the full `frame_agree`, once a
  Handshake packet was processed), `lemma_pkt_told` (one packet: `frames_told`, and the agreement after it; 1-RTT needs
  `frame_agree` before it, a Handshake packet gives it, Initial and Handshake packets need only `near_agree`) and
  `lemma_dgram_told` (every packet of the datagram). No caller yet.

**Wired** (`paths_unit`, `paths_heard`, `paths_all`). `Dg` carries the chain's states (`qs_ran::lemma_moved_states`, chosen by
`paths_heard::dg_states`); `Dg::all_held` is `pkt_held` between `ts[k]` and `ts[k + 1]` only. `paths_unit::lemma_all_held` gives it
from `paths_agree::lemma_dgram_told` (`lemma_read_make`, `dgram_read`), and a space outlives its own packet by
`quic::api_spec::ld_resp::taken_left` (a clause of `pkt_end`, proved of `on_packet_b`; also: the datagram's path is in the table
after a packet). That a 1-RTT packet has the full `frame_agree` before it or a Handshake packet earlier in the datagram is
`paths_heard::lemma_dg_shook` (it is taken only once the handshake is complete, `qs_fed::lemma_done_got`).

So `paths_all::dg_held` asks, of each `dg_case` unit, only:
- `paths_valid::answers_kept`: no answer to a challenge was lost before the datagram (row mm-past-full);
- `paths_unit::roads_kept`: of each packet the road hypothesis `m[w] == current_path(acts before it)` (row mm-path-act), and of a
  1-RTT packet `paths_agree::pkt_kept`: no answer lost at any frame (row mm-past-full).

## Steps 5 and 6 (session recpaths2, branch phase-cl-recpaths2)

**`paths_told` at each view is not enough to prove them.** Inside a unit, `fate`, `lost_ok` and `settled` read the round trip as each ACK
frame and each loss leaves it, and whether a later ACK frame samples depends on what an earlier one declared lost. `home::sync` carries the
round trip, the largest acknowledged, `waits`, `nears` and the rulings as one invariant, entry by entry of a unit's log
(`home_log::lemma_unit_level`). So the round trip of step 4 and step 5 are one induction. What it needs over several paths:

- `sync` over the table: `s.v.rtt[q] == rtt(acts, m[q])` of every path `q`, in place of the one path `z` of the one address `x`;
- `current_path(acts before the datagram) == m[active path]`, which `fate` and `lost_ok` read and recovery does not (row mm-path-act);
- `stands` without `one_addr`: each record on a path of the table (`recs::tied` has it).

`Pto` and `Persist` sit on the same invariant (`home_fired` reads `home_run::home_slot` at the view; `Persist` of several paths has no
proof on phase-cl-persist either, which proves it of a client that stayed). **None of `rulings`, `pto_due` or `lasts_anew` is proved of a
client with several addresses; `order_left` is unchanged.** Of `verdict_left`, `decided_once` (proved of every life) is taken out: a
moved client's `Acked` asks only `acked_rest` (space in use, `fated == Some(false)`), its `Lost` only `lost_rest` (space in use, the
estimate, the reason); no longer that the packet was sent, counts and was not decided before.

**Proved** (`paths_calm`): a step of recovery that no ACK frame makes and that starts no estimator or path keeps the round trip of every
path of the table as the acts have it, persistent congestion included (`lemma_paths_calm`, over a stretch of a run
`lemma_paths_calm_range`). It is the multi-path form of the round-trip part of `home::lemma_calm_step`, for the units that hear no
datagram. It has no caller yet; its premise `batch_known` is what `recs::tied` says of records, not yet carried to the lost backlog.

`paths_calm::lemma_paths_move`: a `Path`, `Reset` or `Sample` step makes no act and moves only its own path's estimator, and one that joins
or starts again has `rtt_init`. With `lemma_paths_calm` this is every step's effect on a path's round trip but a `Sample` of that path
itself, which needs the rulings (the induction over an ACK frame's steps, not started).

`paths_fated` (several paths): one ACK frame keeps `mid_tab`, i.e. every path of the table `m` has `rtt_acked` to its address, the largest
number named, and the records in flight are the tracked packets `fate` leaves undecided. `lemma_tab_ack` (an ACK) and `lemma_tab_other`
(another frame). Premises: `addrs_apart(m)`; the road hypothesis `m[w] == current_path(acts before the datagram)` for the path `w` of
quic's loss pass; no address of `m` is confirmed by the frames so far (that is a `Reset`). No caller yet: the walk over a datagram's
steps (`fated::lemma_mid_upto`), the unit and the run are not done, and neither are the rulings.

`paths_pto::lemma_tab_pto` (step 6, `Pto`, several paths): at a view, `pto_at` is `probe_on`, the time recovery's state gives by the round
trip of the path `w` the connection is on. Premises: `pto_view` (the road hypothesis, `w`'s round trip as `paths_told` has it, `waits`,
the PTO count, the spaces given up) and, in each space in use, `flight_told` (`paths_fated::aloft_tab` with `outstanding`). The walk
(branch phase-cl-recpaths-walk) is to give them; no caller yet.

`paths_lasting::lemma_tab_shown` (step 6, `Persist`, several paths): a step that declares persistent congestion on path `q` gives
`lasts_anew` of the address `m[q]`. Premises: `abreast` (the records in flight and the acts' packets correspond, `tied` over the table),
`known`, `level` at `m[q]`, `counted_anew`, the run facts `floored` and `ordered`, and `fresh`: a batch packet of the path's current epoch
left after the address was last confirmed. `ld_persist::theorem_persistent` now says the two packets are of that epoch. No caller yet.

`paths_lasting::lemma_tab_step_lasting`: a pump step keeps `all_lasting` of the acts, one `Persist` per declared path (`ripe`: `level`,
`fresh` and the paths' estimators per declared path; `counted_anew` as `home_lasting` has it). Its induction over the steps and the run is
`paths_lasts` (below).

## `lasting_views` of every run (paths_lasts, session cl-lastviews)

`paths_lasts::lemma_lasting_views`: `lasting_views` of every run under `dg_held` and `open_carried`; `paths_run::lemma_paths_views` calls
it, so `told_views` no longer asks it. The induction keeps `home_lasting::lasting_slot` of each open slot at each view
(`view_lasts`): `lemma_lasting_born` where a unit made the slot, `lemma_lasting_next` over every other unit, walking the unit's steps
(`grounds`: what they go by) with `lemma_tab_step_lasting` at each pump.

What a pump takes of a batch after the batch was begun in an earlier unit is read of the queue: `paths_q::queue_ok`'s third clause is
`all_queued`, every record of every batch whose keys are kept, one the controller has taken too (it was `waiting` only). So each record's
epoch is its path's current one iff the packet is not `too_old`, at every view, and no account of when an epoch grew is needed.

## The walk (branch phase-cl-recpaths-walk)

`paths_walk::lemma_tab_upto`: over the first `n` frames of a packet, every path keeps `mid_tab` (round trip as the acts have it, in
flight what nothing decided), a packet that confirms an address included. `of_tab` reads `too_old` by the acts up to frame `n`
(`q.push(cut_to(o, n))`), and a record's epoch is no later than its path's. Its road hypothesis is on recovery's own run: every loss pass
of the frames is by path `w`'s threshold (`ld_heard::ld_on`, which quic proves of the path active as the datagram arrived) and
`m[w] == current_path(acts before the datagram)`. It relies on no `Dropped` act, and takes no new path (`no_path`).

The other hypothesis is `paths_walk::frames_told`: `ld_frames::ld_frames`, and of each PATH_RESPONSE (`reset_told`) either recovery
did nothing and the frame confirms no address of the table, or it did `Reset { q: p }`, `m[p]` alone is confirmed by this frame and `p`'s
epoch is below `u32::MAX`. Not proved of a run: see Step 4's frame-by-frame bullets (`paths_resp`).

`paths_walk::lemma_tab_packet`: the same to the end of the packet's steps, with those after its last frame that decide nothing.

`paths_view` is the two ends of that walk. `lemma_tab_start`: `view_tab` (every path's `rtt` of the acts, `la`, the space in use, and
`paths_fated::aloft_tab` with `outstanding`, the `flight_told` of `paths_pto`) gives `mid_tab` of no frame. `lemma_view_told`: the round
trips of `view_tab` are those of `paths_told`. `lemma_tab_end`: where the frames are done, acts that are `Acked`, `Lost` or `Counted`
give `view_tab` again, under the premise that a tracked packet of the space is decided by them iff `fate` decided it (not discharged: it
is to come of `decided::agrees` and `recs::tied` for the records `mid_tab` leaves in flight). Which of `Acked` and `Lost` each is, the
rulings need, and nothing here says.

`paths_packet` carries every space over one packet. `view_all`: every path has the acts' round trip and window (`paths_win::win_all`,
`paths_home::same_cwnd`: a datagram moves a window only by a `Reset`, where `confirms` holds, under `frames_told`; `paths_win` says
nothing of the controller's `Pump`, which `paths_cc::lemma_pump_window_on` of branch phase-cl-recpaths3 does), and every space whose keys
recovery has has the acts' largest named number and in flight what no act decided. `ledger`: `decided::agrees`, `all_judged`,
`recs::tied`, all sent by then. `lemma_all_idle` keeps `view_all` over steps of no frame (before, between and after a datagram's
packets); `lemma_all_packet` takes `view_all` and `ledger` over one packet: its own space by the walk, with `lemma_tab_end`'s premise
now discharged (`lemma_tab_decided`), the others because no step of the frames touches them (`lemma_rest_upto`: a path starts a new
epoch iff the packet confirmed its address). The rulings are not needed for this: `fate` carries what the round trip reads.
Premises (`packet_at`): the road hypothesis, `frames_told`, the steps start no path (`paths_walk::no_path`: a datagram that brings a
new path is not covered), `ld_on`, the parameters and time of the packet (`tp_is`, `tab_home`); the packet's space in use by the acts
before it and by recovery after it.

`paths_unit::lemma_dg_views` is the induction over a datagram's log entries (`home_log::lemma_unit_level`'s form) over the weave:
`view_all` and `ledger` from the history's step where the entries begin to the history's end, every packet of the datagram included.
It takes `Dg::runs` (history, table, log, the chain's states; no step starts a path; the 1-RTT keys are kept; every loss pass of
the entries' steps is by the threshold of path `g.w`, `ld_on(c, r, w)`), `Dg::begun` (`view_all`, `ledger`, the time, TLS and the packets where the
entries begin) and `Dg::all_held`: of each packet entered `pkt_held`, at the acts before **that packet** (not before the datagram):
`m[w]` is where the acts have the connection (the road hypothesis); `frames_told`; and an Initial or Handshake packet's space is
still in use after it. `tp_is`, `tab_home`, `apart_all` and the time are derived inside from `runs` and `begun`.

`ld_on` is no longer assumed. `quic::api_spec::ld_heard::theorem_heard_on_rfc9002_6_1_2` (and `ld_path::lemma_on_datagram_path`):
a datagram's loss passes are all by the path the connection was on as it arrived. `quictls::qsg::rans::lemma_read_receive`: so of
the whole of a `receive` on a connection that has its 1-RTT keys, `w` being the slot of its active path before the call. Without the
keys `rans::lemma_read_young` has it, the refeed of the completing call included: the connection's one path is the handshake's
(RFC 9000 §9, `held::one_path`; `paths_heard::young_dg`), so there is no second case.

The pump of a kept datagram, in quictls (`qsg::rans::lemma_moved_pump`, `pump_refed` now carrying `conn_moved`): from the state `v1`
after recovery's own step, `log_moved` over the entries of the refeed (or of none) and `ld_on` by `v1`'s active path. No caller yet:
in the shell the unit is still in `open_carried`, and it needs `Dg` to begin at `v1` (the acts of the `Pump` step) and, in the run of
acts, `Persist` over several paths (step 6, not proved of a run) and `Dropped`.

`paths_heard` calls it from a run (`all_held`: see Step 4). `lemma_dg_of`: for a slot that hears a datagram on a path it has, no new path
starting (`dg_case`), `server_ok_run` and `view_all` of the view before give `Dg::runs` and `Dg::begun` (`dg_of`). `lemma_dg_next`:
with `Dg::all_held` (`lemma_dg_held`), the unit's acts are `fits_run::roaded` of acts `a` with `view_all` and `ledger` at the view after.

## `view_all` at every view (paths_carry, paths_quiet, paths_all)

`paths_carry::lemma_ledger_at`: `ledger` of every open slot with a life at every view of every run, with no premise.
`paths_carry::lemma_dg_whole`: the delivered datagram of `dg_case`, with `all_held`, keeps `carried` (`view_all` of the unit's whole
acts, `Act::Path` included). `paths_quiet::lemma_quiet_of` and `lemma_quiet_space`: a unit that hears no datagram keeps every space.
`paths_quiet::lemma_quiet_tab_at`: what it has in flight at any of its steps is `of_tab` (for the window of its loss passes).
For phase-cl-recpaths3 (pushed at a61859276):
- `paths_quiet::lemma_quiet_loss_queue`: every record a loss pass of such a unit detects is `paths_q::of_queue` at acts `b + t` that hold
  what it had sent by that step.
- `paths_quiet::lemma_quiet_tabbed`: the conclusion of `paths_q_weave::tabbed` at the beginnings `c` of the unit's acts `f` with
  `b.is_prefix_of(c)` and `sents(r.steps.take(k)).len() <= flights(h, c).len()`. `tabbed` has neither condition, and `agrees(c, r, k)`
  does not give them: it has to take them. Of `calm_run`, the unit has no `Reset` (`paths_run::quiet_at`) and no `Acked`
  (`home_run::hushed`, from `home_unit::quiet_on`). No lemma gives that it takes no `LdAct::Path`, nor `within`.

`paths_all::lemma_paths_carried`: `carried` and `paths_q_quiet::queue_at` at every view, under two premises, both open:
- `dg_held`: of each `dg_case` unit, `answers_kept` and `roads_kept` (Step 4, Wired);
- `open_carried`: the other units that hear one (the pump of a kept datagram, with `Persist` and `Dropped`; a datagram on a new path,
  `paths_walk::no_path`). Every other delivered datagram is in `dg_case`, with or without the 1-RTT keys.

A connection's first unit is proved (`paths_born::lemma_born_carried_at`): it numbers no packet, so recovery takes no ACK frame
(`largest < next`), has nothing in flight and every window initial; its acts send nothing and name nothing.

Not done: the two premises; `settled`, `all_verdicts`, `waits` and `nears` over several paths.

Open (who discharges it: session recpaths5, as part of `gone_paths_took::cuts_told`). `gone_paths_took::cut_seen` has one
conjunct more, for the clause `gone_first::first_ended` got from main (64a1de8d5); nothing proves it of a run yet. Of the packet `y`
that ended the connection, after the acts `q`, with the slot `n` after the unit, and `f`, `p`, `z` those of `cut_seen`:

    app_closing(n.q.h3s.conn) ==> f == y->Opened_p.frames.len() && z == current_path(h, cfg, l, q.push(y))

That is: a connection HTTP/3 or the application closed for the packet took all of its frames, and the round trip of its path `p` is
the acts' for the address the acts are on after the packet.

## The run (paths_run)

`paths_run::lemma_paths_views`: at every view of every run (the one after the last unit too), of every open slot with a life
(`view_told`), the round trip of each path of the table is the acts' (`rtt_view`), each path's bytes in flight are theirs and an address
with no path is unmet (`flight_view`), and each window's `cwnd` is theirs (`paths_fits_run::told_view`). The round trips and the windows
are of `paths_all::lemma_paths_carried`; so its premises are those (`dg_held`, `open_carried`). Step 6's `all_lasting` at each view
(`lasting_views`) is `paths_lasts::lemma_lasting_views`, of the same two.
`lemma_views_told`: `told_views` of the same premises; no caller yet.

Of a unit that hears no datagram the round trips are kept (`lemma_quiet_view`), over `paths_calm` (now also over a step that starts a
new path) and `quic::api_spec::ld_batches::lemma_batch_sent` (every record of a waiting batch is on a path it was sent on, so
`batch_known` holds). The bytes in flight and the unmet addresses are `paths_rtt::lemma_paths_flights`.

## Step 7 (branch phase-cl-recpaths3): the datagram, where no record made room

- `quic::api_spec::ld_fits_on`: the send gate on any path `q` (`lemma_fits_on`, `lemma_even_on`, `lemma_no_room_on`).
- `paths_fits::lemma_path_fits`: under `paths_from` (the unit's start, with `paths_told` at its view), a datagram of a transmit with a packet
  in flight that takes nothing of the records kept for probes (`!takes_reserve`), or before which no record made room, or where the
  windows are the acts' there, has
  `path_fits`: `none_kept` and `flight + ps_flight <= cwnd` on its own address, or it is the probe of a PTO.
- `paths_fits_run::lemma_data_fits_end`: of every whole life of a run, `data_fits` (every datagram with a packet in flight has
  `path_fits` after the acts before it). `lemma_path_fits` is called there.
- `paths_met_run::lemma_paths_grows_met`: `grows_met` of every whole life of a run, however many paths its client has used, given `told_views`
  (`told_view` of each open slot at every view, the last too) and `apart_all` of each life's packets. The unit is `paths_met::lemma_unit_grows`:
  a path's mark is down only if the window to its address was full after every packet to it that is acknowledged. A poll that sends nothing
  marks every other path (`LdAct::Lapse`, docs/rca/2026-12-29-a-left-path-grew.md).
- `paths_cc::lemma_pump_window_on`: the controller's step of `told_view`'s induction, on any path. A datagram's step (`Path`, `Reset`) is
  recpaths' walk (phase-cl-recpaths-walk), under `paths_walk::frames_told`, so beyond `path::MAX_PAST` challenges it stays open (mm-past-full).
- `paths_q`: what a view needs for the controller (`queue_ok`), kept with every path's window by each kind of step (`lemma_pump_step`,
  `lemma_still_step`, `lemma_loss_step`). `paths_q_weave::lemma_woven_ok`: so after the whole of a unit that reads no ACK frame and starts no
  estimator. Its premises the run still has to give: `calm_run` (`quiet_at` does not exclude a `Path` or `Acked` step), `within`,
  `own_slots`, `apart_all`, `even`, and `tabbed` (what each loss pass detects was in flight as the acts have it: `paths_fated::of_tab`,
  recpaths' walk). Left of the window at each view: that run lemma, and `queue_ok` through a datagram (recpaths' walk).
- `quic::api_spec::ld_fits_on::lemma_cwnd_step_on`: how one step moves one path's window (for `told_view`, not yet proved).
- `paths_q_quiet::lemma_quiet_win`: that run lemma, for a unit that hears no datagram: `paths_all::win_at(i + 1)` from `carried(i)` and
  `queue_at(i)` (`queue_ok` of the life's acts at view i). `within` is gone (`queue_ok` says every queued record is on the table, `batches_in`), and `calm_run` excludes no
  `Path` step. Supersedes the premises listed above for `lemma_woven_ok` on such a unit.
- Since the merge of phase-srv-int (several passes over a datagram): `quictls::qsg::paths::lemma_begun_first` and `rans::lemma_read_first`
  re-proved over the passes; `rx_moved_ok` says a move's datagram has a 1-RTT packet (RFC 9000 §9.3), which its producer already had.
- Row mm-past-full (assigned to recpaths3): not started. Analysis on origin/phase-cl-recpaths-drop.
- `data_fits` has no `takes_reserve` excuse: every datagram with a packet in flight fits its path, whatever it takes of the probe records
  and whether a poll of its transmit made room before it. `paths_fits_run::lemma_data_fits_end` has the premises of
  `paths_all::lemma_paths_carried` (`dg_held`, `open_carried`); what each transmit starts with is `paths_q_quiet::lemma_quiet_unit_o`, and
  of one that ends its connection `lemma_ending_unit_o`.
- `quiet_windows` is gone: `paths_all::lemma_paths_carried` carries `paths_q_quiet::queue_at` beside `carried` through every unit, and
  concludes both. A quiet unit keeps it by `lemma_quiet_win`, a birth by `lemma_born_queue`, a delivered datagram by
  `paths_carry::lemma_dg_queue` (through `paths_unit::level`, `paths_q_ack::lemma_queue_upto` and `paths_q_ack::lemma_ack_queue`). The open
  units' premise `open_carried` now concludes `queue_at` from `queue_at` too: it is what is left to prove there.
- Not done: wiring `data_fits` and `grows_met` into `act_ok`, once `dg_held` and `open_carried` are proved.
- The pump of a kept datagram is in `dg_case` now (`paths_pumped::pg_case`, `pg_of`, `lemma_pg_of`), so `open_carried` no longer asks it and
  `dg_held` asks its roads, as of a delivered one. The case asks `slot_sound` of the slot before the pump: `theorem::unit_turn` says it of a
  datagram's view and a timer's, not of a pump's, and nothing lifts it over a run. So a pump of an unsound slot is still `open_carried`'s;
  no theorem is weakened by it. To close: `slot_sound` of every view (by induction over `unit_ok`).
- Found: `paths_told`'s `same_window` compares the controller's `epoch`; recovery counts it up at each validation (`rec_step_validated`)
  and `master::cc` never does, so it cannot hold of a validated path. The step 7 lemmas ask only for `cwnd`. Told recpaths.
- recpaths6: a datagram on a new path is in `dg_case` (`paths_heard::new_case`). The path comes in partway through its first packet:
  `paths_fresh` splits the chain at the first state that has it, shows that recovery starts no path after (`held::rec_paths`, new in
  `conn_inv`) and carries the view across (`lemma_new_half`, `lemma_new_agree`); `paths_heard::lemma_dg_new` is its `lemma_dg_of`.
  The address it came from is unmet (`paths_rtt::lemma_paths_flights`), so `dg_held` asks `lasting_new` of it (from `lasting_views`).
  `qs_step::receive_step` says `both_kept` of an open-to-open step. Left in `open_carried`: a pump of a slot not known sound, and a
  delivered datagram on a path known already that did not move the connection.

## `gone_ok` of a client that moved (`gone_moved`, on phase-cl-goneshut 0aa4e402a, merged here)

`gone_ok` reads a path only through `three_ptos` of the current one. The timer's arm, with the premises `paths_told` and `on_the_road` at
the view: `lemma_moved_pto_low` (the connection's PTO is at least the acts' for that path), `lemma_moved_waited` (a timer that fired had
waited in full) and `lemma_moved_late` (the acts after it keep `gone_ok`, while they forget no current path and move it nowhere).
`gone_closed` and `gone_stop` share the road premise `stays(a, s+1)`: from the last live act on, the current path does not change and is
not forgotten. One address gives it (`lemma_home_stays`); of a client that moved the view must. Their case analyses take it, and the arms
`lemma_moved_packet`, `lemma_moved_ours` and `lemma_stop_cases` hold of any client.

Not done, so `gone_excused` keeps `!one_address`:
- the run-level halves of the timer and stop arms (`lift_from`, `lemma_kept_else`), which ask `stayed` at one address;
- `closed_held` is stated `forall x: one_address(x) ==> ..`, vacuous for a moved client, and `gone_held` counts amplification per `x`:
  both need restating over the current path;
- the TLS and birth arms (`gone_tls`, born connections), which read `rtt(x)`;
- the proof at the views of `paths_told`, `on_the_road` and `stays`.

## `road_step` of a datagram (recpaths6; `shell/road_dgram.rs`)

`lemma_road_datagram` carries `road_view` over a datagram unit, moving or not, from a view where the server's path is the acts' and they do
not hold it failed. No converse of `followed::rx_followed` is needed: only the last packet a datagram adds can be 1-RTT
(`paths_heard::lemma_dg_short`), so only it can move the connection, and where it does not say where the server went `pathed` puts a `Path`
act after it. The rest is `calm_road` before that packet and `road_units::lemma_calm_road` after it.

A datagram that changes the server's path opens a packet: `quic`'s `rx_followed` now also says that a step that processes no packet
leaves the active path (`road_dgram::lemma_road_opens`; no server code changed).

Not covered, so not closed: the view before where the acts hold the path failed (`road_view`'s second arm). It goes with `dg_left`, and the
revert past a path with no ID (docs/rca/2026-12-30-timer-revert-past-validated.md on phase-cl-recpaths5, the statement's owner to rule) is
such a view that no later unit leaves.

## Open: a close held back after a packet that has us retire IDs, several addresses (row mm-rec-paths)

`closed_held` no longer says `!asks_retire` of the packet (phase-srv-int), so such a close needs `gone_ok`. One address: proved
(`gone_first::took_whole`). Several: `gone_paths_took` excuses the packet (`took_or_retires`), so nothing says how long the connection was kept,
and `gone_held::lemma_moved_held` asks for `took_whole`. Whoever joins `Gone` of a client that moved owes the period for that packet.

## The join (recpaths6 owns it, after recpaths3): what stands between these lemmas and `act_ok`

`act_ok` cannot call them yet: each still takes a premise no run gives, and `act_ok` takes none. So the uncalled lines stay. Merged into
phase-cl-recpaths3: phase-cl-recpaths-joint bf38ed259 and phase-cl-recpaths5 cc55bfe45.

| Open | Where it is asked | Who |
|---|---|---|
| `road_step` of timers that fail a validation, pump, transmit and slot units (`road_upto`, `road_held`) | `lemma_road_rtts` | recpaths5 |
| `road_step` of datagrams where the acts hold the path failed | `road_dgram` | recpaths6 |
| `open_carried`: a pump of a slot not known sound (above); a datagram outside `heard_case` and `new_case` | `rtts_step`, `paths_all` | recpaths6 |
| `dg_left`: no answer lost, the earlier packets keep `current_path`, `road_view`'s failed arm | `rtts_step` | recpaths3 |
| `cut_seen`'s `app_closing` conjunct | `gone_paths_took` | recpaths5 |

Checked at 9be4cc40b (session cl-lastviews): the changed modules and their direct users at seed 0, the changed ones at seeds 1-4 (rlimit 4), `cargo test`,
textgate. Failing gates, the same on 17124acb7: check-quotes (`ld_heard.rs:484`), rfc-quantity (`paths_unit::Dg::first`), proof-callers (over MAX_UNCALLED,
same uncalled names), carryovers (roadmap cell). Not run: phase-srv-int is not merged (115 commits ahead, conflicts in cids.rs and gone_*.rs), no crate whole,
no ct-check (no exec code changed), no requirements ratchet (shallow clone).

## Merge of cl-pathact (adce03942) and cl-recpaths6 (157781cab) into cl-recpaths-dgleft

The recovery proofs are on pathact's counting rule: `frame_agree` and `near_agree` say `counted::takes_counted`,
`lemma_cut_valid` speaks of `answer_counts`, and `gone_closed::lemma_moved_packet` takes `gone_first::took_whole`, as
`lemma_gone_packet` does (`gone_took` says nothing of the packets `took_far` adds; it has no caller). The lemmas the merge
put over 8,000,000 are split, their statements as they were.

Checked: seeds 0 to 4 of the changed modules of quic, quictls and shell (0 failed); seed 0 of the shell modules that use
them; cargo test of quic, quictls and shell; textgate. Five functions read over 8,000,000 in `dev.sh`'s cut copy of one
seed; with the whole crate loaded (`quick.sh`) each is under it.

## `dg_left`: the pumped datagram is asked no more

A pump enters no packet behind a 1-RTT one (`quictls::pkts_run::lemma_pump_short`, recpaths5's, from phase-cl-recpaths5 dcc2f70fc;
`shell` `paths_heard::lemma_pg_short`), so `calm_road` says of a kept datagram what it says of a delivered one. Left in `dg_left`: no answer
lost (`answers_kept`, `pkt_kept`), and the two arms of a path already failed (`path_failed`).

## The join (cl-recpaths7, branch phase-cl-recpaths7). This replaces the table above

`act_ok::acts_left(h, cfg, ls, held)` asks less where `held`: `act_ok::act_left_held`. `assembly::unproved` says
`held` = `paths_join::paths_held` of the account, so the premise asks no more than before and names nothing new that must hold.
Of a client with several addresses, where the run's paths are held:

| Act | Asked before | Asked now | From |
|---|---|---|---|
| `Counted` that grows the window | `act_ok` of it | nothing | `paths_met_run::lemma_paths_grows_met` |
| `Sent` | `window_left` | its path (current or probing), persistent congestion counted or a probe (`window_held`) | `paths_fits_run::lemma_data_fits_end` |

`paths_join::lemma_paths_join` is the chain: `road_joined::lemma_road_step`, `paths_cases::lemma_open_carried`,
`rtts_step::lemma_rtts_step`, `road_upto::lemma_road_rtts`, `rtts_step::lemma_dg_road`, then the two lemmas above.
`rtts_step` no longer asks `lasting_views`: the views before give it (`paths_lasts::lemma_lasting_at`), so `dg_held` does not wait for itself.

`paths_held` is `road_left` (cl-recpaths16 proved `dg_left` of it, `settled_joined::lemma_joined_run`). What it still asks, row
mm-rec-paths:

- the road at a view after a timer that moves the server's path (recpaths5), or after a datagram of a path the acts hold failed.

A window's growth also asks `paths_met_run::uncut` of its life: no datagram ended the connection with acts of recovery from the packets in
front of the one that did (`ending_heard::cuts_here`, from phase-srv-int). What those packets acknowledged may grow a window; the walk over
them for several paths is not done. A client's CONNECTION_CLOSE behind an ACK is such a datagram.

Not joined: `Acked`, `Lost`, `Pto`, `Persist`, the order of the acts and `to == current_path` of a datagram. No lemma gives them of a run.

### Lemmas taken out

No premise or clause could call them yet, and `MAX_UNCALLED` is not raised. All are at phase-cl-recpaths6 6b9854927; bring each back with its caller.

| Lemmas | What they wait for |
|---|---|
| `gone_paths::{lemma_paths_kept, lemma_held_bare, lemma_first_active}`, `gone_paths_took::lemma_paths_took` with the file's other proofs, and the helpers only they used | `cuts_told` and `never_held` from a run, and `recovery_proved` asking them of several addresses (row e5-deadlines) |
| `gone_closed::{lemma_moved_ours, lemma_moved_packet}`, `gone_moved::lemma_moved_waited`, `gone_held::lemma_moved_held` | the same: the `Gone` arm of a client that moved |
| `paths_pto::lemma_tab_pto`, `paths_view::lemma_view_told`, `paths_calm::lemma_paths_move`, `quictls` `lemma_moved_ran` | `Pto` over several paths |
| `road_upto::lemma_road_stayed`, and dead helpers of `road_units` and `road_held` | nothing: `road_joined` covers the first. phase-cl-recpaths5 still calls the helpers, so their merge must keep them |

### What the merge of phase-srv-int broke

An eviction takes the second packet of the flight now (`ld_run::evicted_step`); `paths_quiet` and `paths_lasts::lemma_detected_tagged` said the
first. `closing::lemma_receive_error_mid` (quictls) kept a `hide` that reaches nothing, which stops Verus with "undeclared variable fuel%". Lemmas
over the cap: `conn_vocab::sat::lemma_sat_held` (quic), `woven::lemma_next_strip`, `gone_moved::lemma_moved_still`.

### The statement

`master::progress::challenged` counts an answer from its challenge on (RFC 9000 §8.2.3): one that came before the challenge it echoes validates
nothing (`critic::early_answer`, docs/rca/2026-12-30-an-answer-before-its-challenge.md). Ruling on the order, this session's.

### Checked at handover (cl-recpaths7)

Dev, seeds 0-4: the modules changed since phase-srv-int (79e8efa70) and the direct users of the spec that reads differently
(`master::challenged`). `quick.sh` seeds 0-4: `shell/paths_lasts`, `quic/api_spec::conn_vocab::sat` (the split lemmas; `lemma_unit_laid`
is at 99.2% of the 8M mark in its module, so look there first if a merge sends it over). No crate was run whole after the last commits;
a whole `shell` run on seed 0 before them was killed for memory after its one error (`road_upto::lemma_failed_to`, since fixed).
`scripts/carryovers.sh` fails on the roadmap's phase 0-1 cell, as on phase-srv-int. phase-srv-int has moved on (cl-batch13) and is not
merged here.

## `dg_left`: the server keeps every answer the acts count (9e0cbd062)

A path now takes the answers to its newest nine sent challenges (`path::PAST_CAP`, `Past::trim`; RCA
docs/rca/2026-12-30-an-answer-counted-and-dropped.md). Before, with none out, it took eight, and `answers_kept` was false of a run.
`dg_left` asks what it asked. What is left, in order:

1. Run invariant, the converse of `counted::takes_counted`: `answer_counts(h, a, m[p], d, false) && !validated(h, a, m[p])` ==>
   `takes(path(p), d)` (and with `full`, `takes_wide`), at every open view. It goes beside `takes_counted` in `frame_agree` and
   `near_agree`; with it `answers_kept` and `pkt_kept` go.
2. The path-failed arms need three things, none of them there: (a) each sent challenge's stored deadline,
   `Asked_now + spec_sat3(Asked_pto_us)`, at most `waits_until` of its act (`conn::close::chal_pto_spec` is the same maximum, so
   with `rtts_upto` and `road_view` at the send it is equality, which is also premise (2) of `mtu_acts::lemma_too_small`); (b)
   `unit_turn` of a datagram and a pump saying that the connection has no deadline due (the server serves the timer first since
   80ba8180d, but the run relation does not say so; `Server::part` is no datagram unit); (c) the road step of a timer that fails a
   path (recpaths5).

## `dg_left` item 1: the two lemmas at a view, and why the premise does not go away whole

Proved, not yet called: `quic::api_spec::chals_by::lemma_newest_taken` (a path never validated takes each of its newest nine
challenges' data; `past_tail` now says nine are kept when none is out) and `shell` `counted::lemma_held_takes` (at a view,
what counts for an address the acts have not validated, its path takes: `counted_taken`). `dg_left` and `rtts_step` ask what
they asked.

Left:
1. Within a datagram (`pkt_kept`): a path's `takes` shrinks only as it is answered, and then it is validated. So
   `takes(pa_0(p), d) ==> takes(pa_n(p), d) || pa_n(p) is Validated` along `paths_took`/`pkt_moved` gives `frame_kept` from
   `lemma_held_takes` at the view.
2. Across earlier units (`answers_kept`): `conn_fed::takes_fed` speaks of what `b` takes; it needs the same of what `a` took
   (`takes(a(q), d) && got_resp(a, b, d) && !other_takes(a, q, d) ==> b(q) is Validated`), and `holds_answer` the same.
3. Open: the server does not meet the statement where two paths take the same data (two equal draws, one in 2^64, which
   `master::asks_anew` allows). `Paths::on_response` validates the lowest such path only; `master::validated` counts the answer
   for both addresses. So (1) and (2) still need `!other_takes`, which no run invariant gives (`counted::datas_apart`). Fix in
   the server: validate every path that takes the data (RFC 9000 §8.2.3 validates the path the challenge was sent on), which
   changes `response_data`, the one-path `ensures` of `on_response` and the history of last validated paths. Not done: no test,
   no RCA.

Ruled (2026-12-30): data two paths would take validates neither (RFC 9000 §8.2.1); this replaces the fix sketched in
(3). `master::last_valid` takes the address of a packet's last PATH_RESPONSE (done). The rest is not: see the RCA
(docs/rca/2026-12-30-one-answer-two-challenged-paths.md) for the answered data that a path must also keep.

Design of the rest (read, not built; 2026-12-30):
- **The server's second-taker test cannot use `takes`.** `takes` misses answered data of a current challenge (not in `past`), and
  on a validated path holds entries older than the nine newest sent. The statement counts the nine newest data *sent* to an
  address. So each path keeps those (a ring of nine, pushed by `take_challenge`, tied in `path_wf` to `chals_by::asked_data` of
  its history): `W` = the paths whose ring has the data. Two or more: nobody. One: that path, if it `takes` it, else nobody. None:
  the lowest taker, as now. The ring grows `Path` past `PATH_BYTES` (232), which the memory bound reads. Nothing answered is added
  to `past`, so a repeated answer still validates nothing.
- **`response_data` is restated, not only extended:** "some path takes ⇒ one is validated" holds only for a taker no other ring
  has; the converse ("validated by this ⇒ takes, and no other ring has it") is added. `on_response`'s `None` arm likewise.
- **The statement** keeps `answer_counts`'s signature: the old body becomes `counted_at`, and `answer_counts` adds
  `forall|to2| to2 != to ==> !counted_at(h, since_drop(a, to2), to2, d, false)`. `takes_counted` concludes `counted_at`;
  `frame_agree` gains "a path's ring has `d` iff `d` is `counted_at` its address"; `frame_kept` asks no ring instead of
  `!other_takes`.
- **`amps::lemma_fed_valid`** concludes `validated` from one path's history, which no longer suffices: `conn_fed`'s `backed` must
  say, of an `Answered` that validates, that no other path's ring had the data (rings do not change in a receive step).
- The server change alone breaks `frame_kept`'s proofs, so server and statement land in one push.

## `dg_left` item 2: why nothing of it is handed over yet (2026-12-30)

- **The deadline bound is no run invariant of its own.** A challenge's stored deadline is `now + 3·max(rtt_base(active),
  rtt_base(q))` (`chal_pto_spec`); `waits_until` is the same maximum over the acts' round trips to the address and to
  `current_path`. They agree where the road holds at the view the datagram was sent from and the round trips are told
  (`rtt_view`). In `road_view`'s second arm the server's active path is one the acts hold failed, and its round trip is in the
  server's maximum and not in the acts': there the bound rests on the server having served that timer. So the bound goes into the
  joint induction (`rtts_step`, `road_upto`) beside the road, and needs the road step of a timer that fails a path, which no
  branch has yet (recpaths5 84d5a0901 and recpaths6 2c3f3551b: `road_units::lemma_road_said` asks the road unchanged).
- **`unit_turn` of a datagram and a pump.** `run_ok` is proved by the server's loop (`compose::lemma_run_push_run`, `step_ok`), so a
  clause there is an obligation of the server and no premise. It has to say that the slot worked for is not `slot_due` (or the clock
  is at its end), and be carried as a `requires` from `server::unit_ahead` (and the first half's served slot) through `work_one`
  to the units' `datagram` and `pump`. Not started.
- Order: the timer's road step, then the bound in the induction and the `unit_turn` clause, then the two path-failed arms.

## The sole-taker rule is built (2026-12-30): the design above is done

The RCA (docs/rca/2026-12-30-one-answer-two-challenged-paths.md) is closed. `Paths::on_response` takes an answer only for
`path::sole_taker`; each path keeps the data of its nine newest sent challenges (`Path::sent`); `answer_counts` asks that no
other address count the data. `!other_takes` and `!sent_elsewhere` are facts the server's own run gives, so (1) and (2) of
`dg_left` item 1 above no longer meet the collision.

Every `ensures` or statement predicate that now says less, all forced by the ruling:
- `path::response_data`: was "some path takes the data ==> a taking path is validated"; now "every sole taker is validated",
  with the converse added (newly validated ==> it was the sole taker) and "a data another path sent among its newest".
- `Paths::on_response`: `Some(q)` adds `sole_taker(q)`; the `None` arm says no path is the sole taker (was: none takes).
- `echoes::asked_too` (under `asks_fed`): another path sent the data among its newest (was: another path still waits on it).
  `rx_paths::out_unanswered` the same. `rx_paths::other_takes` counts a path that has the data among its newest.
- `shell` `paths_resp::frame_kept`: `sole_taker` (was `!other_takes`).
- `shell` `counted::takes_counted` and `lemma_held_counts`: conclude `counted_at` (the old `answer_counts`); `takes_counted`
  also says `claims_told` (what counts at an address was sent by a path of it). `lemma_view_counts`, `lemma_new_agree` the
  same.
- `shell` `master::answer_counts`: the second conjunct, `!counted_elsewhere` (opaque, for the rlimit of users).
- `shell` `critic::clauses::lemma_kept_answer_counts`: a new premise, that no other address counts the data.

Said more: `conn::chal_same` (recent data `<==>`), `conn_fed`, `asks_fed`, `paths_step`, `paths_heard`, `tr_same`, `used_on`
(`claims_kept`, `answers_alone`: no new claims and each answer alone), `validate_hs_path_b`, `validate_closed_b`
(`claims_kept`), `amps::amp_told` (no path is forgotten), `quictls` `feds::fed_none` (likewise).

Internal caps: `PATH_BYTES` 232 -> 312 (the ring), `conn_mem_cap` +1280 bytes, `H3S_PENDING_BYTES` -1280 by it,
`conn::asks` proof bound `0x5800` -> `0x6000`.

`answers_kept` and `pkt_kept` are still asked by `dg_left` / `rtts_step`. What removing them needs (read, not built):
- `pkt_kept`: `frame_kept` at frame `n` follows from the table there if (a) it is well formed, so a path not validated takes
  each of its newest data (`chals_by::lemma_newest_taken`), and (b) `claims_told` is an iff, so no other path has the data
  among its newest (`chal_same` keeps `recent` both ways). (a) is not there: `ld_resp::moved_chain`'s middle states have no
  `wf`, so `frame_moved`, `gap` and `pkt_moved` have to say `a.wf() ==> b.wf()`.
- `answers_kept`: `holds_answer` and `conn_fed::takes_fed` except `other_takes`, which counts another path's older answers; the
  server's rule does not look at those for a path that sent the data itself, so both have to except `sole_taker` instead.

Over 8,000,000 in `scripts/quick.sh shell/MOD` before this change and after, not touched: `paths_unit::lemma_level_got`,
`lemma_got_close` (8.0M), `roads::lemma_off_step` (8.4M).

## `answers_kept` and `pkt_kept` are gone (2026-12-30)

`dg_left` and `rtts_step` no longer ask that no answer was lost. What proves it:
- `counted::claims_told` is an iff: what counts for an address is among the newest sent of a path for it, and each of those counts.
- quic `conn_fed::takes_fed` excuses an answer only by `path::sole_taker`; `ld_resp::frame_moved`, `gap`, `pkt_moved` keep the
  table well formed.
- `paths_resp::lemma_frame_is_kept` gives `frame_kept` within a datagram; `paths_valid::lemma_step_answer` gives `holds_answer`
  for an address a unit first validated: the table before has the data as sole taker (`lemma_answer_table`), a path never
  validated takes each of its newest nine (`chals_by::lemma_newest_taken`), and no challenge is sent in a unit that opens a
  packet (`roads::heard_alone`).
`counted::lemma_held_takes` and `counted_taken` were deleted: the proof speaks of the table after the unit, not of what a path
took before it. The server needed no change.

The only premise left in `entry_left` is what a path's failure needs (item 2 above).

## The seven lemmas under 8M, and the two edge gaps closed (2026-12-30)

- Under 8M, statements unchanged: they lost their `hide`s; `shut_why::lemma_gone_why` and `sat::lemma_sat_open_send` are
  split. `lemma_gone_why` without hides was still 9M to 10M in the whole crate on four seeds though `dev.sh` said 44%.
- `master::since_drop` takes `h` and forgets only what went to the address (`unsent_to`, opaque); `validated_by`'s once more
  is `answered_at` (RCA docs/rca/2026-12-30-one-answer-two-challenged-paths.md). Open there: `path_failed`, `out_of_time`
  and `small_at` read raw responses.
- Seeds of one module in minutes: one Verus run with `--smt-option smt.random_seed=0 --log smt --log-dir D` (without the
  first option the text has no seed line and every replay is seed 0), then each `D/*.smt2` to the pinned z3 with that line
  changed.
- `origin/phase-cl-recpaths8` (172f25aa8) was not merged: its head is "WIP: cargo check only". It conflicts in
  `road_units.rs` and `road_upto.rs`; it changes `challenged` and `last_valid`.
- Gates red before this work and after it: `scripts/proof-callers.sh` (`lemma_rtts_step`, `lemma_since_heard`, 108 lines in
  tools/proof-uncalled.txt), `scripts/rfc-quantity.sh` (`paths_unit::Dg::first`).

## recpaths9: a validation fails where the server's timer fails it (phase-cl-recpaths9)

`path_failed`, `given_up` and `small_at` read `master::ask_met`: answered only by a counted answer (`taken_for`), so an answer to data
two addresses were sent leaves the validation out. RCA docs/rca/2026-12-30-one-answer-two-challenged-paths.md (closed). Split with
recpaths5: they keep the failing timer's road step; this branch takes `dg_left`, `entry_left` and the deadline invariant.
recpaths8 narrows `challenged` to answers got after the challenge (docs/rca/2026-12-30-an-answer-before-its-challenge.md): at that
merge `taken_for` takes the act's index too.


## recpaths9: the connection worked for has no deadline due (`wake::worked_run`)

Item (b) of `dg_left` item 2 is built, as a conjunct of `run_ok` beside `unit_turn` and no premise: a datagram's unit and a
backlog's have the due timers of the connection they work for served in the view before (`timers_run`: none but the ACKs' at or
before `now`; nothing at the clock's last value). The datagram's connection is the one its route names, the backlog's the one the
unit moved. The server's loop proves it from `unit_ahead` and the first half's served slot; `dg_left` can use it for the
`road_view` failed arm once a timer that fails a path has its road step (recpaths5). `server::part_work` reads over 8,000,000 in
`dev.sh`'s cut copy (on the base too) and is under it in `quick.sh`, seeds 0-4.

Left of item (a), the deadline bound: recpaths5's draft `chal_told` (docs/areas/cl-recpaths5.md, last section), with `taken_for`
for `answers_since`, in the joint induction beside `road_upto` and `rtts_upto`; its step over `Transmit` needs the round trips
told at the send and the server's active path the acts' `current_path` (no deadline due, above, and the timer's road step).

### The deadline bound: what `quic` says (2026-12-30)

`conn_paths_sent` says it already: `path_heard::asked_pto(.., conn_chal_pto(old, d.path))`, every `Asked` a poll adds has
`pto_us` the larger `rtt_base` of the active path's and the sending path's round trips (cl-quits' be86a3b34 and cab7be3d3, on
`phase-srv-int`; picked onto this branch, seeds 0-4 of the modules that use them). An earlier note here called it missing: this
branch did not have the two commits.

`shell/chal_wait.rs`: `lemma_chal_wait` (at a view where the active path is to `current_path` and the round trips are told,
`waits_until(.., t, x) == t + 3 * conn_chal_pto(s, q)`); `chal_told`, the invariant over the path histories' `Asked` entries;
`lemma_chal_kept` (no history gains one, the acts grow) and `lemma_chal_send` (one send, from `conn_paths_sent` and those
facts at the view it was sent from). `lemma_chal_kept` and `lemma_chal_send` have no caller.

Left: (1) `chal_told` over a whole `Transmit` unit, along `sent_ok`'s chain, which needs `conn_paths_sent` out of each
`transmit_step` and the road, round trips and `max_ack_delay` at each chain state; (2) the other units by `lemma_chal_kept`, in
the joint induction with `road_upto` and `rtts_upto`; (3) a view in `road_view`'s second arm that sends: it needs the timer's
road step (recpaths5); (4) `dg_left`'s two failed arms from (1) to (3) and `worked_run`.

`dev.sh` verifies with `--no-lifetime`: a borrow error in proof code passes it. Run `quick.sh` on a changed module before Ready.

## cl-recpaths8: the join, first Ready

In: recpaths7, dgleft up to 55029c2f7, phase-srv-int. Not in: recpaths5 and recpaths9/10 (pathact's join takes them).

Choices made at the merge:
- `master::last_valid`'s tie-break of several validated addresses is `master::progress::last_answered`, opaque, with the same
  body. A lemma that reads it reveals it (the recursion's copy and the public fn are one only then), and
  `home::lemma_answered_one` says what it gives.
- srv-int lets the timer's fall back start the second validation a path still owes (RFC 9000 §8.2.1); recpaths had "the timer
  only abandons". Both hold of `chals_held`: the challenge drawn is owed, not sent, so no path answers for more. So
  `lemma_step_timed` asks `chals_held`, and `lemma_step_trans` lets a packet's step into a packet's only.
- `hide` of a fn that is already `#[verifier::opaque]` stops Verus with an internal error (`sat::lemma_sat_held`), and `hide`
  of a fn that a spec's recursion calls cuts it from the recursion's copy (`road_upto::lemma_failed_to`, `waits_until`).

Checked: the modules changed, seed 0. The whole crates and seeds 1-4 are the integrator's. Close to the cap:
`road_units::lemma_shell_path` (7.3M), `paths_lasts::lemma_unit_laid` (6.2M).

Left for the join: `gone_tls::lemma_newborn_tls` and `units_g::dgram` `datagram` are over the cap here; main's splits have them.
proof-callers was not run on this head.

## cl-recpaths8: the datagram's road step, but for a path left behind (`road_late`)

`open_carried` was proved already (`paths_cases::lemma_open_carried`), and `paths_held` does not ask it.

`road_left` asked of every datagram of a connection whose path the acts hold failed. It now asks only of one after which the server
stayed there, the acts no longer hold it failed, and they are elsewhere (`road_late::left_behind`). The rest is proved: where the server
moved, the acts move with it whatever they were on before; where it stayed and the path is failed still, `road_view` allows it.

What is left is not only unproved (row mm-late-answer): the server can be there, since one turn runs one due timer. The mend is in the
server (the overdue timer of a connection run before its datagram and its sends), which quinn and ngtcp2 get from their drive loops as
far as I know (not read for this). It is not built here: it also gives `sends_settled` (recpaths10) and touches the turn's proofs.

Seen on the way: `left_behind` is opaque, without it `lemma_road_late` costs 60M.

Checked at 64d9fc6ee, seed 0: `shell/{road_late,road_joined,road_dgram,paths_join,act_ok,assembly}`, cargo test, textgate, stub-gate,
deps-gate, escape-gate, comment_gate, proof-callers. Seeds 1-4 and the whole crate are the integrator's.

## recpaths10: `chal_told` over a `Transmit` unit

Built (no premise added, no ensures weakened): `shell/chal_unit.rs`, `lemma_chal_transmit`: at a view where the path the acts are
on is settled (`chal_went::settled_on`: not failed) and `starts` holds (round trips told, the active path the acts'
`current_path`, the peer's `max_ack_delay`, `chal_told`), the unit's whole acts keep `chal_told`. `chal_poll.rs`: what one poll
is to a connection (a challenge comes only of the connection as it was; no poll takes an RTT sample). `chal_went.rs`: what a
transmit adds to the acts does not move a challenge's wait, with no `sends_calm` premise. `lemma_chal_send` now asks only the
wait at the send, and only of a datagram with a challenge.

`hide`s cost here (verus-proof-techniques move 14): all of chal_unit's were over 150% and under 11% with none. `dev.sh` on one
fn strips the idle ones, so it read 8.9% where the module read 150%.

Left: items (2) to (4) above. (3) waits on the failing timer's road step.

### Items (2): `chal_told` at every view (`shell/chal_run.rs`)

`lemma_chals_upto`: `chal_told` at every view of a run, from `road_upto`, `rtts_upto` and the open `sends_settled`. Per unit it is
`lemma_chals_step` (takes `road_upto`, `rtts_upto`, `chals_upto` and `sends_settled_at` of the one view), so a joint induction with
the road step can call it. A unit that sends nothing keeps it (`chal_kept`), a connection born in a unit has no challenge, a
transmit keeps it (`chal_unit`). No premise added, no ensures weakened; no caller yet.

Open, what `sends_settled` and `dg_left`'s two failed arms need:
- at a view where the acts hold the current path failed, the server's timer has not yet failed it. `wake::worked_run` covers a
  datagram's and a backlog's unit, not a transmit's;
- the other direction of `chal_told`: each challenge the acts wait on is one the server still times (`Asked` in the path's history,
  unanswered), so that a failed one is a deadline passed; with recpaths5's road step for where the server then goes.

`shell/chal_due.rs`, `lemma_act_asked` (the first half of the other direction, from `asks::asks_told`): an act that sent `d` to a
path's address, the only one with `d`, is in that path's history with the wait the statement gives it. No caller yet. The path's history now says that
a sent challenge is not replaced while its time runs (`path_run::val_may`'s `Started` arm; `Paths::start_challenge`,
`Connection::challenge_path` and `ask_if` ask it of their callers, all of which already did only that: no behaviour changed, so no
RCA), and `path_run::lemma_still_waits`: an `Asked` with no expiry or answer since is still waited, or was sent short of 1200
bytes on a path an earlier answer validated. Owed: the shell half (with `worked_run`, an act whose wait is over has an expiry or
an answer after its `Asked`), that an answered one is a counted answer, and recpaths5's road step. Two acts with one data (draws
that met) are not covered.

Checked: `quick.sh quic` (whole, seed 0); `quic/path`, `quic/api_spec::path_run`, `quic/conn/cids.rs` seeds 0-4 with `dev.sh`;
`quick.sh` on `shell/{amps,mtu_acts,paths_valid,home_used,home_full,home_room,chal_wait,chal_due}`; `cargo test --workspace`;
textgate. Whole `shell` not run here.

`chal_due::lemma_wait_over` is the shell half: where the connection has served its due timers and the statement's wait for an act
is over, the path's history ended that challenge after its `Asked` (`ended_after`: given up, replaced once over, or answered), or
it went short of 1200 bytes on a path an earlier answer validated. No caller yet. Owed for `dg_left`'s failed arms: an answer in
the history is one the acts count (`taken_for`); an expiry moves the server where the acts go (recpaths5's road step).

### Answered in the history, counted by the acts (read, not proved)

`taken_for` needs every `Answered(d)` of a path's history to be an answer the acts count (`master::answer_counts`: `d` among the
newest `MAX_PAST + 1` sent to the address, and sent to no other). `amps::lemma_fed_valid` proves it for the answer that first
validates a path only (`chals_by::lemma_first_answer`, which asks `!validated_in`). For a later one the window is in doubt:
`past_trim` drops by count, not by age, so a kept challenge stays while later ones are answered and not kept, and the server may
then take an answer to one more than `MAX_PAST + 1` sends old. Whether a run reaches that where it matters (a path not yet
confirmed for 1200 bytes, whose later challenges all go in 1200 and confirm it when answered) is not shown either way. It is the
next thing to settle for `dg_left`'s failed arms, as a lemma of `quic`'s history or as a fix.

## cl-recpaths12: `mm-late-answer` is a missing proof, not a server bug

Joined: pathact (cec029bd6), recpaths8 (41429871f), recpaths10 (fcaaa248f, for `chal_run`, `chal_due`). No proof changed.

The turn serves the work's connection's due timer before the datagram (`server::unit_ahead`, `wake::worked_run`), and every view's
clock is below `u64::MAX` (`master_proof::lemma_clock_low`), so `timers_run` is never vacuous. What `road_left`'s datagram arm and
`chal_run::sends_settled` both need is one fact of a view: a server whose due timers are served is on no path the acts hold failed.
Under `road_view` it gives road = `current_path` and not failed. It is not proved: `timers_run` speaks of the deadlines the server
holds, and the acts' failure speaks of every challenge they sent, so it needs the converse of `chal_told` (history and acts, one by
one), answers in the history counted by the acts, and the timer's road step. Paths are never evicted (`evict_for_new` has no
caller), so a forgotten path is no counterexample.

For `sends_settled`, also a transmit arm of `wake::worked_run`. Read, not built: the served slot and a datagram's existing
connection have it (`transmit_step` keeps `v_timers_later`, `wake::ready`); a connection the datagram made has no ensures of its
timers (`accepted_ok`, `quic::accept_conn`), and `Server::part` on a draw without four new IDs sends without serving.


Checked: `quick.sh shell/{road_late,road_joined}` seeds 0-4; `shell/{chal_run,chal_due,chal_unit,assembly}` seed 0; `cargo test
--workspace`, textgate, stub-gate, deps-gate, escape-gate, comment gate. proof-callers is red on MAX_UNCALLED alone (86 lines, 84
allowed: recpaths10's two lemmas listed), left to the merge. Whole `shell` not run.

## cl-recpaths12: a transmit while a validation is over

`served_paths` states the fact rows `mm-late-answer` and `mm-rec-paths` need at one connection (`paths_served`): no
challenge sent and still waited for is over. A served timer gives it, a new connection has it, a send keeps it, and so
does every call that sends nothing and adds no path.

The turn's sends follow from it. One case needs the last part: `work_rest` after `serve_again`, whose draw may be starved
while the connection was served earlier in the same turn. It is not proved: `receive` may add a path, and
`lemma_served_on` allows none.

`Server::part` does not follow. `serve_first` on a starved draw runs no timer and the step still transmits. Looked at:

- redraw: the random source is the I/O trait's, so no number of draws has to give fresh IDs;
- tell, then end, in two `Part` units: the run takes one work step a turn (`compose::stretch`);
- end in the one unit: `part_step` with `!end` ends only a connection that is not open or not started;
- skip the transmit: the step would leave the connection unswept (`flushed`).

What closes it is a change outside the step: quic's `poll_transmit` sending nothing on a path whose validation is over
(this closes the turn's starved case too), or a wider `part_step`. Neither was made here.

### After it: the timer is served without IDs

The two cases above came from one cause: the timer unit was put off when its draw held no four new IDs
(rca/2026-12-31-starved-timer-sent-late.md). `Connection::on_timeout` now takes `ids`, and without it issues none. No turn
or part step leaves a due timer unserved, so neither quic's `poll_transmit` nor `part_step` changes, and the transmit arm
needs no excuse.
## The lead settled: an answer older than the newest sends was taken (cl-recpaths11, phase-cl-recpaths11)

The run exists (`crates/quic/tests/path.rs`, `an_answer_older_than_the_newest_sends_is_not_taken`), so no lemma of the history
could say otherwise: fixed in the server, RCA docs/rca/2026-12-30-a-kept-challenge-older-than-the-newest.md. `path::sole_taker`
asks `recent` of the taking path, and `path_run::answers_new` (in `path_ran`) says of each `Answered(d)` of a path's history that
`d` was among its newest `MAX_PAST + 1` sent by then. The statement did not change. That no other address was sent `d`
(`master::counted_elsewhere`) is still to be shown where the history's answer is used.

The merge of recpaths10 and recpaths5 into pathact: `chal_expired::unmet` did not verify (pathact's `taken_for` takes the act's
index); it asks it of each send now.

## A sent challenge that can still fail, act by act (cl-recpaths11, the failing timer's road step, part)

`chal_live::live_at` says that the send at act `n` has had no counted answer, no later challenge to that address, and no packet
from it since its wait was over. It begins at the send (`lemma_live_start`), stays over acts that do none of the three
(`lemma_live_grown`), and once the wait is over on a path not validated it is `path_failed` (`lemma_live_failed`). It takes the
place of `chal_expired::unmet`, which had no user. Over a unit:

- a datagram that leaves the path holding the challenge: no counted answer (`chal_dgram::lemma_live_unit`, by the new conjunct of
  quic's `conn_fed::takes_fed`: an answer that stays held was sent to another path);
- no packet at or after the deadline: the connection had its due timers served, and every act of the unit says its clock read
  (`chal_time::lemma_heard_early`).

That every path timing a challenge has such a send is `chal_still::live_told`; a unit that is no transmit keeps it (`lemma_told_unit`, the served timers by `lemma_served_datagram`, `lemma_served_pump`).

Not yet: the transmit (the send that times a challenge is `lemma_live_start`'s; which send it is needs `chals_upto`'s wait, so
`sends_settled`, and that no later send of the poll asked the address again), the run's induction. At a view, a challenge past its deadline on an address the server has not validated is `path_failed`
(`chal_still::lemma_told_failed`); owed there is the validated path (`carried_full` and `mtu_ok` against the acts). None
of these lemmas has a caller yet, so nothing has left the premise.

In `chal_still` a `hide` cost more than it saved (6% of the cap without, over it with), and the open form of `roads::open_slot`
in a `requires` ran it out: the lemmas take the opaque name.

Checked: `quick.sh quic` whole, seed 0, for the conjunct's first form; `quick.sh` seeds 0-4 on `quic/api_spec::{conn_fed,path_run}`,
`quictls/qsg::rans` and `shell/{chal_live,chal_dgram,chal_time,chal_still,paths_valid,amps}`; `cargo test --workspace`. Whole
`shell` not run. `dev.sh` passed `chal_time` on the seeds where `quick.sh` failed it: the module's shared process is what counts.

## cl-recpaths13: what needs no other branch

The branch starts from phase-cl-recpaths11, and phase-srv-int is **not merged** into it. The merge conflicts in
`rfc_tokens.rs`, `critic/clauses.rs` and `units_g/dgram.rs`, and the last is one of meaning, for the integrator: phase-srv-int
lets a datagram routed to Version Negotiation that ends in a reset token be a reset (`by_owner`), so recpaths11's ensures
`route_spec is VersionNegotiation ==> r.0.0 is None` (`datagram/routed` in `units.rs`, with the `m_vn` bounds of `server.rs`)
are false of that code. Keeping them would take weakening an ensures.

- Sending starts no new path validation: `quic`'s `api_spec::path_sent::{lemma_sent_no_validation, lemma_sent_timed}`. A path
  keeps its state and its challenge over every call but a datagram on it, and a challenge newly timed rode a datagram sent on it.
  No caller yet (the transmit step of `chal_live::live_at`).
- No other address was sent the data where the history's answer is used: `chal_answered::lemma_history_counted`. An
  `Answered(d)` that a path's history takes in a unit that is no transmit is brought by an act of that unit, and that act's
  answer is counted (`counted_here`: `answer_counts` of the path's address, so also not `counted_elsewhere`). No caller yet.

In `lemma_history_counted` a `hide` cost more than it saved (over the cap with, 14% without).

### The validated path's case of the timer (1(b)): one fix, the lemma not proved

What `chal_still::lemma_told_failed` lacks for a validated path: the server marks such a path (`mtu_failed`) only where
`!mtu_ok`, so there the acts must say `!carried_full`. Read, not proved:

- Fixed: an answer to the challenge out took that one's size alone, though a kept one with the same data had gone in 1200
  bytes (docs/rca/2026-12-31-the-1200-bytes-a-drawn-twice-challenge-carried.md). Without it the statement below is false.
- Owed in `quic` (a lemma of `val_run`): the current challenge and `past` together hold every one of the newest
  `MAX_PAST + 1` asked in 1200 bytes, or `mtu_ok`. So an answer to data sent padded among those newest makes the path
  `mtu_ok` (`mtu_ok` is never taken back).
- Owed in the shell: an act's datagram of 1200 bytes carrying `d` is an `Asked { data: d, padded: true }` of the history (the
  converse of `mtu_acts::lemma_full_sent`), then over the run `carried_full(h, a, x) ==>` every path of `x` is `mtu_ok`.
- **Open, not settled:** that last line also needs `carried_full`'s Handshake disjunct, which is not `since_drop`, to hold
  of a path the server forgot and made again. Whether a run can forget the handshake's path was not looked into. If it can,
  the new path is not `mtu_ok` while the acts say 1200 bytes go there.

### The transmit step of `live_told` (item 2), with the wait's premise as a hypothesis

`chal_sends::lemma_told_transmit`: from the view a `Transmit` unit starts at (`chal_unit::starts`), on the path the acts are
on and not failed (`chal_went::settled_on`, which is `sends_settled`'s fact), the unit keeps `live_told`. A datagram with a
PATH_CHALLENGE is the live send of its path (`lemma_live_start`, by `chal_unit`'s equality of the two waits); any other leaves
what each path times. By `quic`'s `api_spec::path_sent::{lemma_sent_timed, lemma_sent_asked}`. No caller yet: the run's
induction (item 3), which also owes `trs_lawful`, `addrs_apart` and the table's keys at the unit's start.

`chal_still::send_live` now takes the statement's time and the server's clock apart (`clock`: a deadline past the clock's
largest value is that value), so `lemma_told_failed` asks `last_now < u64::MAX`, as `lemma_told_unit` already does.

### The transmit arm

`wake::worked_run` now says of a `Transmit` unit that an open connection has no validation over on any path (`wake::sent_run`), so every run
`theorem::run_ok` accepts has it. How the server shows it at its three transmits:

- the timer half: the timer's unit leaves the connection's timers later than the clock (`served_paths::lemma_run_may_send`);
- the second half and `Server::part`: the connection was served (again, or ahead of the work), and `served_run::lemma_may_over` keeps
  `may_send` over the units after that. A stretch is `served_run::dry` if it has no timer's unit and transmits only for connections that are
  no longer open (a reset's answer). The work's functions ensure it of the units they add.

A lemma over a stretch of the run needs what the stretch holds: `compose::ran` says only which unit is the work's, so `dry` is its own ensures.

### What is left of the one fact (row mm-late-answer)

To show: a server whose due timers are served is on no path the acts hold failed (`master::path_failed`). From the acts' side that takes,
each a piece not yet proved over a run:

- `chal_wait::chal_told` and `asks_told` at every view, so that `chal_due::lemma_wait_over` applies to the act `path_failed` names;
- its premise that the data of that challenge went in one act only (`asks_at(h, a, n2, d, x) ==> n2 == n`): not found proved anywhere, and
  quic draws the data from the unit's random bytes, so look first at whether two draws can repeat in an accepted run;
- for each way `lemma_wait_over` says the history ended the challenge: expired (the path is then not the current one), answered (the acts
  then have a counted answer, `taken_for`, against `path_failed`), or a later challenge (the same question of the later act).

## cl-recpaths13: `live_told` at every view (`shell/chal_live_run`), recpaths12 merged

`lemma_lives_upto` takes `chal_still::live_told` over a run, to every view of every open connection, beside `chal_run`:
a connection born in the unit times no challenge; a unit that is no transmit is `lemma_told_unit` (where it opened a
packet, the connection's due timers were served); a transmit of this connection is `chal_sends::lemma_told_transmit`; one
of another leaves its acts. The path table's invariant goes with it: receive, accept, timeout, pump and transmit give it,
and the shell's own calls and a reset leave the table as it was (`quictls::qsg::feds`).

Its hypotheses, none a premise of the theorem: `sends_settled` (the path the acts are on has not failed where a transmit
begins), and `road_upto` and `rtts_upto` to the same view. `lemma_lives_step` is one view on, for the joint induction
that the proof of `sends_settled` will need. Still without a caller: nothing has left the premise.

Cost: every `hide` in this module was a loss (move 14 of verus-proof-techniques); it has none.

### What is left, in order

1. A server whose due timers are served is on no path the acts hold failed (`sends_settled`, `road_late::left_behind`).
   With `live_told` at every view a challenge sent and past its wait is, at a view, answered in the history, expired, or
   followed by a later challenge. Each still has to be tied to the acts: an answer in the history counted by them, an expiry
   to the path the server is then on (the timer's road step).
2. The validated path (`carried_full` and `mtu_ok` against the acts), in `lemma_told_failed`.
3. `dg_left`'s failed arms and `entry_left`.

Checked: `quick.sh shell/{chal_live_run,chal_run,road_upto,paths_valid,chal_answered,chal_still,chal_sends}` seeds 0-4,
`cargo test --workspace`, textgate. proof-callers is red: six lemmas of this line still have no caller
(`lemma_lives_upto`, `lemma_told_failed`, `lemma_history_counted`, `lemma_road_strayed`, `lemma_address_came`,
`lemma_came_stayed`), each waiting for item 1 or 3 above. Whole `shell` not run.

### Notes for the next two proofs (read, not proved)

For item 1, "answered in the history, counted by the acts" is already proved for a unit that is no transmit:
`chal_answered::lemma_history_counted` gives a `counted_here` at or after the acts the view before had, so it is after
every send to that address made by then. What is missing is the induction that keeps it over views (a transmit adds no
`Answered`), and the link from a send act to its `Asked` in the history without assuming that the data went in one act
only (`chal_due::lemma_act_asked` assumes it).

For item 2, the `quic` half: let `s` be `past`, followed by the current challenge when one is out and not owed. Over
`run_may` histories, the path is `mtu_ok`, or each `Asked` in 1200 bytes with `r <= MAX_PAST` asks after it has an entry
`(data, true)` in `s` with at most `r` entries after it. `val_may` lets `Asked` come only while a challenge is owed and
`Expired` only while none is, so no entry of `s` is one that was never sent; `past_push` and `past_trim` drop only an
entry with more than `MAX_PAST` after it; an answer that takes the current challenge out of `s` makes the path `mtu_ok`
if that one went in 1200 bytes. So `Answered(x)` of such an ask's data leaves `mtu_ok`.

## cl-recpaths14: item 1 was false of the server; fixed. What the induction has to carry

"A server whose due timers are served is on no path the acts hold failed" did not hold: a late answer to a short challenge, after a
later probe of 1200 bytes was given up, validated the path unmarked and put it back in the history
(docs/rca/2026-12-31-a-late-answer-past-a-lost-probe.md; quic `SpecPath::lost`, `path::shadowed`). `sends_settled`, `left_behind`, the
validated path and the timer's road step are **not proved**; nothing has left the premise.

Read, not proved:

- The answered / expired / followed account is not enough by itself: `master::path_failed` is of any send, and a later unanswered one
  clears none. The invariant has to be of each path of the table, by what its history gives (`val_run`):
  - usable (`Validated`, not `mtu_failed`): no send to its address of 1200 bytes is unmet past its wait, or `mtu_ok`;
  - not validated: every such send is older than what `lost` counts, so no late answer brings the path back unmarked;
  - the active one, not validated: each challenge of it given up was followed by a packet from there (`came_from`), for else the
    timer's unit had left the path.
  A timed challenge past the clock is the exception to all three (`lemma_told_failed`'s case): the timer's unit takes it away.
- "Answered" kept over views: a unit that is no transmit adds `Answered` entries, each counted by an act of the unit
  (`chal_answered::lemma_history_counted`); a transmit adds none. State it with the order, or it does not say which sends came first:
  for each `Answered(d)` at `j` of the history some `counted_here(a, z, x, d)` with `asks_data(a.take(z), x)` at least as long as the
  data asked in `t.take(j)`.
- `chal_told` finds a send by its data, so where data went twice it does not say which send a history entry is. `asks_told` gives the
  sends and the entries as one sequence in order: take the send by its place (the newest of the data), not by
  `chal_due::lemma_act_asked`'s premise that there is one.
- For item 3, open: a path marked `mtu_failed` leaves quic's history of validated ones, so `fall_back` goes elsewhere. The acts take it
  back once a packet came from there after the probe's wait (`path_failed` is then false), and `reverts_past` excuses only a lack of
  an ID, not `too_small`. So a later revert may differ. Either `last_valid` leaves out `too_small` addresses or quic's history keeps
  them; settle it with a run before the timer's road step.

## cl-recpaths15: row mm-revert-too-small: the run, and why only the statement can be at fault

Run: `shell/tests/respond_g.rs`, `a_revert_passes_over_a_path_that_carries_no_1200_bytes`. The client moves from `a` to `b` in
small datagrams; `b` is validated, the probe of 1200 bytes there is lost (the server marks `b` and reverts to `a`). The client
moves on to `n`; a packet it sent from `b` before comes after that and after the probe's time. The validation of `n` fails and
the server reverts to `a`.

`master` has it at `b`: the late packet is a `came_from` after the probe's wait, so `path_failed(b)` is false (until a
later probe of `b` is given up), and `last_valid` takes the newest `heard_at`, the packet at `b` that carried the answer. No
`Act::Path` to `a` passes there: `path_ok` asks an `Opened` last act, or `reverts_past`, which excuses `no_id_for` alone. So
`acts_allowed` is false of this run.

The server is not at fault. `b` carries no 1200 bytes (`master::too_small` still says so of it), and RFC 9000 §14.2: "it MUST
immediately cease sending QUIC packets, except for those in PMTU probes or those containing CONNECTION_CLOSE frames, on the
affected path". A server that reverts to `b` can send its data nowhere. Putting `b` back into quic's history would also need
`fall_back`'s ensures that the path it takes is usable (`usable(active) || Closed`) to be weakened. No change was made to
quic or master.

For the statement (done since, on the coordinator's ruling; row closed): the revert should pass over `too_small` as it passes over a
lack of an ID, that is, `last_homed` asks `!unusable` and `reverts_past` asks `unusable(x)` in place of `no_id_for(x)`.

Ruled and done: `reverts_past` asks `unusable(x)`, `revertible` asks `!too_small(x)`; witnesses both ways in
`critic/lawful.rs` (`lemma_reverts_past_a_small_path_allowed`, `lemma_reverts_to_small_rejects`).

## cl-recpaths15: the joint induction over the table's paths, so far

The invariant is `met_paths::met_told` of each path of the table, with the path's address `x`, over the acts of its life: the
history's challenges are the acts' sends to `x` in order (`asks_sent_to == asked_pairs`, matched by place, not by data); no act
sent `x` two; each answer in the history is one an act counted after at least as many sends; no timed challenge was replaced
(`path_met::none_replaced`); and 1200 bytes the history says the path carries, the acts have it carry. From it a usable path that
is served in time has not failed (`met_paths::lemma_usable_unfailed`).

Proved, one kind of unit at a time:
- a unit that is no transmit, of a path the table held, of an open connection whose timers were served
  (`met_units::lemma_met_unit`);
- one send (`met_sends::lemma_met_sent`), and any other act (`met_sends::lemma_met_other`).

Still to prove: the transmit unit as a chain of polls and acts; the timer unit (its timers are not served before it); a path new
to the table (and a connection born); the run induction; then the active unvalidated path and `sends_settled`.

Choices and findings:
- quic `answered_path` took a challenge of 1200 bytes older than the newest nine to say the path carries 1200 bytes; fixed
  (docs/rca/2026-12-31-a-wide-challenge-older-than-the-newest.md).
- `conn_fed` now says a validation started is so at the connection's clock at the latest, as it said of one given up.
- `hide` of the run predicates made every lemma of `met_units` run out of rlimit; with none they pass.

The transmit unit is done along its chain of polls (`met_chain::lemma_met_chain`).

The timer unit needs one fact of quic that no spec says yet: a validation the timer starts is over no timed challenge. In the
code it holds: `expire_paths` gives up every expired one first, and the probe of the path fallen back to leaves a timed path
as it is (`conn/timers.rs`, its ensures). But `paths_step` of the timer allows `Expired` and `Started` in any order, and
`val_may` allows a start over an expired challenge. So the clause goes on the timer step's spec (no server change).

Done since: `paths_step` of the timer says `path_heard::timer_free` (no `Started` over a timed challenge), proved at
`timeout_probe`, which starts one only on a path with none out (`needs_mtu_probe`). The timer's case of the induction is
`met_timer::lemma_met_timer`; the acts of the unit, which send nothing, are `met_chain::lemma_met_steps`.

Seen, not of this line: `quic::conn::rec_ack::rs_ack_after` takes 8533870 on seed 0, over the 8,000,000 of the rlimit gate,
here and on the accepted 5614715cd alike.

The table's invariant (`met_table::table_told`: each path told, every send to a path's address) now holds over each kind of unit
of a connection that was there: `lemma_table_timer`, `lemma_table_transmit`, `lemma_table_fed` (a path the unit added starts
told: nothing was sent to its address, its history sent no challenge, and 1200 bytes it says it carries came by a Handshake
packet, `met_units::lemma_unit_new`). Paths are never evicted (`evict_for_new` has no caller), which is what makes that so.

Still to prove, in order: the connection a datagram creates; the run induction, with its side facts of each view (`timers_run`,
`conn.now <= last_now`, the table's addresses apart and grown, a path ever held still held); the active unvalidated path; then
`chal_run::sends_settled`.

The connection a datagram creates is `met_born::lemma_table_born`, and the run induction is `met_views::lemma_table_upto`: at
every view, the table of every open connection is told (`table_told`) and the connection keeps its invariant.

For whoever proves beside these: a `quick.sh` run of a module does not apply the 8,000,000 cap (verus stops at 12,000,000), so
read the per-function counts in `target/quick/*.json`. `server_ok_run` and `run_ok` unfolded beside a unit's facts are beyond
the limit; `met_table::ran` keeps them opaque. A predicate that binds the table and the address map by a tuple `let` cannot use
its own quantifier: the trigger does not match.

Still to prove: the active unvalidated path; then `chal_run::sends_settled`.

The active unvalidated path, read and not proved. The fact cannot be "an active validated path carries no mark": the mark is set
only as a challenge expires (`path.rs`, `expire_one`) and the timer then falls back from a marked active path, but a later packet
from that address can move the connection back to it while the mark stands. The acts do not hold it failed then, since a packet
came from there after the probe's wait (`came_from`). So the fact to carry is: an active path that is marked was followed by
such a packet.

State at the end of this session. Item 2 is done for the table (`met_views::lemma_table_upto`); its two facts of the active
unvalidated path, and all of item 3, are not. No premise of the theorem has gone. `proof-callers` is red for seven lemmas that
wait for `sends_settled` (`lemma_table_upto`, `lemma_usable_unfailed`, `lemma_told_failed`, `lemma_lives_upto`,
`lemma_road_strayed`, `lemma_address_came`, `lemma_came_stayed`), and `tools/proof-uncalled.txt` is over `MAX_UNCALLED`.
Seeds 0-4 pass on `met_table`, `met_born`, `met_views`, `chal_live_run` (`chal_poll` seeds 1-4); `cargo test --workspace`
passed. Not run: seeds 1-4 of the other `met_*` modules and of the quic modules the timer clause changed; whole `shell`.

The fact of the road, in the acts' words, is that the address the connection is on has not failed (`sends_settled`'s second
half). Two of its steps are proved (`met_road`): a packet the connection follows clears the address it came from, marked or not
yet validated (`lemma_followed_unfailed`), so a move back to such a path is covered; and at a standing clock the address does not
fail unless a new send's wait is over already (`lemma_unfailed_kept`). Both wait for a caller, which makes `proof-callers` red for nine lemmas.

The step left is the clock moving on. It needs a fact of every path of the table that no invariant holds yet: each unanswered
send to it is either the challenge out, with the deadline the send's wait ends at (`chal_wait::chal_told` gives that of a
history entry), or one whose wait was over when the challenge was given up. With served timers that leaves the road no send
whose wait has just ended. It is one more joint induction with `lives_upto`, a step for each kind of unit; after it the timer's
fall back takes `met_paths::lemma_usable_unfailed`, and `chal_live_run::lemma_lives_upto`, taken in the same induction, gives `sends_settled`.

Correction to the step above, and its state. `chal_told` finds a send's wait by the challenge's data, which may go twice, so it
does not give the wait of a particular unanswered send. `met_waits::waits_placed` matches each `Asked` of a path's history to
the act at its place among the sends to the address. Proved: it holds on while the history gains no `Asked`
(`lemma_waits_grown`), it takes one send with its wait (`lemma_waits_sent`), and with it an unanswered send whose wait is not
over by the clock is the challenge out, with that deadline, or was short on a validated path (`lemma_unmet_waits`). No new
induction is needed for that last fact beyond `waits_placed` itself. All three wait for a caller.

Left, in order:
1. `waits_placed` of each path of the table at every view. A unit that is no transmit, and a new path or connection, add no
   `Asked`: `lemma_waits_grown`, or nothing to show. A transmit needs the chain of `met_chain` with each send's wait
   (`waits_until == Asked_now + 3 * Asked_pto_us`, which `chal_run`'s step has for `chal_told`).
2. `lemma_unmet_waits`'s clock premise on `Started`: `amps::expired_by` says it of `Expired` alone; `conn_fed` gives both.
3. The road's induction over `met_road` and `met_paths::lemma_usable_unfailed`. A transmit needs the fact to begin with, and
   the road's step (`road_joined::lemma_road_step`, from `road_left`) and `rtts_step` (from `dg_left`, a premise of the theorem)
   are stated over whole runs, so `sends_settled` needs them taken one view at a time first.

Step 1, so far. `met_waits_chain::lemma_waits_chain` carries each send's wait along a transmit's polls, and `met_waits_table`
states it of a whole table (`waits_table`) over the two kinds of unit: `lemma_waits_quiet` (no challenge sent: datagram,
pump, timer, a transmit of another connection, a birth with `a` empty) and `lemma_waits_transmit`. What is left of step 1 is
the run induction: for each unit kind, `quiet_path` of every path of the table from what `met_views` and `met_born` already
derive, and at a transmit of the connection the premises `chal_live_run::lemma_sent_from` derives (`starts`, `settled_on`).
The last makes it one more member of the joint induction with `lives_upto`, and needs `sends_settled` of the view, as
`chals_upto` does. Steps 2 and 3 are not begun.

`met_waits_chain` and `met_waits` were made stable over seeds by hiding `waits_until`.

## cl-recpaths16: the joined induction

`settled_run::joined_upto(m)` conjoins `road_upto`, `rtts_upto`, `chals_upto`, `lives_upto` and `path_upto` (`due_at`: the active
path's address has not failed, or the path's time is over; `waits_at`: `waits_table`) over every open connection at every view up to
`m`. `settled_joined::lemma_joined_next` takes it from `m` to `m + 1`, and `lemma_joined_run` gives `sends_settled` and
`dg_left` from it (`settled_run::lemma_joined_gives`). Its one premise is `road_left`: `paths_join` calls it, and `dg_left` is no
longer a conjunct of `paths_held`, so the theorem asks less.

The waits: `settled_waits` (born, another's transmit, own transmit, every other unit). `due_at`: `settled_due`, a usable path at
any view (`lemma_due_usable`), a connection born (`lemma_due_born`), its own transmit (`lemma_due_own`: sends at the view's clock
do not make a settled path fail), the shell's units and observations (`lemma_due_quiet`), a timer (`lemma_due_timer`: a path whose
time is over gives way to a usable one), a datagram or pump that keeps the path or goes to a usable one (`lemma_due_dgram`).

Checks: every changed module of `quic`, `quictls` and `shell`, and the users of the changed lemmas, by `quick.sh` on seeds 0-4
verify with every fn under 8M. The nearest: `quic::Paths::abandon_at` 7.98M, `shell::roads::lemma_new_opened` 7.74M. The merge with
`phase-land-paths` had left `server::datagram_unit` without the proof of its `dry` clause and `work_rest` at 8.6M; the first now
comes from `lemma_dgram_done`, and the second has its transmit half in `rest_sent`. No crate was run whole.

### The last case (row mm-moved-unasked, closed)
A datagram's or pump's unit that changes the active path to one that cannot be used. `quic` now says it: `path::stays_home` (a
usable active path is left only for a usable one) holds of every step that chooses no path, and of a receive
`ld_resp::homed` / `followed::homed_since`: or the new active path is the datagram's, and a 1-RTT packet that did more than probe
is among those added to `rx_log`. `quictls` passes it on with `rx_followed`. `shell::settled_joined::lemma_due_moved` finds that
packet's `Opened` act among the unit's (`roads::lemma_plains_told`) and shows the address has not failed: no send and no clock read
among the unit's acts, so the packet is no earlier than any wait that is over.

Found on the way: a `hide` in a body over this run cost more than it saved in most of these lemmas (`lemma_due_usable`,
`lemma_own_unit`, `lemma_road_same`, `lemma_path_next` ran out with hides and pass without, moves 14 and 24).

The joined induction needed none of `lemma_lives_upto`, `lemma_followed_unfailed`, `lemma_unfailed_kept` and `lemma_waits_sent`
(named above), so they are gone and `proof-callers` passes again.

## cl-recpaths17

Split first: `Paths::abandon_at` (7.98M) and `roads::lemma_new_opened` (7.74M) are under 4.1M on seeds 0-4.

The timer's arm of `road_left` is proved and gone from the premise. It was false of a lawful run, by the account: see
docs/rca/2027-01-01-a-revert-the-account-left-out.md. `strays` is now any timer that changes the path, and `strayed` writes
the act if the new path is not the one validated last, as before, or if the acts do not have the server there (`off_stated`).
The second is said for any longer history and any life with the slot's transport parameters, so that no lemma has to carry
`current_path` from the slot's history to the run's. By reading, not proved: of a run whose account said enough it adds no
act, for `current_path` reads of a life its transport parameters alone (`odcid` is read for the Initial keys and by `act_ok`, by
nothing that `current_path` calls) and of the history only the events that its acts name.

The datagram arm is proved too, and `road_left`, `paths_held` and `acts_left`'s `held` are gone. A datagram or a pump that reads for a
connection found its timers served (`wake::routed_run`, `moved_run`), so by the joined invariant its path has not failed
(`settled_run::lemma_timed_road`): `road_unproved`'s second case was never reached, and `road_late.rs` is deleted. One that leaves
the slot as it was appends nothing and moves nothing (`road_joined::lemma_road_quiet`). The joined induction now takes no premise
and gives the road step (`settled_joined::lemma_joined_roads`). Deleted as uncalled: `lemma_chals_upto`, `lemma_told_failed`,
`lemma_wait_over` and what only they called.

Measured (seeds 0-4, the changed modules and their users together): all verify. Nearest the 8,000,000 cap:
`chal_live_run::lemma_else_same` at 7.49M (seed 3; not changed here, and `hide`s in it make it run out) and
`paths_lasts::lemma_queued_step` at 7.03M.
