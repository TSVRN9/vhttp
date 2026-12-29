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

**What `paths_unit` is to do** (its `d` and `e` come from the chain, not from `log_ran`):

1. In the proof that builds `Dg` for a `receive`: call `lemma_moved_receive`, then
   `quictls::api_spec::qs_ran::lemma_moved_states(c, r, pa, pb, log, n0, now, hs, path)` with `c`, `log`, `n0`, `now` as
   `Dg` has them, `pa`/`pb` the slot's table before and after, `hs` the handshake's path before, `path` the datagram's. It
   returns `ts`: `ts[k]` = history and table before entry `n0 + k`, `ts[0] = (c, pa)`, `ts[k].0` satisfies `log_ran(c, _,
   log.take(n0 + k), n0, now)`, and between `ts[k]` and `ts[k + 1]` both `entry_moved` and `entry_ran` hold of that entry.
2. `Dg` gets fields `ts`, `hs`, `path`, and `runs()` those facts. `all_held` becomes: for each `k` with `log[k] is Got`,
   `pkt_held(.., d, e, ..)` with `d = ts[k - n0].0`, `e = ts[k - n0 + 1].0`, no longer over every `d`, `e` that `log_ran`
   admits (of those `frames_told` is false). The lemmas that now pick `d` out of `log_ran(c, e, log.take(k + 1), ..)` take
   `ts[k - n0].0` instead; the premise of `lemma_dg_views` stays `log_ran`.
3. The `frames_told` of `pkt_held` is `lemma_dgram_told(h, m, ts, qs, os, log, n0, hs, path, now, len)` with
   `qs[k] = laid(n0 + k)` and `os[k]` the act `moved(..)` of entry `n0 + k`. Its premises (`dgram_read`):
   - `addrs_apart(m)`, `m[path]` = the datagram's address, `no_drop` of each `qs[k]`;
   - `same_agree(qs[k + 1], qs[k].push(os[k]))` for a `Got` entry, `same_agree(qs[k + 1], qs[k])` otherwise. Where the two
     differ only by recovery's acts this is `lemma_same_strip`; a TLS entry's act validates and asks nothing, to be shown;
   - `near_agree(qs[0], pa)`: `lemma_view_near`, under `answers_kept`;
   - before a 1-RTT entry, `frame_agree(qs[0], pa)` (`lemma_view_agree`, when the view's connection processed a Handshake
     packet) or a Handshake entry earlier in the datagram (`shook`): that there is one is to be shown from the handshake
     being complete;
   - `pkt_kept` at each 1-RTT entry (row mm-past-full: no answer lost at any frame), over every inner `moved_chain` from
     `ts[k]`. It stays a premise, like `answers_kept`.
   The other two conjuncts of `pkt_held` (`m[w]`, the Initial and Handshake spaces) stay premises over `ts`.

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

`paths_lasting::lemma_tab_step_lasting`: a pump step keeps `all_lasting` of the acts, one `Persist` per declared path, so an induction over
the steps can call it (`ripe`: `level`, `fresh` and the paths' estimators per declared path; `counted_anew` as `home_lasting` has it).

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

`paths_packet` carries every space over one packet. `view_all`: every path has the acts' round trip, and every space whose keys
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
It takes `Dg::runs` (history, table, log; no step starts a path; the 1-RTT keys are kept; every loss pass of the entries' steps is
by the threshold of path `g.w`, `ld_on(c, r, w)`), `Dg::begun` (`view_all`, `ledger`, the time, TLS and the packets where the
entries begin) and `Dg::all_held`: of each packet entered `pkt_held`, at the acts before **that packet** (not before the datagram):
`m[w]` is where the acts have the connection (the road hypothesis); `frames_told`; and an Initial or Handshake packet's space is
still in use after it. `tp_is`, `tab_home`, `apart_all` and the time are derived inside from `runs` and `begun`.

`ld_on` is no longer assumed. `quic::api_spec::ld_heard::theorem_heard_on_rfc9002_6_1_2` (and `ld_path::lemma_on_datagram_path`):
a datagram's loss passes are all by the path the connection was on as it arrived. `quictls::qsg::rans::lemma_read_receive`: so of
the whole of a `receive` on a connection that has its 1-RTT keys, `w` being the slot of its active path before the call. **Not of
the `receive` that completes the handshake**: its refeed reads the path active after the first pass, and that this is the same one
is not proved (a `Moved` event needs a 1-RTT packet or a NEW_CONNECTION_ID frame, and `rx_rec_ev_ok` alone excludes neither of an
Initial or Handshake packet). Neither is of the pump of a kept datagram.

Not done: `lemma_dg_views` has no caller, so `heard_kept` is still a premise. Next:
- `runs` and `begun` of a server run's `receive`. `receive` takes no step of recovery before its entries (`rans::ran` is
  `log_ran(a.ld, b.ld)`), so `c` is the history before the unit and `first()` the life's acts: `begun` is `view_all` and `ledger`
  **at the view before**. Nothing proves `view_all` of a view: the run's induction (`paths_run`) carries the round trips only. It
  has to carry `view_all` (the largest acknowledged and the undecided records of each space too) over every unit, the quiet ones
  included, whose timer's loss passes decide packets (`lemma_all_idle` is for steps of no frame only; `paths_calm` keeps the round
  trips alone).
- the said acts and `Act::Path` after the entries, and `paths_run` calling it.
- `Pump`'s `Persist` and `Dropped` (the pump of a kept datagram); a datagram that brings a new path (`paths_walk::no_path`);
  `settled`, `all_verdicts`, `waits` and `nears` over several paths.

## The run (paths_run)

`paths_run::lemma_paths_views`: at every view of every run (the one after the last unit too), of every open slot with a life, the round trip of each path of the table is the
acts' (`rtt_view`), each path's bytes in flight are theirs and an address with no path is unmet (`flight_view`), and each window is theirs
(`paths_fits_run::told_view`). Premises:
- `heard_kept`: a unit in which a slot that was there takes up a datagram (one delivered to it, or its pump of the one it keeps) keeps
  the round trips (`rtt_kept_at`: of a slot open after unit `i`, told before it). **This is what is open of the round trip.** The walk
  (`paths_walk`, `paths_view`) is the middle of the datagram's case, and takes the road hypothesis
  (`m[w] == current_path(acts before the datagram)`, row mm-path-act) and `paths_walk::frames_told`; neither is a premise of the run lemma
  yet, because `paths_unit::lemma_dg_views`, which calls the walk, has no caller.
- `lasting_views`: step 6's `all_lasting` at each view (not discharged: `paths_lasting::lemma_tab_step_lasting` has no induction over it).
- `paths_fits_run::told_views`: the windows, which branch phase-cl-recpaths3 proves (since f2f3a7c1e it is `windows_told`: `cwnd` only,
  not `paths_home::same_cwnd`, so `paths_told` itself is not concluded).

Proved inside it: every unit that takes up no datagram (another slot's, a transmit, a timer, an observation, a pump of a slot that keeps
none) keeps the round trips (`lemma_kept_quiet`), over `paths_calm` (now also over a step that starts a new path) and
`quic::api_spec::ld_batches::lemma_batch_sent` (every record of a waiting batch is on a path it was sent on, so `batch_known` holds).
A connection's first unit keeps them (`lemma_kept_born`): its life has sent nothing in flight, so recovery has taken no sample
(`ld_batches::lemma_unsent_rtt`) and the acts have none. The bytes in flight and the unmet addresses are `paths_rtt::lemma_paths_flights`.

## Step 7 (branch phase-cl-recpaths3): the datagram, where no record made room

- `quic::api_spec::ld_fits_on`: the send gate on any path `q` (`lemma_fits_on`, `lemma_even_on`, `lemma_no_room_on`).
- `paths_fits::lemma_path_fits`: under `paths_from` (the unit's start, with `paths_told` at its view), a datagram of a transmit with a packet
  in flight that takes nothing of the records kept for probes (`!takes_reserve`), or before which no record made room, has
  `path_fits`: `none_kept` and `flight + ps_flight <= cwnd` on its own address, or it is the probe of a PTO.
- `paths_fits_run::lemma_data_fits_end`: of every whole life of a run, `data_fits` (every datagram of data with a packet in flight has
  `path_fits` after the acts before it), given `told_views`: `paths_fits::windows_told` (each path's `cwnd` is the acts'; `addrs_apart`) of each open slot at each view. `lemma_path_fits` is called there.
- Not done: (a) a `takes_reserve` datagram after a poll of its transmit made room: needs the window and `queue_told` carried over `Pump`
  steps per path (`home_cc::lemma_window_weave` is path 0); (b) wiring `data_fits` into `act_ok` (`paths_here`), which waits for what proves
  `told_views` (step 4); (c) `grows_met`. `lemma_data_fits_end` has no caller until (b): `proof-callers` names it.
- Found: `paths_told`'s `same_window` compares the controller's `epoch`; recovery counts it up at each validation (`rec_step_validated`)
  and `master::cc` never does, so it cannot hold of a validated path. The step 7 lemmas ask only for `cwnd`. Told recpaths.
