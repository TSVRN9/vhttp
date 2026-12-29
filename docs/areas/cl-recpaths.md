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

## The give-up time of a challenge (2026-12-29)

cl-recpaths' own fix (5238c6fbc) is reverted: cl-pathact's fixed deadline is merged instead (a34efbb58). Checked on the merged tree:
quic and quictls whole (seed 0), 24 shell modules (seed 0), the modules resolved or about the deadline on seeds 0-4, cargo test of
quic, quictls and shell, textgate, rfc-quantity. Not checked: shell whole (rust_verify was killed for memory, six tries).
`shell::gone_lift::lemma_why_told` (cl-pathact's, unchanged by the merge) is 118% of the limit when its module runs alone.

## mm-past-full after the fixed deadline (2026-12-29; not built)

From reading, not proved. The longer wait than `master::waits_until` is gone with cl-pathact's deadline. Under the named hypothesis
road == `current_path` (row mm-path-act, quits/pathact), `to != current_path` is had by forgetting no active path, and the run of a
packet taken between a deadline and its timer is that hypothesis's to show or to refuse. Left to build, all of it: recovery forgetting
a path's bytes in flight and estimates (a new recovery step), quic giving a forgotten slot's PathId to a new address, `Act::Dropped`
through the shell's weave, and the proofs that assume no life has `Dropped` (act_ok, amps, home*, kept_paths, room_told, placed,
opened_from, heard_out, packets_left, woven). Analysis of each: the same note on phase-cl-recpaths-drop (76850eac6).
