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
- Steps 1 and 2 are handed over (`Ready:` commits of this branch).
- Left of step 2: whether the `takes_reserve` escape can go. Recovery's gate blocks every non-probe packet while a lost record waits, so of
  a connection still open after the transmit it should hold without it (not proved). A transmit that ends the connection drops that unit's
  recovery acts (`put_all`): a `Counted` before a HANDSHAKE_DONE or path datagram of it would be missing from the life. No such history was
  built or checked; it would be a gap in how the acts are recorded, not a server bug.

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
- an address with no path has `rtt_init()` and nothing in flight.
No premise about abandoned challenges is needed for these. The induction over views does not use the weave, so a change
to `woven::whole_one` for units that close a connection does not touch it.

Not proved: `s.v.rtt[q] == rtt(..)` and `same_window(cc(..), s.v.cc[q])`.
- A packet with two or more ACK frames: whether a later frame gives a sample depends on what an earlier one declared lost
  (`master::fate`), which reads the delay of `current_path(acts before the packet)`; recovery uses the path active as the
  frame is processed. So the round trip needs `current_path` to be the active path at each packet opened (row
  mm-path-act, not proved for a client that moves).
- `cids.rs` `rewrite_active` moves the active path between two frames of one packet (NEW_CONNECTION_ID retiring the
  active CID with no replacement; `tests/stranded.rs` reaches the move). The verified step relation
  (`rx_rec_ev_ok`: `Moved` changes `active`, `Ack` takes `ld_on(.., o.active)`) says a later ACK of that packet uses
  the new path's delay; the statement uses that of the path before the packet. So the difference is real; no test shows
  a different loss verdict, and it is not fixed. A fix would have `on_ack_frame_rs` take the path active when the packet
  began, which the event chain (`RecSt`, `rx.rs`) would have to carry.
- Both the round trip and the window reset on `master::confirms`, recovery on `LdAct::Reset`. That the two happen at
  the same packets is proved only of a client that never moved (which has no challenge at all). Over several paths it
  needs a history where no path's challenge list overflowed (`path::MAX_PAST`, row mm-past-full).
