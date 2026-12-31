# `cl-gonemoved`: `Gone` of a client that moved (premise `acts_allowed`)

Branch `phase-cl-gonemoved`, on `phase-cl-recpaths6` (c5530dba9). **`gone_idle::gone_excused` is unchanged: it still has `!one_address`.**
The arms below are proved over premises that no lemma yet gives for a client that moved.

## Proved (`shell/gone_road.rs`), whatever addresses the client used

| Lemma | Arm | Its premises on the road |
|---|---|---|
| `lemma_road_timer` | a timer of ours closed it | `stays` from the unit that ran the timer out; `timed_slot` |
| `lemma_road_stop` | a server asked to stop closed it | `stays(s+1)` at every `stop_close_at(s)`; a moved slot was never held back (`never_held`) |
| `lemma_road_ours` | our close went out after a datagram we sent | as `gone_moved`'s arms |
| `lemma_road_held` | our close was held back and never sent, whatever the packet asked | `stays(s+1)`, `held_on_path`; `cuts_told` |
| `lemma_views_rtts` | | `view_told` at every open view gives `gone_paths::rtts_told` |

All also ask `gone_paths::rtts_told` and `ends_road`.

The held close after a packet that has us retire IDs (`cl-recpaths.md`, "Open") is closed: `gone_paths_took::lemma_held_one`. A connection a
clock read found holding its close back was not forgotten at once, so it was kept from the packet on; with nothing sent after the packet,
the end is tied to it whatever the addresses (`gone_lift::lemma_drop_side_quiet`), with no `never_held`.

## Not proved

- `cuts_told` (of `gone_paths_took`) comes from no run yet.
- `rtts_told` comes from the views only under `dg_held` and `open_carried` (`paths_run::lemma_paths_views`); `stays` and `ends_road` also need
  `road_upto::road_step`. All three are `cl-recpaths`' open items.
- `gone_road::lemma_road_timed` (from `gone_pn::lemma_how_unheld`) gives a timer-closed slot of a moved client that was never found holding
  back; it asks `unretired` of the slot, which `gone_home::lemma_unretired` proves of one address only.
- The TLS and birth arms (`closed_by_tls`, `closed_at_birth`): they read `rtt(x)` through `home_rtt::stayed`, which asks every datagram of the life to
  come from `x`. A moved client needs that chain (`gone_tls`, `born_shut`) restated over the current path. Where the handshake failed, the
  current path is still the first (`gone_paths::lemma_first_active`), so `x` is that address; what does not carry over is the estimate: `home`'s
  lemmas (`lemma_home_path`, `lemma_home_take`, `lemma_home_push`) take every datagram from `x`. `rtts_at` of the views may replace them.
- Retired IDs (`unretired`) come from `gone_home::lemma_unretired`, of one address.

## Narrowed: closed by its first packet

`gone_excused` no longer excuses a connection that its first packet closed (`closed_at_birth`) for having several addresses. Nothing about
addresses is needed there: the current path of a one-act life is that packet's address by definition, the slot was made and ended by one
unit, and a view's TLS and acts are read without "stayed at one address" (`gone_tls::lemma_viewed`, `home_unit::lemma_before_unit_tls`).
The same two lemmas are what the TLS arm needs first; what it still takes from one address is the round trip (`home`).

## cl-gonemoved6

Over `phase-cl-gonemoved5`. **`gone_excused` is unchanged.**

- **Base:** the task's command named `phase-srv-int`, its text `phase-cl-gonemoved5`; srv-int does not have gonemoved5 and the merge
  conflicts in 20 files, so the branch starts at gonemoved5 and srv-int was not merged.
- **Server:** the ID that two non-active paths share and nothing went under is taken back (design of cl-gonemoved5 built as written;
  docs/rca/2026-12-31-a-shared-unsent-id-counted-as-used.md; test `takes_back_an_id_that_two_paths_share_unused`). `join_dcid` is the one
  place where a path takes another's ID; `free_dcid` the one where a live ID is left.
- **The stranded arm is not proved** (row cl-gonemoved-stranded). `gone_first::lemma_unstranded` shows that a client at one address never
  strands us; the arm wants the other direction for one that moved, `conn_stranded(q) ==> master::no_path` of the acts, which needs
  quic's record of each ID (given, retired, under which paths it went) tied to `sent_with`, `validated` and `given_up` of the acts. None of
  that tie is there. Two places where quic's state says less than the statement asks: `lone` is off for an ID a path left without sending
  under it, and an ID the client gave under two numbers counts for every address (`twice_given`). Whether a run reaches either was not checked.

- **TLS arm:** `gone_tls::lemma_moved_server` takes the path from the slot where the slot had one before the unit; the premise is now
  `tls_new_road`, which says something only of an address the slot had no path to, after a packet that moved a round-trip estimate (with
  none, path 0 serves: `lemma_road_there`; row cl-gonemoved-tls-road).
- **Amplification arm (held close over `bytes_close`):** it is `gone_road::lemma_road_held`, proved since cl-gonemoved3 over road premises.
  One is narrower now: `stays(s+1)` follows where no `Path` act comes after the packet (`stays_unproved::lemma_unproved_stays`: every late
  way off an address leads to a validated one, and the close was held on one never validated). **Still asked:** `stays` where a `Path` act
  does follow, `held_on_path` (every view holding the close back has that address as its active path), `cuts_told`, `rtts_told`,
  `ends_road`; so `gone_excused` still has the arm.

## cl-gonemoved5

Over `phase-cl-gonemoved4` with `phase-land-countsfor`. **`gone_excused` is unchanged: no arm is taken out of it yet.**

- **Statement loosened (ruled by the coordinator):** `master::progress::no_path` asks only IDs with `cid_for` and `counts_for`
  (`critic::clauses::lemma_gone_unjoined_rejects`, `lemma_gone_behind_id_rejects`).
- **Server:** a validated path other than the active one that can take the ID joined to it gets it and becomes the active one
  (`give_up`, `join_home`; test `gives_the_linked_id_to_another_validated_path`). So `rewrite_active` moving away from `a` now ensures
  the new path `is_home` afterwards, where it ensured that it was before.
- **Item 1 not done:** the unsent ID two non-active paths share, and the proof of the arm (row cl-gonemoved-stranded).
- **Choice:** phase-srv-int was not merged; the task named phase-cl-gonemoved4 as the start, and the merge conflicts in 17 files.

### Item 1, the unsent shared ID: a design, not built

Share sites (`share_dcid`, `take_rebound`, `use_current`) drop `lone` on every holder, and what a path sent under is ghost, so nothing
runs that could tell that no holder has sent. To mend it: (a) `hist_open`'s second `lone` conjunct says that every path whose history
holds a lone path's ID still holds it; (b) a share gives the sharer the source's `lone` in place of clearing both (the `!lone` of
`may_take`/`may_drop` goes); (c) a path that leaves a live ID clears `lone` on those still holding it (`part_from`, `yield_id`,
`keep_id`, `leave_to`, `use_current` of an `mtu_failed` path); (d) the take-back forgets an ID from all its holders, none of them
active and all `lone` (`lemma_forgot`, `_hist`, `_log`, `_open`, `_home` over a set), never `client_scid` on `hs_path`.

### Item 2, what was found

`lemma_moved_server` needs `tls_road` only for its last step. Split on `run[m].slots[c].addrs.contains_value(x)`: if it holds,
`lemma_moved_there` asks nothing more, so the premise goes. If not, three facts are wanted that no lemma gives: the address of every
packet the acts opened before the unit is one the slot has (so `rtt(x)` of the acts is `rtt_init`); the path added in the call keeps
`rtt_init` in loss recovery over a quiet call (`quictls::qsg::tls_rtt::lemma_end_rtt_at` asks that the path was there before;
`calm` needs a case for an added path); and the new slot has an address for it, for `gone_paths::lemma_pto_has`.

## cl-gonemoved4

Joined over `phase-cl-pathact`. **`lives_asleep_rest` is unchanged: no arm was taken out of it.**

- **`no_path`: one more stranding mended, the arm not proved.** The active path takes the ID of a path the client's reuse joins to it before it
  strands (docs/rca/2026-12-31-linked-id-not-taken.md). quic still closes in cases `master::no_path` refuses, listed in row cl-gonemoved-stranded,
  so the arm cannot be proved until each is mended or shown unreachable.
- **TLS arm: `tls_road` is false as written** (row cl-gonemoved-tls-road), so it is not to be proved from a run; it has to be narrowed.
- **`cuts_told` for the closing datagram: not started.** What "(3) and (4), not done" below says of it stands.

Checked: `quick.sh` on seeds 0-4 for `quic` `path`, `conn::{cids, rx, hist, tx_commit}`, `api_spec::{conn_counted, conn_fed}` and `shell`
`gone_{paths_took, first, road, tls, closed}`, `later_room`; their direct users on seed 0; `cargo test --workspace`, `textgate`, `ask-sites`.
Red: `proof-callers` (`MAX_UNCALLED`, as before), `rfc-quantity` and `acceptance` (as on `phase-cl-pathact`), `mutants check` (patch offsets, one
patch of `cids.rs` no longer applies). `carryovers` and `requirements` need the full history, which this clone lacks.

## cl-gonemoved3: a close held back on a later path (done)

Ruled: in `master::close_fits` and nowhere else, an address other than the one the life began at counts from the first datagram of it in
which a packet opened (that datagram whole), after its path was last forgotten (`limits::bytes_close`); quinn and ngtcp2 count a new path
from the datagram that makes it, RFC 9000 §8.1 counts every datagram attributed to the connection. The limit is unchanged, and
`critic::cut_short::lemma_room_since_opened_rejects` shows a close with room by that count is still refused.

`room_told` now covers closing connections; `amps_named::lemma_held_owned` gives the lives of datagrams from any address of the client's;
`later_room::lemma_unfit` (moved from `gone_held`) takes the active path `pa`. `gone_road::lemma_road_held` no longer asks the path to be
the first: it asks `held_on_path` (every view holding the close back has the current path as its active one; opaque) and `stays`, and is
weaker than before. A path evicted after `MAX_PATHS` needs no excuse: the server forgets no path yet (`Act::Dropped` is never written).

### The TLS arm (done, over its road premise)

`gone_tls::lemma_moved_tls`: a connection that a failed handshake ended meets `master::gone_ok`, whatever addresses the client used, both
when it was there before the unit that failed and when its first datagram made and closed it. Its lemmas are under 8M rlimit on seeds 0-4
(`gone_tls`, highest 7.5M). It asks `rtts_told`, `tls_road` and
`moved_about ==> never_held`. No premise of one address is left (`lemma_newborn_tls`, `lemma_born_mild` needed it only to show the
estimate still the initial one, which `lemma_mild_any` shows of any address).

`tls_road` (opaque): before the unit in which TLS fails, the slot had a path to `current_path` of the acts at the failure. It is the
road's to give, as `gone_paths::road_at` is, and `road_step` alone does not: `road_upto` speaks of open views, and the failure is inside
the closing unit. Row cl-gonemoved-tls-road. The arm has no caller until it is there (`proof-callers`, already red at `MAX_UNCALLED`).

### (3) and (4), not done: what was found

- `cuts_told`: the round trips of the views come from `paths_run::lemma_paths_views`, under `dg_held` and `open_carried`, and every
  lemma of that weave is of a unit after which the connection is open (`paths_heard::dg_case`, `open_led(run, units, i + 1, c)`).
  `cut_seen` speaks of the unit that closes it, after the first `f` frames of the packet. It takes a closing-unit case of `paths_unit`,
  over premises recpaths has not discharged. For a closing packet without an ACK, `tls_rtt::lemma_end_rtt_at` already keeps the
  round trip; that is not enough for `cuts_told`, which is of every ending datagram.
- `no_path`: the two cases of row cl-gonemoved-stranded are of the code, not only of the proof. `master::no_path` is not to be loosened,
  so `rewrite_active` (crates/quic/src/conn/cids.rs) would have to take back an ID two paths share under which neither sent
  (`take_held_back` does it for one holder only, `never_under`), and reuse one for `same_id` addresses.

## cl-gonemoved2

**Retiring under a moved client.** A server bug: an ID reserved for a path nothing was sent to was taken for one in use, and the connection
closed silently (docs/rca/2026-12-30-reserved-id-counted-as-taken.md; `Path::lone`). The statement's side is row cl-gonemoved-stranded.

**The statement, ruled.** `master::close_fits` counts `bytes_since`: what came from the address since its path was last forgotten
(`Act::Dropped`), as `challenges_to` does. The server never forgets a path yet (`evict_for_new` has no caller), so nothing it does
changes. `critic::cut_short::lemma_room_since_forgotten_rejects`.

**Not started by cl-gonemoved2.** The TLS arm of a moved client, and `cuts_told` from a run: both stand as in "Not proved" above.
For the TLS arm, what reads one address is `gone_tls::{lemma_before_call, lemma_after_there, lemma_est_same, lemma_mild_rtt}`
(`stayed`, `homebody`); `rtts_at` of the views gives the first path's round trip in their place, so the lemma will ask `rtts_told`
and `road_step`, as `gone_road`'s do.

Seeds 0-4 pass for `quic` `path`, `conn::{hist, cids, rx, tx_commit, accept, close, tx_went, tx_build, stream_count, timers, rx_gone,
rx_frames}` and `shell` `master::{limits, progress}`, `critic::cut_short`, `gone_held`, `gone_road`. `proof-callers` is red at
`MAX_UNCALLED` as on the branch this one began from.

## Checked

`scripts/quick.sh shell/MOD` passes on seeds 0-4 for `gone_road`, `gone_held`, `gone_paths`, `gone_paths_took`, `gone_first`, `gone_kept`,
`gone_lift`, `gone_tied`, `gone_pn`, `gone_idle`, `gone_stop`; `cargo test --workspace`, `textgate` and the comment gate pass.
Red: `proof-callers` (the new arms have no caller until the road premises are proved).
