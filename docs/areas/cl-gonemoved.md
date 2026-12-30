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

## cl-gonemoved3: a close held back on a later path (done)

Ruled: in `master::close_fits` and nowhere else, an address other than the one the life began at counts from the first datagram of it in
which a packet opened (that datagram whole), after its path was last forgotten (`limits::bytes_close`); quinn and ngtcp2 count a new path
from the datagram that makes it, RFC 9000 §8.1 counts every datagram attributed to the connection. The limit is unchanged, and
`critic::cut_short::lemma_room_since_opened_rejects` shows a close with room by that count is still refused.

`room_told` now covers closing connections; `amps_named::lemma_held_owned` gives the lives of datagrams from any address of the client's;
`later_room::lemma_unfit` (moved from `gone_held`) takes the active path `pa`. `gone_road::lemma_road_held` no longer asks the path to be
the first: it asks `held_on_path` (every view holding the close back has the current path as its active one; opaque) and `stays`, and is
weaker than before. A path evicted after `MAX_PATHS` needs no excuse: the server forgets no path yet (`Act::Dropped` is never written).

### The TLS arm (begun, not closed)

Proved for a connection that was there when TLS failed, wherever the client had moved: `gone_tls::lemma_moved_after_there` gives the
server's probe timeout at least what the acts give the path they are on then. It asks `rtts_at` of the view before the unit, a path of
the slot's to `current_path` of the acts at the failure (the walk's to give, as `road_at` is), and `no_drop` of the acts. Parts it uses:
`quictls::qsg::tls_rtt::lemma_end_rtt_at` (a call with no ACK leaves every path's estimate), `gone_tls::lemma_mild_any` (so do the
acts, with no one-address premise), `gone_paths::lemma_pto_has` (the PTO is the longest of the paths', so the active one does not matter),
and `lemma_tls_over`, which now asks only where the connection was at the failure.

Left: the same for a connection its first datagram closed (`lemma_newborn_tls`, `lemma_born_mild`, `lemma_born_prefix` ask `one_address`
of the whole life; they need `homebody` of the first unit's acts only); `lemma_ended_time` without `lift_from`'s `stayed` (it uses no
address: `gone_lift::{lemma_gone_unit, lemma_drop_side, lemma_why_blind, lemma_why_told}`); then the arm, asking `rtts_told`, `road_step`
and the road premise above. `lemma_moved_after_there` has no caller until then (`proof-callers`, already red at `MAX_UNCALLED`).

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
