# `cl-gonemoved`: `Gone` of a client that moved (premise `acts_allowed`)

Branch `phase-cl-gonemoved`, on `phase-cl-recpaths6` (c5530dba9). **`gone_idle::gone_excused` is unchanged: it still has `!one_address`.**
The arms below are proved over premises that no lemma yet gives for a client that moved.

## Proved (`shell/gone_road.rs`), whatever addresses the client used

| Lemma | Arm | Its premises on the road |
|---|---|---|
| `lemma_road_timer` | a timer of ours closed it | `stays` from the unit that ran the timer out; `timed_slot` |
| `lemma_road_stop` | a server asked to stop closed it | `stays(s+1)` at every `stop_close_at(s)`; a moved slot was never held back (`never_held`) |
| `lemma_road_ours` | our close went out after a datagram we sent | as `gone_moved`'s arms |
| `lemma_road_held` | our close was held back and never sent, whatever the packet asked | `stays(s+1)`, the current path is that of the life's first datagram; a slot found holding back with its handshake complete was on its first path; `cuts_told` |
| `lemma_views_rtts` | | `view_told` at every open view gives `gone_paths::rtts_told` |

All also ask `gone_paths::rtts_told` and `ends_road`.

The held close after a packet that has us retire IDs (`cl-recpaths.md`, "Open") is closed: `gone_paths_took::lemma_held_one`. A connection a
clock read found holding its close back was not forgotten at once, so it was kept from the packet on; with nothing sent after the packet,
the end is tied to it whatever the addresses (`gone_lift::lemma_drop_side_quiet`), with no `never_held`.

## Not proved

- `cuts_told` (of `gone_paths_took`) comes from no run yet.
- `rtts_told` comes from the views only under `dg_held` and `open_carried` (`paths_run::lemma_paths_views`); `stays` and `ends_road` also need
  `road_upto::road_step`. All three are `cl-recpaths`' open items.
- A close held back on a path other than the first: `amps_low` bounds the received bytes of path 0 only. It needs, of `quic`: the active path, not
  validated and never challenged, has a budget of `CLOSE_BARE_MAX` (`cl-recpaths5.md`).
- `gone_road::lemma_road_timed` (from `gone_pn::lemma_how_unheld`) gives a timer-closed slot of a moved client that was never found holding
  back; it asks `unretired` of the slot, which `gone_home::lemma_unretired` proves of one address only.
- The TLS and birth arms (`closed_by_tls`, `closed_at_birth`): they read `rtt(x)` through `home_rtt::stayed`, which asks every datagram of the life to
  come from `x`. A moved client needs that chain (`gone_tls`, `born_shut`) restated over the current path. Where the handshake failed, the
  current path is still the first (`gone_paths::lemma_first_active`), so `x` is that address; what does not carry over is the estimate: `home`'s
  lemmas (`lemma_home_path`, `lemma_home_take`, `lemma_home_push`) take every datagram from `x`. `rtts_at` of the views may replace them.
- Retired IDs (`unretired`) come from `gone_home::lemma_unretired`, of one address.

## Checked

`scripts/quick.sh shell/MOD` passes on seeds 0-4 for `gone_road`, `gone_held`, `gone_paths`, `gone_paths_took`, `gone_first`, `gone_kept`,
`gone_lift`, `gone_tied`, `gone_pn`, `gone_idle`, `gone_stop`; `cargo test --workspace`, `textgate` and the comment gate pass.
Red: `proof-callers` (the new arms have no caller until the road premises are proved).
