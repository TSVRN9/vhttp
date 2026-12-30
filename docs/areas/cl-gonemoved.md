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

## Narrowed: closed by its first packet

`gone_excused` no longer excuses a connection that its first packet closed (`closed_at_birth`) for having several addresses. Nothing about
addresses is needed there: the current path of a one-act life is that packet's address by definition, the slot was made and ended by one
unit, and a view's TLS and acts are read without "stayed at one address" (`gone_tls::lemma_viewed`, `home_unit::lemma_before_unit_tls`).
The same two lemmas are what the TLS arm needs first; what it still takes from one address is the round trip (`home`).

## A close held back on a later path

`cl-recpaths5.md` hopes to rule it out with one `quic` invariant: the active path, not validated and never challenged, has
`CLOSE_BARE_MAX` of budget. **That invariant is false**: `quic/tests/held_unasked.rs` runs a client to a held close on a second path with
no PATH_CHALLENGE ever sent. What it takes: the old path's window full, a probe of the new path in a 40-byte datagram (so its challenge
waits for 1200 bytes, `rca/2026-12-28-late-path-response.md`), a long ACK after the move. The server is within §8.1; `never_held` is
simply not provable from a run, and `lemma_road_held`'s premise "on its first path" is not either.

What would do instead: prove `lemma_unfit` for the active path, not for path 0 alone. That needs `amps_low` for every path (what a path
counts as received is at least what came from its address), by induction over the run as for path 0. It is false once a path is evicted
(`MAX_PATHS` = 16) and the address comes back: the server then counts from the new instance, the statement from the first datagram. So
after 16 addresses the statement may say a close fits that the server held. Either the statement counts as the server does from there, or
it excuses such a client: the coordinator's call.

No proof module changed for this section.

## cl-gonemoved2

**Retiring under a moved client.** A server bug: an ID reserved for a path nothing was sent to was taken for one in use, and the connection
closed silently (docs/rca/2026-12-30-reserved-id-counted-as-taken.md; `Path::lone`). The statement's side is row cl-gonemoved-stranded.

**The statement, ruled.** `master::close_fits` counts `bytes_since`: what came from the address since its path was last forgotten
(`Act::Dropped`), as `challenges_to` does. The server never forgets a path yet (`evict_for_new` has no caller), so nothing it does
changes. `critic::cut_short::lemma_room_since_forgotten_rejects`.

**The proof for a later path is still to do** (row cl-gonemoved-later-hold). What `lemma_unfit` needs of the current path `p`, to the
address `x`: `3 * bytes_since(x) <= 3 * recv_sum(tr(paths, p))`. `amps_low` and `amps_named` say it of path 0 from the life's birth.
For a later path the server has no count of the datagrams from `x` that came before the path was made: `Connection` adds a path only for
a packet that passes its gate (quic/src/path.rs, MAX_PATHS). RFC 9000 §8.1 says to count every datagram attributed to the connection,
opened or not; quinn and ngtcp2 count a new path from the datagram that migrates to it, so does ours, and the statement does not yet.
A garbage datagram that names the connection from `x` before the client's first packet from there makes `close_fits` true where the
server holds the close. Counting from the first datagram from `x` with a packet opened (after the last `Dropped`) is the narrowest
statement the server's state can meet.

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
