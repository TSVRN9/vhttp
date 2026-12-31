# cl-lotmoved: `persists_counted` of a client that moved

Goal: the `!stays` arm of `act_ok::window_left` no longer asks `persists_counted`. Branch `phase-cl-lotmoved`, from
`phase-cl-lotarm3` 46035be4b with `phase-cl-lotfloor` merged, then `phase-cl-lotarm3` e8edd181b (accepted: the
staying arm no longer asks `persists_counted`).

## What in the staying chain reads "stayed at one address"

| Module | What it reads | What replaces it for a client with several |
|---|---|---|
| `home_lots`, `home_timed`, `home_told` | nothing (only through `home_unit` / `home_rtt`) | unchanged |
| `home_judged` | `homed(r,0)`, `unreset(r)`, `rtt[0]`, `cc[0]`, `slot_addr(m,0) == x`, `shown_in` (`path == 0`, `epoch == 0`), `est_dur(_, 0, _)` | the path `q` of the address: `rtt[q]`, `cc[q]`, `slot_addr(m,q) == to`, `epoch == cc[q].epoch` |
| `home_judged_life` | `stayed(h,w,j,x)`, `stayed_by(.., x)` | the same facts for each address the client used (recpaths: `paths_run::lemma_paths_views`, `rtts_at`) |
| `sent_persisted` | `stayed(..)` in `lemma_persisted_end`, `homed` | `persisted` per `to`; the statement side is already generic in `to` |
| `home_lasting` | `stayed`, `homed(r,0)`, `level` / `ripe_in` on path 0 | per path: a lot on `q != 0` is judged at each take (below), so it needs no "lasting" argument |

`rtt(h,cfg,l,a,to)` of the statement is per address already. What must be tied to the server's per-path state, at every pump
step, for the path `q` of `to`:

1. `slot_addr(m, q) == to`.
2. `rtt[q].first_sample_time` is the statement's `rtt(h,cfg,l,a,to).first_sample_time`.
3. A record's `epoch == cc[q].epoch` unless the path was reset after it was sent; the statement's `too_old` drops those.
4. Estimates and `max_ack_delay` come from the `Lost` acts, which already carry them per packet.

(1) and (2) are what `road_step` / `open_carried` give on `phase-cl-recpaths7`. Those names are not on this branch, so where a
lemma here needs them they are named `requires`. recpaths7 was not merged: a trial merge had 14 conflicts, and its
`persist_acts` predates lotfloor's (`mad`); the join is the integrator's.

## Server fix

`docs/rca/2026-12-31-path-judged-late.md`: an application-space lot on a path other than the connection's first was judged
only at the take of its batch's last record, and a path reset (RFC 9000 §9.4) or a drop between takes could lose it. It is
now judged at every take (`recovery::pc_before`). Path 0 cannot be reset or dropped while the connection has one path, and
keeps the batch-end judgement. Cost: on a later path `ssthresh` can be set from a window that later packets of the same batch
would have narrowed, as already happens in the Initial and Handshake spaces.

`paths_lasts` of recpaths will meet declarations in the middle of a take for `q != 0` at the merge.

## Left, in order

1. Per-path state across the steps that are no take, from `phase-cl-recpaths8`: `slot_addr(m,q) == to`, epoch and first sample
   of path `q`. A take is done, on any path, with no fact named: it keeps the path's epoch and first sample
   (`home_judged::lemma_pump_keeps`), and what two of the records taken show was declared before or the take's acts have the
   `Persist` to the path's address (`lemma_declares_on`). Missing, for a step that is no take, on a run of several paths: the
   records taken of the batch begun show nothing that they did not show before it (a reset raises the path's epoch above
   theirs; a first sample comes after they were sent; a dropped path has no controller), and `slot_addr(m,q)` stands.
   `ld_lots::lemma_first_kept` and `lemma_late_sample` have the sample's half for one path only (`homed`, `unreset`).
   recpaths8 (8df35d637) is not marked verified, and its `dg_held` and `open_carried` are still conditions, so a theorem
   that rests on them cannot yet drop `persists_counted` without a new premise.
2. `home_judged`'s invariant on `q`: `shown_in`, `awaited`, `shown_before`, `told_front` and `lemma_ends_declared` take the
   path; off the first path `pc_before` leaves nothing to await.
3. `home_judged_life`, `home_look` / `home_tidy` and `sent_persisted::lemma_counted_sent_end` of each address used, then
   `window_left`'s `!stays` arm drops `persists_counted`.

## Checked

Seeds 0-4: the modules the server fix changes, `home_log`, `home_fired`, `lemma_counted_sent_end`'s modules after the merge.
Direct users of the changed modules: seed 0. `cargo test` of quic, quictls, shell. Gates that fail here: `carryovers` and
`requirements` (the clone is shallow), `proof-callers` (85 lines in `proof-uncalled.txt`, `MAX_UNCALLED` is the merge's).
