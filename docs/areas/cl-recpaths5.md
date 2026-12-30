# cl-recpaths5: `gone_kept` and `gone_took` over several paths

Rows e5-deadlines, mm-rec-paths: the first arm of `gone_excused` (`!one_address`). Branch from phase-cl-recpaths4.

## Proved (`shell/gone_paths.rs`)

- `lemma_paths_kept`: `master::gone_kept` of a life whatever addresses its client used. It reads no path at the end: the time is counted
  from the view that ended the connection, where the server's probe timeout is the longest of its paths'.
- `lemma_first_active`: at a clock read, a connection whose handshake is not complete is on path 0, whose address is that of the life's
  first datagram. A held close of a moved client goes by that address's count until then.

Premises of `lemma_paths_kept` that no run gives yet (the walk's to prove, then the wiring is one call):

| Premise | What it says | From |
|---|---|---|
| `rtts_told` | at every open view each path of the slot has the acts' round trip | `paths_run::rtt_view` of phase-cl-recpaths-walk, the same text as `rtt_as` |
| `ends_road` | a unit that ends a connection begins and ends with `current_path` among the addresses the slot knew before it | the road: the walk's `m[w] == current_path`, open |
| `never_held`, of a moved client | no clock read found its close held back | open, see below |

At one address all three hold. Nothing is wired into `master.rs`.

## Proved (`shell/gone_paths_took.rs`)

- `lemma_paths_took`: `master::gone_took` of a life whatever addresses its client used, from the three premises above and `cuts_told`:
  after a datagram that ended a connection, the slot has a path whose round trip is the acts' with some first frames of the closing
  packet (`ended_for` is the least over those cuts, and the packet's ACKs may lower a round trip), for the address the connection was
  on before or after that packet. Only a datagram ends a connection by a packet (`lemma_unit_any`). No run gives `cuts_told` yet.

## Left

- `rtts_told`, `ends_road`, `cuts_told`, `never_held` from a run; then `master.rs` takes `lemma_paths_kept` and `lemma_paths_took` for
  lives at several addresses.
- `never_held` (a close held back at an address the server moved to and had not validated). No statement in `master.rs` changes for it:
  `gone::holds_back` takes quic's `CLOSE_BARE_MAX`. (a) is proved: `gone_paths::lemma_held_bare`.
  (b) and (c), read on paper, no counterexample found, nothing proved. "Sent nothing on the new path" is too strong: a probed path can
  have spent its budget on PATH_RESPONSEs. What holds it up is that the datagram that moves the server onto a path adds three times its
  length (29 bytes at least) to that path's budget, and every send there afterwards carries the owed PATH_CHALLENGE (`asked_ever`).
  So one quic invariant of the path set covers both: the active path, not validated and never challenged, has `CLOSE_BARE_MAX` of
  budget. Still to check while proving it: a challenge owed again after its expiry, and a failed validation moving back (to a
  validated path, as far as read). The shell then needs "never challenged" from `!asked_ever` over the run.

## Who has what (2026-12-29, 07:30)

- `rtts_told`: recpaths, `paths_run::lemma_paths_views` (phase-cl-recpaths-walk 5f42ba0f0), still under its own hypotheses
  (quiet_windows, dg_held, open_carried, lasting_views). Keep it a premise; do not prove it again.
- `ends_road`: ours. Nobody has road == current_path (recpaths' `dg_held`) at any view: pathact and quits both said no. quits will not
  start it. Not started. `act_ok`'s `to == current_path` has a refused run after a connection ends (docs/areas/cl-pathact.md, "For the
  integrator", item 5), so prove it of open views and the ending unit only.
- `cuts_told`: ours; needs recpaths' per-packet round trips (`paths_packet`, `paths_unit`).

## ends_road and road == current_path: what reading the code shows (nothing proved)

1. `gone_paths::ends_road` is too strong for one history. quic moves to a new path only while the connection is still open after the
   datagram (`conn/rx.rs`, "Phase::Open && active() != before"), and `woven::whole_one` writes no `Act::Path` for a unit that ended the
   connection. So a datagram from a new address that both would move the connection and ends it leaves `current_path` of the whole
   acts at the new address and the server's road at the old one, and the new address need not be among the slot's addresses before the
   unit, which `road_at` asks. This is the invariant's "the last act closes" exception. The fix is in our proof, not the statement:
   `lemma_paths_late` has to take the new path from the view after (never sampled: a fresh path's round trip on both sides).
2. The invariant at open views is not independent of the walk. In a unit that opens no packet the server's road changes only by a
   failed validation, and `current_path` follows by `path_failed`, whose deadline is `waits_until` over the acts' own PTOs. So
   "fell back iff path_failed" needs the acts' round trips to be the server's (`rtts_told`), while the walk assumes the road
   (`dg_held`): one joint induction, not two lemmas one after the other. pathact's fixed deadlines (a34efbb58) are not on this branch.
   Units that open packets have `roads::roads_told` and `pathed::pathed`, up to the `path_failed` arm.
3. pathact (not checked here): a34efbb58 stores each challenge's deadline at send (in the Asked event), in the same form as
   `waits_until`, so (2) needs the two estimates to agree at the send view only; the induction with the walk is still needed. It also
   names premise (2) of `shell::mtu_acts::lemma_too_small` (`waits_until(..) <= Asked_now + spec_sat3(Asked_pto_us)` for the padded
   challenge's send) as ours "per the coordinator"; no such assignment has reached this session.

## The road step (`shell/road_upto.rs`: statements and the induction only)

- `road_view` allows the path the acts already hold failed: `ticks_ok` puts each clock read in the acts, so after the read that passes a
  challenge's deadline `current_path` has fallen back while the server has not yet run the connection's timers. Plain equality at every
  open view (the first text, 7ca4e97b2) is false there. Read, not proved.
- The step cannot be proved on this base: `path::expired` recomputes the wait when the timer runs (`quic/src/path.rs`), so the
  server's deadline is not the acts'. It needs pathact's stored deadline (a34efbb58, phase-cl-pathact), which is neither here nor in
  phase-srv-int.

Proved of the road step: `road_upto::lemma_road_observe` (a clock read, random bytes, the DF result, the stop: every connection open
after it keeps `road_view`), with
`lemma_tick_road` under it (one tick keeps the path, failed or not). Left: the other unit kinds; births next.

At `lemma_road_observe`: `dev.sh shell/road_upto` seeds 0-4; `quick.sh` on `shell/{road_upto,roads,away}` (the last two only for
visibility changes); `cargo test --workspace`; textgate, comment_gate.

`road_upto::lemma_road_stayed`: at any view, a connection whose client has stayed at one address (`home_rtt::stayed`) has
`road_view`, with no induction. Its premise `paths.has(active)` is not yet proved at a view. A connection just born is such a one;
that `stayed` holds of it is not yet proved either. So the road step proper is left for connections whose client has moved.

## Taking the fixed challenge deadlines: tried 2026-12-29, both aborted

- Merge of `origin/claude/http3-master-theorem-hg99jh` (e01bdc3bb, batch 11 and pathact): 7 files conflict, resolvable, but then
  `quictls` does not compile: recpaths' additions that this branch carries (`quictls/src/qsg/paths.rs`, the `choose` over `pipe_mid`)
  are on the passes before batch 11. recpaths' port branches do not contain batch 11 (b73046202) either.
- Merge of pathact's a34efbb58 alone: the change is not one commit; its branch conflicts in quic (conn_paths, cids, rx_ev, timers),
  shell (gone, gone_first, gone_lift, master/gone, outs, rest_credit, shut_ticks), mutants and docs.
- So item (4) of the road step (a path that fails validation) waits for a head that has both the walk and the deadlines. Births and
  the datagram, pump, transmit and slot units do not use them.

## Checked

At 610ebdc7b: `quick.sh` on `shell/{gone_paths,gone_tied,gone_lift,gone_moved,gone_waited,gone_first,gone_held,gone_stop,gone_tls,gone_closed,gone_idle,home_end,slept,home_fired,home_new,gone_home,born_shut}` (seed 0); `gone_paths` by `dev.sh` on seeds 0-4; `cargo test --workspace`; textgate, escape-gate, stub-gate, deps-gate, exec-callers, gates-wired, comment_gate. Red: proof-callers on the count over `MAX_UNCALLED` alone, carryovers on docs/roadmap.md (as before this branch). Not run: seeds of the other modules, a whole crate, ct-check.

At the `gone_took` handover: `quick.sh` on `shell/{gone_paths_took,gone_paths,gone_first,home_end}` (seed 0); `gone_paths_took` by `dev.sh` on seeds 0-4; `cargo test --workspace`; textgate, escape-gate, comment_gate.

At the quic half of the close bound: `quick.sh` on `quic/{conn,conn::tx_close,conn::tx_build,conn::bridge,api_spec::conn_vocab,api_spec::conn_vocab::unfold,api_spec::conn_vocab::trans}`, `quictls/qsg::went`, `shell/gone_held` (seed 0); `cargo test --workspace`; textgate, comment_gate. Not run: further seeds.

At the `holds_back` bound: `quick.sh` on `shell/{gone,gone_tied,gone_held,gone_kept,gone_paths,gone_pn,gone_told,shut_ticks,shut_silent,over_why}`
(seed 0); `gone_pn::lemma_dry_step` by `dev.sh` on seeds 0-2; `cargo test --workspace`. `lemma_dry_step` was at 117% before this branch's
changes to quic and `gone.rs` (seen by `dev.sh` with them reverted to a86a06318); it is at 10% now.

At `lemma_held_bare`: `quick.sh` on `shell/{gone_paths,gone_paths_took}` (seed 0); the lemma by `dev.sh` on seeds 0-4; `cargo test
--workspace`; textgate, comment_gate.

At 96e60ba76 (road_held, births, road_upto's split): `quick.sh` on the modules changed and their direct users (the quictls modules,
`quic/{h3s_send,h3s_own,h3_server_api,conn::cids}`, `shell/{road_upto,road_held,amps,compose,heard_step,replies,wake,gone_paths,
gone_paths_took,roads,away,amps_named,paths_born}`) on seeds 0-4; `cargo test --workspace`; textgate, comment_gate (both at cc55bfe45,
which differs by one verifier attribute). Later commits add docs and `road_units.rs`, not yet in lib.rs.

## The round-trip step (`shell/rtts_step.rs`)

`rtts_step::lemma_rtts_step` gives `rtts_step` from `server_ok_run`, `tps_as` of the last view, `open_carried_upto` of the whole run, and
`dg_left`. The road of a delivered datagram's packets (`roads_kept`) is read off `road_view` at the view before it.

That the acts before each of the datagram's packets have the connection where the acts before the datagram had it is proved
(`calm_road::lemma_calm_road`) wherever the path they were on as it arrived had not failed validation already. Of the entries one
`receive` adds only the last can be a 1-RTT packet (`quictls::pkts_run::lemma_receive_short`, all passes and the refeed; RFC 9000
§12.2, RFC 9001 §5.7), and what the others and loss recovery do sends nothing, forgets no path and reads no clock.

Open in `dg_left`, per datagram:
- no answer is lost (`answers_kept`; `pkt_kept` of the 1-RTT packet);
- the two cases of a validation whose deadline has passed by the datagram's time with the server's timer not yet served (row
  `mm-path-late-expiry`): the acts before each packet keep the connection (`entry_left`'s first part), and a failed path that the
  slot still sends on is the one the acts are on (`road_view`'s second case). The second is false of the server as it is.
`open_carried_upto` (new paths, pumps of a kept datagram) stays as in `cl-recpaths.md`.

## Active path held, and births (2026-12-29)

- `road_held::lemma_hold_upto`: at every view each slot's connection holds its active path (`holds_active`), from `run_ok` alone. It needed
  strengthened specs: `timeout_step` ensures `trs_lawful`; the shell's calls (`send_response`, `send_body`, `goaway`, `end`, `retire`) and the
  reset candidate ensure the paths unchanged.
- `road_held::lemma_born_road`: a connection's first unit gives `road_view` at the view after it.

## Road step, units that change no path (`shell/road_units.rs`)

`quiet` / `calm` acts keep `road_view`; recovery's (`lemma_run_calm`) and HTTP/3's (`lemma_said_calm`) are calm. Proved of a Slot,
Part, Deferred or Dropped unit (`lemma_road_shell`), and of a Timer that leaves the path (`lemma_road_said`, which asks that the road be
unchanged). Proved of a Transmit (`lemma_road_transmit`), given `sends_calm`, the open row below; it took one new clause,
`path_heard::paths_sent` now says that a send leaves the active path. Left of road_step here: a Timer that fails the path. A moving
datagram is recpaths6's (`road_dgram.rs`).
Checked at 79a3be028 (with recpaths6 5764123aa, srv-int 79a1253d5): `quick.sh` seeds 0-4 of the quic modules that use `paths_sent`,
their shell users, `road_units`, `road_held`, `road_upto`, `rtts_step`; `cargo test --workspace`, textgate, comment_gate. proof-callers
is red: `lemma_held_bare`, `lemma_paths_took`, `lemma_rtts_step` unlisted, stale and doubled lines, MAX_UNCALLED (the join's).

## Open row: an answer got before its challenge was sent

`master::challenged(.., answered = true)` asks only that a PATH_RESPONSE with the challenge's bytes is among `frames_in(a)`, earlier
ones included, and no premise stops one life drawing the same 8 bytes twice (`draws_apart` speaks of two lives). Such a run: the acts
hold the path to `x` failed, the server has not yet run its timers, and it sends `x` a challenge whose bytes a response already held.
`path_failed(.., x)` then turns false and `road_view` does not hold. The quiet units (`shell/road_units.rs`, `quiet`) ask that a sent
challenge has no response among the frames got: that condition is open. How an answer counts for a challenge is pathact's definition
(being changed with the owner's approval).
pathact (2026-12-29, their change not landed yet): `answered_in` and `carried_full` will count a response only after its challenge's Sent
act; `challenged(.., true)`, which `path_failed` uses, stays unordered. Ordering it would be a further change of the statement, for the
coordinator or owner to rule on.

## A revert past a validated path with no ID (docs/rca/2026-12-30-timer-revert-past-validated.md)

Ruled by the coordinator and done: `path_ok` has the arm `reverts_past`, `woven::strayed` writes the act in the timer's unit. Not yet proved:
that this act is allowed, which is part of the road step of a failing timer.

## The pump of a kept datagram

`road_dgram::lemma_road_datagram` covers it (a pump writes its acts as a delivered datagram does), with
`quictls::pkts_run::lemma_pump_short`.
Of a slot that keeps nothing too.
Checked at dcc2f70fc: `quick.sh quictls/{one_short,pkts_run} shell/road_dgram` seeds 0-4, `cargo test --workspace`, textgate, comment_gate.

## For the join (recpaths7)

- **The statement changed** (coordinator's ruling): `path_ok` has a second arm, `master::reverts_past` — after a failed validation an `Act::Path`
  may go past a validated address there is no ID for, to the newest validated one with an ID (RFC 9000 §9.3.2, §9.5). Refusals in
  `critic::lawful`. `woven::whole_one` appends that act in the timer's unit (`woven::strayed`), so `fits_run::lemma_open_any`,
  `paths_run::lemma_quiet_facts` and `paths_all::lemma_quiet_start` state the unit's acts through `strayed(..)`.
- **`gone_closed`**: `lemma_gone_packet` and `lemma_moved_packet` were over the limit before this change too; fixed as your 111af380c does.
  `paths_kept.rs`, `road_units.rs` and `woven.rs` conflict with `phase-cl-recpaths7` at 127e3b00c.

## The failing timer's road step: what it takes (read on phase-cl-recpaths7 0ad9dfffc, nothing proved)

That head has the fixed deadlines (a34efbb58). A timer that fails the server's path needs, at the view before it:

1. **The path has failed in the acts** (`path_failed(.., road)`): of an expired challenge `d` of path `p`, an `Act::Sent` to `p`'s address
   with `d`; `waits_until` at that act no later than the deadline the server stored; no answer to `d` among `frames_in`; and `p` not
   validated by another 1200-byte challenge's answer. This is the list in docs/areas/cl-pathact.md, "Not proved: `path_ok`'s
   `too_small`", items 1-5. It is an invariant over the run (each timed challenge of each path has such an act), not a fact of the timer.
2. **The server falls back to where the acts do**: `paths.last_validated` is `master::last_valid`'s address where that one has an ID, and
   `reverted_to`'s otherwise (the `Act::Path` that `woven::strayed` writes, not yet shown allowed by `path_ok`).

So the piece to state first is the invariant of 1, beside `road_upto` and `rtts_upto`, with its step over `Transmit` (the only unit that
times a challenge).

### The invariant, as a draft (not typechecked)

```
/// Each challenge the server is timing went in an act whose wait ends no later than the server's deadline.
pub open spec fn chal_told(h, cfg, l: Life, a: Seq<Act>, ps: SpecPaths, addrs: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] ps.has(p) && timed(ps.path(p)) && addrs.contains_key(p) ==> exists|n: int, i: int| 0 <= n < a.len() && {
        let (d, t) = (ps.path(p).challenge.unwrap().0, ps.path(p).challenge.unwrap().1);
        &&& #[trigger] a[n] matches Act::Sent { at, ps: sent, .. } && ev_peer(h[at]) == addrs[p]
        &&& 0 <= i < frames_of(0, addrs[p], sent).len() && (#[trigger] frames_of(0, addrs[p], sent)[i]).f == SpecFrame::PathChallenge(d@)
        &&& waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), addrs[p]) <= t || answers_since(h, a, n, d@)
    }
}
```

Open while writing it: a saturated `t` (`asked` saturates at `u64::MAX`; `master_proof::lemma_clock_low` keeps the clock below), and
whether recpaths9's `answer_counts` form of `path_failed` replaces `answers_since` here.

## Handed over (2026-12-30): the `reverts_past` arm

Whole `shell`, seeds 0-4: every proof passes. `quic/api_spec::path_heard`, `quictls/{one_short,pkts_run}`, seeds 0-4: pass.
`cargo test --workspace`, textgate, comment_gate: pass. Not clean:

- over the 8M cap, in modules this branch did not change: `shell::paths_heard::{lemma_dg_held (9.0-9.8M), lemma_from_unit (8.3M)}`,
  `shell::gone_tls::lemma_there_over` (8.0-8.7M), `shell::paths_q_weave::lemma_weave_ok` (8.6M, seed 2);
- proof-callers: `lemma_held_bare`, `lemma_paths_took`, `lemma_road_datagram`, `lemma_rtts_step` uncalled and unlisted, stale and doubled
  lines, more than MAX_UNCALLED.

## The failing timer's road step, first half (`shell/chal_expired.rs`)

`lemma_expired_failed`: where `chal_wait::chal_told` holds, a server path whose timed challenge has run out by the acts' time is
`path_failed` in them, given `chal_expired::unmet` of its data. No caller yet. `road_upto::lemma_road_strayed`: the arm where
`woven::strays` holds keeps `road_view` (the `Act::Path` is last); the arm that goes to `last_validated` needs that to be `last_valid`. Owed: `chal_told` (recpaths10's induction), `unmet` from a
run (no counted answer while the path still times the challenge; nothing since that keeps the address from failing), and the second half
(the server falls back where `last_valid` does).

`chal_expired::lemma_unmet_kept`: `unmet` holds on over an act that opens no packet, forgets no path, does not send the data again and
is no answered challenge. Left of `unmet` from a run: that act by act over the units that receive nothing; its start at the send;
units that receive a datagram (they need recpaths9's clause that no deadline is due); and `Act::Dropped`.
For the datagram units, recpaths10's `chal_due::lemma_wait_over` (phase-cl-recpaths10 dc1034f06, not merged here, not read) is said to
give: timers served and the statement's wait over, so the path's history has ended that challenge.
