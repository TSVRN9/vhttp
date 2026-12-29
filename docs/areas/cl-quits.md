# cl-quits: rows mm-quits-settled and mm-path-window of the master theorem (premise acts_allowed)

On phase-cl-acts2 (a52547ee7).

## mm-quits-settled
Step 1: a datagram of a connection that only closes is allowed (`quits_told`), so `act_ok::order_left` no longer assumes anything of
such a `Sent`. Every one finds `settled`, or goes with a CONNECTION_CLOSE after which nothing of an open connection comes, and `shuts`
holds with the reason `closes_known` has of that close. No statement changed; `order_left` is narrower.

Left in `order_left`, of a client that stays at one address:
- a clock read where `shut_ticks::went_silent` (a reset token, told to retire IDs, numbers used up);
- an `Opened` behind another packet of the datagram that ended the connection (`quits_told::shut_in`): the acts have none of what
  recovery did in that unit (`woven::whole_one`).

Why the second is not a server fault: quic takes no packet behind the one that closed (`conn::rx::on_counted_pkts_b` stops there).
But a packet ahead of it was processed in full, ACK frames included (a coalesced Initial ACK and Handshake CONNECTION_CLOSE, say),
and `whole_one` puts none of the unit's recovery acts into the life because the connection is not Open after it. So `settled` fails
before the second `Opened` in the model though the server did the work. The fix is in the model: weave the unit that ends a
connection too, up to the ending packet. It changes `whole_one` and the lemmas of the whole lives (`woven`, `placed`, `shut_ticks`,
`quits_told`); not done.

Ruling to make for the silent end by Retire Prior To: quic closes at the NEW_CONNECTION_ID frame when no ID is left to send with
(RFC 9000 §10 "MAY discard"), and an ACK frame behind it in that packet is then not taken; a clock read before the slot is dropped is
refused by `act_ok`. It needs an ID we retired with its path, sent again with a higher Retire Prior To, so two paths: of a client that
stays at one address it should not happen, and proving that is a quic invariant (no path removed, so no ID evicted).

## mm-path-window
Step 1: `act_ok::window_left` now assumes the window only of a datagram that takes of the probes' records at the LAST time its life
sends anything but CONNECTION_CLOSE (`home_fits::no_later_send`). A transmit's polls make room among the records only between
datagrams (`rooms::lemma_unit_rooms`). Narrower; no premise or excuse added; no server fault found.

Step 2: and only of a life that `home_fits::ran_out`: as many 1-RTT or other packets sealed as `ku_close_at`, or more received than
`integ_limit`. A poll of an open connection that gives a datagram leaves it open (RFC 9000 §10), so a transmit that sent such a datagram
and left the connection not open closed it for a limit (RFC 9001 §6.6), in a later poll of the same transmit (`ran_out::lemma_data_cut`).
Narrower; no premise or excuse added.

Left: the transmit that ends its connection that way. `woven::whole_one` adds its acts without recovery's steps, so a packet given up
in it still counts in the acts' flight. The same gap as the second `Opened` case above: weaving the ending unit would take both.

Checked on the tree with phase-cl-acts2 a52547ee7: the changed modules and their users verify on seeds 0-4 (`home_fits` alone after
`lemma_sent_flight` got its own solver). Highest: `ran_out::lemma_lift_keys` 91.6% of the rlimit on each seed. Whole crates not run.

Step 3: closed. `woven::whole_one` weaves recovery's steps into the transmit that ends its connection, up to the last datagram the
connection was open after (`woven::end_ld`, `ending_home::lemma_ending_split`); what it sent after that only closes. The window is then
proved of those datagrams as of any other, and the statement says it of every datagram: `takes_reserve`, `no_later_send` and `ran_out`
are gone from `home_fits::fits_in`, `stay_sent::window_had`, `act_ok::window_left` and the critic. `ran_out.rs` had no other use and is
gone. The acts the weave adds (`Lost`, `Counted`, `Persist`) keep every other clause of the whole lives: rulings and verdicts
(`ending_home::lemma_ended_right`), persistent congestion (`lemma_ended_lasting`), the window's use (`home_used::lemma_ended_met`),
names (`acked_run::lemma_end_begins`). No premise or excuse added; no server fault found.

The second `Opened` case above is not taken by this: it is the unit of a datagram, which `whole_one` still adds by `put_all`.

Checked at b53cf7e7e (with `origin/phase-srv-int` 355da8165 merged in): the shell modules this branch changes and their direct users verify
on seed 0 (1108 obligations), and `shut_ticks`, `gone_first`, `act_ok` were run again on the other seeds after their last edits;
`cargo test -p shell -p quic -p quictls` and the cheap gates pass.
`mm-quits-settled` stays open in part.

b53cf7e7e is withdrawn (docs/rca/2026-12-28-ready-without-the-users-of-whole-one.md). Checked at 72762ab81: `scripts/quick.sh shell` whole on seed
0 (largest 7.89M), `cargo test -p shell -p quic -p quictls` (541 passed) and the cheap gates. The branch head also has `origin/phase-cl-pathact`
at a0c3ac1a5 (WIP), which that check does not cover.

72762ab81 is withdrawn: `paths_kept::lemma_kept_shut` was 104% of the limit on seed 1 among the changed modules. Split at 22ac46df9, checked: the
changed modules on seeds 0 and 1 together (984 verified), seeds 2-4 of the split module and its user, `quick.sh shell` whole on seed 0; the other
modules' seeds 2-4 at 72762ab81.

On `origin/phase-srv-int` cb67daabd (6be26028e): `linked_all` and `paths_counted` adapted to the woven ending transmit
(`lemma_hushed_ended`, `lemma_life_ended`). Checked: `quick.sh shell` whole on seed 0, the changed modules together on seeds 1-4 (994 verified),
544 tests of shell, quic and quictls, the cheap gates but `carryovers`, whose ratchet walks this branch's merge of phase-cl-pathact and misses
that branch's `cl-pathfix` rows here.

Do not merge `phase-cl-quits` past 6be26028e: its history counts phase-cl-pathact's commits as merged while its tree leaves their changes out,
so a later merge of that branch would drop them. This branch has the same tree as that one's merge with srv-int 5a3fa5aa2 (424421f91: `quick.sh
shell` whole on seed 0, 548 tests) on parents without that history: c73bd925e. The `carryovers` gate passes here.

2026-12-29, the merge of batch 11 with pathact a34efbb58, recpaths 99a4fc9ce, gone2 6012dd3e7 and goneshut 03f650c04, then batch 11's
hand-over b73046202. Fixed on top: `gone_tls::lemma_unit_step` for the woven ending transmit; `note_peer_used` claims the active path stays
only when the datagram's path is the one there is (batch 11 claimed it always, which pathact's split that moves the connection makes false;
a long-header packet arrives only then, `lemma_one_path`); proofs over the limit split or trimmed, public statements unchanged; four quic test
files pass `on_datagram_b` its new `first`. Checked at 4ae63ed95: `quick.sh` whole on seed 0 for quic (at 4ae63ed95), shell and quictls (at
661bc485e, since when only `rewrite_active`'s proof changed); the fixed modules on seeds 1-4 (`conn::cids` again on 2 and 3 after its last
hide); 587 tests of shell, quic and quictls; textgate, stub, deps and gates-wired. The `carryovers` gate fails on this branch's own
first-parent history only, at the subject of merge 1af1bfd26 (it names phase-cl-acts2, no roadmap phase). Modules merged clean from the
other branches were not rechecked on seeds 1-4.

This merge narrows `acts_allowed` by nothing of this lane's own. road == `current_path` is recpaths5's; `mm-path-backoff` is not proved.

2026-12-29, first step of `mm-path-backoff`: `conn_paths_sent` says each challenge a poll sent is waited three times `conn_chal_pto` of the
state the poll began with (RFC 9000 §8.2.4). `lemma_path_sized`, at 49-150% of the limit over five seeds before and after the change, now
reads only what it needs of the send step (25-29%). Checked at d3ecbf819, on phase-srv-int b460a5db0: `quick.sh` whole on seed 0 for quic,
quictls and shell; the changed quic modules and their direct users on seeds 1-4 (549 verified each); 587 tests of the three crates;
textgate, stub, deps, gates-wired and escape.

2026-12-29, second step, on the lives (`shell::chal_wait`, on phase-cl-recpaths3 17124acb7): after a unit that hears no datagram, a challenge
of a path is waited three times `conn_chal_pto` of the connection before the unit (`lemma_wait_unit`). Checked: `chal_wait` with `paths_run`
(only two visibilities changed there) on seeds 0-4; `quick.sh` whole on seed 0, quic and quictls pass, shell has no verification error
but `paths_pumped::lemma_pg_of`, a module not edited here, is at 9.71M of 8M (whether quic's new postcondition adds to it was not
measured); 587 tests; textgate, stub, deps, gates-wired, escape and carryovers.

2026-12-29, third step: a datagram sent leaves `conn_chal_pto` of every path as it was. A send keeps the active path (`tx_frame`), only
numbers and sends, so no estimator takes a sample (`lemma_dry_backlog`), and the room made before it keeps each smoothed value and
variation. quic's poll step says it (`conn_chal_kept`), and `chal_wait::lemma_wait_sends` gives it for every send of a turn while the
connection is open.
Checked at 4c688f0dd: `quick.sh` whole on seed 0 for quictls (quic at the commit before, same quic code), shell with no verification error
but `paths_pumped::lemma_pg_of` still at 9.71M; the changed modules and the users of `tx_frame` on seeds 1-4; 587 tests; textgate, stub,
deps, gates-wired, escape and carryovers.

2026-12-29, fourth step (with phase-cl-recpaths6 75f8bcf0d merged): `chal_wait::lemma_asked_waits` ties each `Asked` event a transmit
unit adds to the life. The connection's `rs` and `max_ack_delay` come from the run (`timer_told` in `transmit_step`,
`gone_paths::lemma_slot_tls`). The active path stays a hypothesis: `road_upto` needs `road_step`, and `road_view` also allows a path the acts
hold failed. Not started: the give-up condition. It needs a run invariant tying the connection's open challenges to `master::challenged`,
and pathact's change of which answers count.
Checked: `chal_wait` on seeds 0-4 and `quictls/qsg::feds` on seeds 0-4; 587 tests; cheap gates. No whole crate run at this step.
Whole crates at ebfb22f80, seed 0: quic (max 7.42M) and quictls (7.84M) pass; shell has no verification error, and rlimit-gate fails on
`paths_pumped::lemma_pg_of` at 9.83M, a module not edited here.
