# cl-pathact: rows mm-path-room and mm-path-act (2026-12-28)

Branch `phase-cl-pathact`, on `phase-cl-acts2` (bd2e70884).

## mm-path-room: closed

The patch that cl-close-acts left (`cl-close-acts-wip/mm-path-room.patch`), applied and verified. `act_ok::dgram_left` is gone: nothing of a
datagram's size is left in `act_ok`. The ruling and the fix: docs/rca/2026-12-28-late-path-response.md. In the server, only the first datagram
of a path not validated may be smaller than 1200 bytes, so no response can validate an address that a small one later goes to
(RFC 9000 §8.2.1, §8.2.2 "unless the anti-amplification limit does not permit"). Row late-answer-waits has what that delays.

Checked: before that merge (the patch on bd2e70884), seeds 0-4 of the changed `quic`, `quictls` and `shell` modules, and `quic` whole on seed 0
(7801 verified, 7.39M at most). On 2c104ee84 (`phase-cl-acts2` at 4b9c0712e merged), seed 0 of the changed modules, `quictls` whole, `ct-check`
and `cargo test` of the three crates. Not run: `shell` whole.

## mm-path-act: open

Read, not started. What `path_ok` asks of the act that a run writes, and what stands in the way:

- `unusable` by no ID (item 1) is false of some runs until the server shares more (row text, (i) to (iii)): it needs, for each of the client's
  IDs, the paths it was sent on, and for each path the paths that the client's own reuse of our IDs joins to it, kept past the ID's retirement.
  `phase-cl-pathfix` changes `assign_dcid` and the path table and is not in `phase-cl-acts2`; do the server change on a tree that has both.
- `to == was` (item 4) is `road == current_path` at every view. Row mm-path-backoff has a run in which the two differ (the challenge's wait by
  a round trip that grew), so item 4 waits for that row.
- Done: `to != x` and "right after a packet", for a unit whose last opened packet moves a connection (`pathed::follows`):
  `roads::off_road` of every whole life, and `act_ok::path_left` is what such an act has left. `off_road` is opaque, and `lemma_off_lives` reads
  it off `accounted_by` in a lemma of its own (a `reveal(accounted_by)` in `lemma_lives_ok`'s loop ran out of the limit).
- Item 5, by reading alone, not run: the client moves 0 to 1, a packet from 2 has a frame that closes, the close goes to 1 (`stays_to_close`),
  1's validation then fails and `fall_back` (in every phase but Closed, `conn/timers.rs`) goes back to 0, where the close is repeated.
  `sent_allowed`: `to == current_path(h, cfg, l, a) || stays_to_close(h, cfg, l, a, to, ps) || ` all probing. 0 is neither (`current_path(a)`
  is 2). RFC 9000 §9.3.2 asks for the revert, and quic's `on_timeout` ensures say it of a Closing connection too: needs a ruling.

## The merge of cl-recpaths (bf845598b) and cl-pathfix (04c587117) into this branch

For the integrator: these two and cl-acts2 meet in places that none of them saw alone. What was decided, `master.rs` as it is.

1. **A split can move the connection at a packet's end** (cl-pathfix: the active path loses a shared client ID and no unused one is left,
   `Connection::none_robbed`). cl-acts2's record allowed a move past a packet's record only to the path the datagram came on. `rx_moved_ok`
   now allows the move there whatever the target; a later migration of the same packet is folded into the one event
   (`rx_late`, `lemma_after_late_again`). `note_peer_used` no longer claims that the active path stays.
2. **Each accepted PATH_RESPONSE notes its path again** (`path::hist_after`). cl-recpaths M3 noted only a newly usable path;
   cl-pathfix's `master::last_valid` counts a validation once more. The statement wins (RFC 9000 §8.2.3, §9.3.2); the test is turned
   round (`a_second_validation_takes_the_last_validated_place`).
3. **`home_ids` of the zero-length ID**: cl-acts2 had made `hist_open` speak of tied IDs alone; it says again that any ID given once
   stays with a path that sends with it (`conn/hist.rs`), which `lemma_home_paths` needs. `home_ids` itself is not narrowed.
4. Test `only_the_first_path_datagram_is_small`: the late answer validates the path now (cl-recpaths M1), so it asks the wait of the
   time before the answer. Since the ruling of 2026-12-29 no answer the server passes over counts, so taking the wait out is what is left (row late-answer-waits).
5. Checked at c181ef7e9: `quic`, `quictls` and `shell` ran whole on seed 0; the modules that failed there or changed after were fixed
   and pass on seeds 0-4. `cargo test` (quic, quictls, shell), ct-check and the gates pass, but `carryovers` (a `docs/roadmap.md` row)
   and `ratchet-walk` (shallow clone). Five `shell` proofs ran out of the limit after the merge; no statement changed. A `hide` cost
   more than it saved in two of them (`home_streams::lemma_all_sent`: 0.1M bare, over 11M with two).

## mm-path-act item 4: the challenge's deadline

Ruling (integrator): the server is brought to the statement. A challenge's deadline is fixed as it goes, three `chal_pto` then.
**For the integrator**: `theorem_expired_rfc9000_8_2_4` now asks three PTOs as they were at the send (`AmpEv::Asked` records that PTO),
not as at the expiry; `paths_asked` lost the PTO argument. Left: row mm-path-backoff, and `to == was` without the `given_up` exception
(it needs the server's active path tied to `master::current_path` over a run).

## Item (1) of row mm-path-act: what blocks it

6. **P14 is over the history** (coordinator's ruling, 2026-12-29). `dcid_unshared` let an ID go to a second path only where the peer's *last*
   ID of ours on both was one; `master::cid_for` lets it go wherever the peer's reuse ever led (`same_id`), so P14 forbade what `path_ok`
   requires (run (i): a path that heard our `one` and then `two`, and a new address that comes with `one`). Now `dcid_held` allows a holder of
   the ID only if the peer's own reuse of our IDs joins it to the sending path (`api_spec::cid_hist::cid_same`: a chain of paths, each two
   neighbours having heard one ID of ours, retired paths among them; RFC 9000 §9.5). The excuse is `cid_tied`'s: the zero-length ID, and one the
   peer gave twice, as `master::cid_for` excuses them. It follows from `wf_hist`, which `lemma_one_chain`'s theorem rests on; both are as they
   were. Critic: `rfc_dcids::lemma_shared_unjoined_rejects`. The server shares by it (`SpecPath::heard`, a bit per recorded ID, bounded), and a
   path left without an ID has no holder that heard an ID it heard (`conn_paths::none_heard_with`).
7. **(iii) does not arise for an ID given once** (`cid_tied`): `conn::hist::hist_open` has every such ID that a path ever held, and that
   is not retired, still in use by a path while the connection is open.
8. **What quic now says of a path left without an ID** (`assign_dcid`, `after_one_rtt`): no unused ID of the client's is left
   (`p10a::all_used`), besides `conn_paths::none_to_share`. `after_one_rtt` says it of the path the packet came on, where that is not the active one, at that packet and no later.

## Item (3): a failed MTU check (2026-12-29)

**Proved (quic)**: `path_run::theorem_mtu_failed_rfc9000_14_2`. Of a path marked `mtu_failed`, over its whole history: an `Asked` with `padded` (the
datagram reached 1200 bytes, `paths_sent`'s `frame_out`), a later `Expired` with `now >= asked + 3 * pto_us` as that `Asked` records it, nothing
between them answering it (`asked_at`), the path still `Validated && !mtu_ok`, and no `Validated` event in all of it (so no handshake there). The one
new rule of a history: `val_may` lets a validated path `Asked` only with `padded`; `take_challenge` and `take_path_frames` require it, and
`send_path_datagram` meets it by `lemma_budget_valid`.

**Not proved: `path_ok`'s `too_small` of the acts.** `act_left` still asks all of `path_left`. Left, in this order:

1. The `Asked` is an `Act::Sent` at the path's address with that challenge, in 1200 bytes: `challenged(h, a, n, x, _)` and
   `ev_data(h[a[n]->Sent_at]).len() >= 1200` (`amps::ev_at` has the act by `asked_to`, not its size).
2. `waits_until <= time_of`. Needed from cl-quits, at the act `n` that sent challenge `d` to `x` on path `p`, with `pto_us` the one of the
   `Asked` event: `waits_until(h, cfg, l, l.acts.take(n), ev_now(h[l.acts[n]->Sent_at]), x) <= ev_now(h[l.acts[n]->Sent_at]) + spec_sat3(pto_us)`.
   Only this direction is used. The sum in `asked` saturates at `u64::MAX`; a server's clock is below it (`master_proof::lemma_clock_low`), so
   a saturated deadline never expires.
3. The `Expired`'s `now` is at most `time_of(h, a)`.
4. No answer to `d` in `frames_in(h, a)`: each PATH_RESPONSE opened reaches `on_response`.
5. `validated(h, a, x) && !carried_full(h, a, x)`: no answer to any 1200-byte challenge of `x` among those frames. A path keeps only
   `MAX_PAST` challenges given up, so an answer to one dropped from `past` is not taken; whether a run gets that far was not looked at.

**The shell's side, first steps** (`shell::mtu_acts`): item 1 was `lemma_full_sent`, since replaced by `chal_wait::chal_told`, (`amps::ev_at` now says of a challenge asked in 1200 bytes
that such a datagram is an act, `full_to`), `validated` of item 5 is `lemma_failed_valid`, and `lemma_too_small` gives `too_small` from the rest
taken as its `requires`. It has no caller.

**The run on which item 5 failed no longer does.** It was: nine challenges of 1200 bytes given up, then the answer to the first, which
the server dropped and `carried_full` counted. Since the owner's ruling of 2026-12-29 an answer counts only of the newest challenge and
the 8 before it (`master::answer_counts`), which is what a path keeps. Looked at again on 2027-01-01, statement unchanged:
`quic/tests/path_given_up.rs` has the server's half both ways (`a_path_without_its_1200_bytes_is_none_to_go_to`: with the answer kept
the connection has a path, with it dropped it ends), `critic::clauses::lemma_kept_answer_counts` and
`lemma_forgotten_answer_rejects` the statement's. Each dropped challenge's validation was abandoned long before (`start_challenge` does
not replace one whose time runs). quiche 0.30.2, quinn-proto 0.11.19 and ngtcp2 1.24.0 take no answer at all once the validation is
abandoned, so the server takes more than they do (§8.2.3, "a previous PATH_CHALLENGE frame"). Item 5 is not proved of a run.

**Left of item 3**: (2) cl-quits. (3): `time_of < u64::MAX` follows from `one_clock`, `h[0] is Start` and `ticks_ok`
(`mtu_acts::lemma_time_low`), and no expiry is asked about any more: `conn_fed` says that the connection's clock does not go back and that a
validation abandoned is so by it, `amps::expired_by` keeps that in `amp_told`. What `lemma_too_small` asks in its place is
`conn.now <= time_of(h, a)`; of an open connection a run has it (`recs::conn_rec`'s `rec_at`, and `idled::idled_at`). (4): quic says of a challenge that waits that no logged answer is for it (`asks_fed`), and nothing of one given up
(`past`): a converse of `on_response` over the log is needed.

## For the integrator (2026-12-29)

- **road == current_path** (item 4, and (2) of item 3) is cl-recpaths5's now.
- **Ruled (the owner, 2026-12-29)**, row mm-past-full: an answer counts only of the newest challenge sent to the address since it was forgotten, or one
  of the 8 before it (`master::answer_counts`, used by `answered_in` and `carried_full`); `drop_ok` is back to its text. The server is as it was.
- **Ruled (the owner, 2026-12-29)**, row mm-close-revert: the run below that `sent_allowed` refused is allowed by `master::reverts_to_close` (a closing
  connection says its CONNECTION_CLOSE again to the last validated address once the one it went to has failed). The server is as it was. The path
  clause of a client with several addresses is still a left premise (`act_ok::window_left`). Both questions for a ruling on item 5 are answered.
- `proof-callers` is one over `MAX_UNCALLED` (the line of `lemma_too_small`, which waits on the open premise); left to the merge.

- **Item 3's open premise**: `waits_until(..) <= send time + spec_sat3(pto_us)` of the challenge's `Asked` event. cl-quits owns it and cannot
  promise it yet: it needs `master::rtt` and the recovery's estimates by slot to agree for a client with several addresses.

- Item 1: ruled and done, note 6. Splits it needed (statements unchanged): `Path::settle_answer`, `conn_counted::lemma_path_open`,
  `stand::lemma_in_sent`, `roads::lemma_off_facts` (the last as on wip-stmt de103088d, so the two merge cleanly).
- **A run that `sent_allowed` refuses, item 5** (run on quic: tests/path_given_up.rs `a_closing_connection_reverts_when_the_validation_fails`):
  the client moves from path 0 to 1; a packet from path 2 acknowledges a packet never sent, and the close goes to path 1 (`stays_to_close`); the
  validation of path 1 then fails while the connection is still closing, and the close is repeated to path 0. The words:
  `to == current_path(h, cfg, l, a) || stays_to_close(h, cfg, l, a, to, ps) || forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger]
  ps[i]).frames)`, where `current_path(a)` is path 2 (not failed: no challenge went to it). The server is as RFC 9000 9.3.2 asks ("an endpoint
  MUST revert to using the last validated peer address when validation of a new peer address fails"), so it is unchanged. The statement
  needs the revert: a close repeated on the last validated address once the one it closed on has failed. `master.rs` is as it was.

## The two statement changes, handed over

Verified at fdde1e7e9: quic, quictls and shell whole on seed 0 (shell before the split of `critic::get::state::lemma_tls`, that module alone after it); the changed modules and their users on seeds 1-4; every function under 8,000,000; cargo test.
Gates that fail: proof-callers (85 lines in tools/proof-uncalled.txt, MAX_UNCALLED 84: the two new witnesses, the number is the merge's), carryovers (roadmap.md, phase 0-1) and the requirements history walk (shallow clone).

## mm-path-backoff, last part: the quits work against the new answer rule (2026-12-30, not proved)

Tried: this branch (adce03942) + phase-srv-int + the quits work (claude/http3-master-theorem-hg99jh, 03b61db37). `quic` (8237 verified) and
`quictls` (2372) pass whole on seed 0; `shell` does not compile. recpaths' files that came with the quits work still use `answered_in` and
`lemma_path_valid` as before fdde1e7e9: `paths_resp`, `paths_agree`, `paths_fated`, `paths_valid`, `road_upto`, `paths_view`, `road_held`.
They are recpaths6's, which has not taken the new statement yet; a data the acts asked no longer confirms an address alone, it must be among
the last nine asked there (`master::answer_counts`; `amps` keeps that of the quic trace). So mm-path-backoff's four steps are not handed over.

Conflicts of that merge, for whoever makes it: `conn/cids.rs` `rewrite_active`: keep `hide(kept)`, `hide(Connection::peer_used_kept)`,
`reveal(parts::wf_parts)` only (with `reveal(parts::wf_streams)` too it is at 9.33M of 8M); `gone_held.rs`: both `reveal(answered_in)` and
`hide(kept_for)` in `lemma_held_over`; `quictls/qsg/accept.rs`, `gone_first.rs`, `gone_pn.rs`: the quits side; `tools/proof-uncalled.txt`: both.

"The server gives a path up exactly when `given_up` holds" is not true as worded, by reading (neither run):
- `Connection::ask_moved` replaces a challenge whose time has passed but that no timer has reaped yet (`ask_if(!waits, before, ..)`): the
  server takes no `Expired` for it, while `given_up` holds of the old challenge until the new one is answered.
- `master::challenged(.., true)`, which `given_up` and `path_failed` use, counts a response got before its challenge was sent, and nothing
  stops a life drawing the same 8 bytes twice (found by cl-recpaths5). The words: `forall|i: int| n < i < a.len() ==>
  !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t)`.
What can be proved is one direction: an `Expired` of the server is at or past `waits_until` of the act that asked (by
`chal_wait::lemma_asked_waits`, under the active path's hypothesis, which needs recpaths5's road step), and then an invariant over the units
that the connection's open challenges are the acts' unanswered ones (`asked_from::asks_by` has half of it). Not started.

The first of these is confirmed and was the server's: docs/rca/2026-12-30-expiry-replaced-before-the-timer.md, fixed by
cl-recpaths.

## The merge of batch 15 (751e4b047, 2026-12-30)

On the merged tree `quic` verifies whole on seed 0 (8358, 0 errors) with three functions over 8M. `Connection::timeout_ends` (9.40M) and
`Connection::poll_transmit_b` (8.26M) are session quicseeds' to split (phase-cl-quicseeds, coordinator 2026-12-30) and are left as merged.
`Connection::poll_open_b` (8.05M) is split here.

## The join of cl-recpaths8 and cl-recpaths9 (2026-12-30)

By the coordinator's order the join is made here: cl-recpaths8 (0af035180, WIP, which has 55029c2f7) and cl-recpaths9's
310c38dde. `master::taken_for` takes the act that asked, so only an answer got after it meets that act.

Then cl-recpaths10 (cf5b4b4af, `chal_told` over a `Transmit` unit), cl-recpaths5 (97e5179f2, `path_ok`'s `reverts_past` arm) and
cl-recpaths8 up to c4a87bf82 were joined. Fixed on the join: `woven::strayed` and `roads::off_road`
(docs/rca/2026-12-30-a-path-act-to-where-the-acts-are.md). `proof-callers` is one over `MAX_UNCALLED` (`chal_unit::lemma_chal_transmit`,
which the joint induction will call); the number is the merge's.

**Memory constants.** A path's slot grew by 8 bytes (312 to 320, `PATH_BYTES`) where the two records meet on `Path`: `heard` and
`sent`. So `conn_mem_cap` is 0x43_B080 (was 0x43_B000: 16 paths, 8 bytes each), `small_mem` 11316 and `conn_mem_sum` follow, and
`H3S_PENDING_BYTES` is 0xF_C580 (was 0xF_C600), taken from the glue's queue so that `mem_h3s`, `mem_qs` and `MEM_TOTAL` stay.

The six shell failures the coordinator found on 3ec3f7552 are mended (no statement weakened, no premise). Checked: with `dev.sh`,
the modules touched and their users (1006 functions on seed 0; the changed ones on seeds 1-4), `cargo test`, the cheap gates but
for `proof-callers` as above. Not run here: whole `shell` (the coordinator runs the whole crates). `dev.sh` reads
`roads::lemma_new_opened` over 8M on seed 2 in a many-module run only; `quick.sh shell/roads` passes on that seed.

Not done: the direction "the server gives a path up only where `given_up` holds". It waits on `chal_told` over the run
(cl-recpaths10) and the road step of a failing timer.


`qsg::paths::lemma_begun_first` (7.72M) is split: `lemma_begun_rx` takes the states `pipe_receive_rx` has between. Module
`quictls/qsg::paths` passes on seeds 0-4 at cec029bd6 (29 verified; the two at 71k and 240k).

## Item (1) of row mm-path-act, step A: the client's IDs are in quic's record (2026-12-31)

`no_id_for` needs that an ID `cid_for` allows is one quic holds. `quic` had one half, that each ID recorded came in a frame
(`rfc_tokens::recorded_told`). The other is `rfc_given::ids_given`, now a part of `tokens_given` and so of `conn_tied`, for an open
connection: each NEW_CONNECTION_ID frame of a packet processed has its ID recorded under its number, unless the number is below
Retire Prior To or was retired with an evicted path; and Retire Prior To is one that a frame asked for. No exec code changed.

**This narrows no premise yet.** Left of item (1), in order: (B) an ID recorded and not retired is an entry of the peer table, and
a used one is held by a path (`conn::hist::hist_open`, `lemma_recorded_held`); (C) the same over the acts of a life, with the
address of each path, and `sent_with` against the DCIDs a path's datagrams went under; (D) `same_id` against `cid_same`; then
`set_aside` from `p10a::all_used` of the path left without an ID, and `act_ok::path_left`'s arm.

`lemma_sat_open_counted` passed at 11.7M or not at all (seed 1 failed before this change too); its reflexivity is now
`lemma_sat_counted_of`, over any connection with no recovery state.

## Item (1) of row mm-path-act, step B: a path left with no ID

**Was false of the server.** `fix_current` marks the new current ID used with no path to take it (RCA
`2026-12-31-the-current-id-that-no-path-took.md`); `assign_bare` now gives it to a new path (`current_dcid`).

**Proved.** `parts::used_held`, a part of `wf_hist`: while the connection may send, every ID of the peer's table marked used
and not current was given to a path at some time (`cid::marks_moved` carries it over NEW_CONNECTION_ID). From it,
`assign_dcid`: a path left with no DCID, while the connection is not closed, means every ID in the table is used
(`p10a::all_used`) and was given to some path (`p10a::all_given`). That a recorded, unretired ID is in the table is
`PeerCids::lemma_recorded_held` (step A).

**Left.** (C) the same over a life's acts, with each path's address (`sent_with` against the DCIDs its datagrams went under);
(D) `same_id` against `conn`'s `cid_same`; then the `set_aside` map and the no-ID arm of `act_ok::path_left`.

## Item (D): the statement's `same_id` is wider than what the server takes. Stopped here

**The run** (`crates/quic/tests/shared_id_two_hops.rs`; the client has given IDs 0 and 1). A (the handshake's, holds 0) and B
(validated, holds 1). C sends under our IDs s2 and s3, which no one used: nothing is left for it. A and B each send under s2.
Then D sends under s3. The server sends nothing to D: D shares an ID of ours with C alone, and C has none of the client's.

**The statement.** `same_id(D, A)` and `same_id(D, B)` hold, by the chains D, C, A and D, C, B (`one_id` of s3, then of s2). So
`cid_for` holds of both of the client's IDs for D. `set_aside` needs two addresses, other than D, with no ID: only C is one. So
`no_id_for(D)` is false, `path_left` does not hold of the `Act::Path` that leaves D, and `path_ok` refuses it. By reading: no
proof says that the run's acts are refused. The server's behaviour is what the test checks.

**The RFC** (9000 §9.5) lets an ID be kept where packets from the new address carry the same Destination Connection ID ("MAY
continue to use the current connection ID with the new remote address"). No packet of D's carried one that came from A or B. So
the RFC does not ask for what the statement asks, and arguably forbids it ("MUST NOT reuse a connection ID when sending to more
than one destination address"). The server is left as it is.

**Ruled (coordinator), and made.** The server does not share over chains: §9.5's MAY covers only keeping the current ID for a packet
with the same Destination Connection ID from a new address. The statement is loosened in `set_aside` alone (`counts_for`): an ID with
`cid_for(h, a, c, x)` has to be accounted for only if it went to no address yet, or to `x`, or it is empty, or `twice_given`, or it went
to some `y` with `one_id(h, a, x, y)`. In the run above neither of the client's IDs then counts for D, and `no_id_for(D)` holds.
`cid_for`, `id_goes`, `same_id` and `without_id` are as they were, so what may be sent is unchanged
(docs/rca/2026-12-31-an-id-asked-for-over-a-chain.md).

## Item (1), step C (2026-12-31): the parts that hold with the statement as it is

- `Connection::lemma_view_held`, in `conn_inv` (`p10a::held_but_current`): while anything may be sent, an ID given to a path,
  issued once and not the current one, is still some path's. `assign_dcid` also ensures `p10a::all_held` where it leaves a path
  with none.
- `shell/src/cid_table.rs`, `lemma_given_known`: an ID of a NEW_CONNECTION_ID by the acts that is not `we_retired` is recorded
  under that number, or the connection has given it up. Number 0 (`first_scid`) is not covered: no lemma says it stays recorded.

**Left.**
1. The `Opened`/`Path` unit: the path left with none has `p10a::all_used`, `all_given`, `all_held` (they are ensured by
   `assign_dcid` and are not invariants: a path may have none before it is assigned).
2. Each holding path's address is in `addrs(h, a)`, and `without_id` of it: every ID ever sent there is retired or may not go
   there. This is a fact of a life's whole history that no invariant carries yet.
3. An ID given up whose RETIRE_CONNECTION_ID has not gone out is still `cid_for` by the acts, so `m` has to account for it.
4. Number 0, as above.

**Left then** (the statement change is now made): building `m` for `set_aside` (without it `no_id_for` is false of the run of item (D)), and so
the no-ID arm of `act_ok::path_left` and `path_ok` there.

## cl-pathact2 (2026-12-31): the invariant "each holding path's address is `without_id`" is false of the server

Branch `phase-cl-pathact2`, on `phase-cl-pathact` with `phase-land-countsfor` merged (not `phase-srv-int`: `pathact` conflicts with it in 12
files; left to the merge).

**A run of ours that `path_ok` refuses** (`crates/quic/tests/split_then_no_id.rs`, run). The client has one ID. Paths A, B share it (both
sent under our `L0`). B takes our `s1`: they are parted and B keeps it (`part_paths`). C sends under `s1`, shares it, then takes `s2`: B and
C are parted and C keeps it. D sends under `L0`. No path that shares an ID of ours with D has the client's, so D gets none and the server
stays at C. By the statement (by reading, no proof says it): the ID counts for D (`counts_for`: it went to A, and `one_id(D, A)`); it was
sent to A, B and C, and `cid_for` still holds of it for each (`same_id` over the whole life); so `set_aside` has no address to keep it for,
`no_id_for(D)` is false, and `path_ok` refuses the `Act::Path`. A split takes an ID from a path that the statement still lets use it, so
`without_id` of a holder's address is false after one.

**The server is lawful** (RFC 9000 §9.5: it MUST NOT reuse the ID, and its MAY covers only a new address with the same Destination
Connection ID as the current one).

**Ruled (coordinator), and made**: in `counts_for` alone, of an ID that was sent, the address it went to *last* is `x` or `one_id` with `x`
(docs/rca/2026-12-31-an-id-that-moved-on.md). `no_path` reads the same predicate on gonemoved5, which is meant. The run above is accepted
(by reading: D has no packet of C's ID of ours, so the ID does not count).

**Proved: the rest, as a lemma** (`shell::no_id::lemma_no_id`). For a client that sends no ID of ours from two addresses (`never_rebound`;
RFC 9000 §9.5 forbids it from two local addresses) and gives none of its own twice (`one_number`), a path left with no ID has
`no_id_for`: no two paths ever share or are parted, and `m` keeps each unsent ID for the address of the path that holds it.

**Wired into the premise.** `act_ok::path_left` asks `unusable` of the packet's address only where `act_ok::for_want` does not hold.
`for_want`: a run has a datagram's unit leave the path to that address with no ID and not the one sent on (`noid_run::noid_unit`), and the
client has sent no ID of ours from two addresses (`never_rebound`), given none of its own twice (`one_number`), and none as number 0 or
empty (`noid_run::gives_well`; RFC 9000 §5.1.1, §19.15). `noid_run::lemma_noid_shown` then has `no_id_for` of the acts until that packet.

**Wired so far (quic first).** `conn_inv` has `p10a::ids_logged` of every view: a datagram's IDs were held by its path; while open a path's
ID is on its record; the holders of an ID issued once are joined. `lemma_no_id` takes the connection's `conn_tied`, from which it has that
no ID is evicted above Retire Prior To and that number 0 is on record while Retire Prior To is 0. `path_followed` has `p10a::all_held` of a
path left with no ID that is not the active one.

**The acts until the packet, and the unit's end.** `set_aside` reads the packets opened, the datagrams sent and the addresses forgotten, in
their order (`skel`): the unit writes none after the packet, and recovery's records are none, so `no_id_for` of the life at the unit's end is
`no_id_for` of the acts until the packet (`skel::lemma_no_id_skel`).

**Still in the premise, of this arm:** a client that reuses an ID; a path of a `Pump` unit, or one the unit did not hear; `to == was ||
validated(to) && ..`, which is not of this item; and `too_small` (above, "Item (3)").

### `conn_stranded` and `master::no_path` (row cl-gonemoved-stranded)

phase-cl-gonemoved6 (9c6e789d2) is merged here: without its server fixes the fact was false of runs (4 of its 8 `tests/stranded.rs` failed).

**Proved: held.** `conn_stranded` of a Closed connection has `p10a::all_held`: every ID still on record that was issued once is some
path's (`Connection::strand_active`; `lemma_held_but_cid`). So it reaches the shell with `conn_stranded`, with no new ensures.

**Retire Prior To: no gap.** An earlier version of this section said `no_path` still counted an ID retired by Retire Prior To before
its RETIRE_CONNECTION_ID went out. That was a misreading: `master::we_retired` counts a Retire Prior To received, so `cid_for` is false of
such an ID and the ruling ("`no_path` drops them") asks for no change. Witness of the server's side: `crates/quic/tests/stranded.rs`
`closes_with_a_retired_id_whose_retire_has_not_gone_out` (RFC 9000 §5.1.2).

**The path that failed its MTU check: real, and fixed in `no_path`** (ruled; `an_id_held_by_a_path_that_failed_its_mtu_check_is_no_path`,
docs/rca/2026-12-31-a-small-paths-id-counted-for-its-address.md). `no_path` also excuses a `too_small` address (RFC 9000 §14.2, §9.5).

**Left, not proved:**
1. Each ID of the acts' NEW_CONNECTION_ID frames is on quic's record at the stranded state (`noid_run::lemma_ids` has it for a datagram's
   unit), and one that left the entries is below Retire Prior To or retired.
2. A path that cannot be used and holds an ID has sent under it: `lone` is off for some that did not (row cl-gonemoved-stranded).
3. The address of a path that cannot be used is `given_up`, or never `validated`, by the acts.

Checked (cl-pathact2, 2026-12-31): `quick.sh` on seeds 0-4 for the six `quic` modules of step 1 and for `shell` `noid_run`, `skel`,
`act_ok`, `roads`, `early_home`, `born_shut`, `excused_run`, `paths_heard`, `assembly`, `paths_join`, `stay_sent`, `sent_known`,
`settling`, `critic::{premises, fits}`; `cargo test -p quic -p quictls -p shell`; `textgate`. Red: `proof-callers` (`MAX_UNCALLED`, 85).

## The merge of phase-cl-gonemoved6: checks, and one red lemma

Seed 0: every `quic`, `quictls` and `shell` module that the merge or the step above changed passes, except **`shell::later_room`:
`lemma_unfit_either` is over rlimit** (row cl-pathact2-unfit-either). `quic::conn::parts` has nothing to verify. `cargo test -p quic -p
quictls -p shell` and `textgate` pass. Seeds 0-4: `quic` `lifecycle`, `conn::{cids, stream_count, rx, rx_frames, hist, tx_commit}`, `path`,
`api_spec::{conn_counted, conn_fed, conn_vocab::sat}`.

**The red lemma: fixed.** Its one `hide(server_ok_run)` was the cost: without it `lemma_unfit_either` passes (verus-proof-techniques 24
and 46). Every try below kept that `hide`.

**What was known of it.** It passes at 9c6e789d2 (1.9M), and here with `shell/noid_run` left out of `lib.rs`; with it declared,
used or not, it failed on seeds 0 and 1. `counts_for` and the `quic` changes are not it (tried one by one). Each of its two calls alone
passed if the lemma ensured `true`; with `!close_fits` to ensure even one call failed. Tried and failed: `hide` of fourteen specs, the goal
made an opaque atom, a wrapper for each branch, the branches in `lemma_unfit`, a module of its own, `noid_run` renamed or made a child of
`no_id`, `later_room` declared first.

**A second red lemma that no check had run.** `critic::fixed::lemma_rebound_unreached_rejects` was red since `counts_for` came to ask where
an ID went last (8e31b3f41 here): its premise was `same_id`, a chain, which no longer counts. It now takes the direct join (`one_id`), as
the statement does, and `!too_small`. The `critic` modules were not all run at that step; they are now.

## Checks at the Ready after the gonemoved6 merge (2026-12-31)

`critic::debt::lemma_free_able` also needed a change: with the new `no_path` it ran out on seed 1 as it was and on seed 2 with no
`hide`; with `hide(tls::server::spec_on_crypto)` it passes seeds 0-4.

`quick.sh` seeds 0-4: `shell` `later_room`, `critic::{fixed, clauses, debt, shut_silent}` users (`shut_silent`, `uses_rest`); seed 0:
`critic::{held, cut, master_rejects, refusals, rests, silences, premises}`. `cargo test -p quic -p shell`, `textgate`, `check-quotes`,
`duvet`. Red and left for the merge: `proof-callers` (109 lines, `MAX_UNCALLED` 84; `lemma_proof_on_dcid` and `lemma_moved_tls` have no
caller, `lemma_rtts_step` and four others have one now). Red from the merged branches: `rfc-quantity` (`paths_unit::Dg::first`).

**Step 3 is not proved** (row cl-gonemoved-stranded). What is there to build it on: `no_id::ids_kept` and `lemma_no_id` tie the record to
the acts for an Open connection, with `never_rebound` and `one_number`. A stranded connection is Closed, and a moved one need not have
either premise. Open before it can be true: an ID the client gave under two numbers (`twice_given`) counts for every address in
`no_path`, though the server may not use it elsewhere; by reading only, no run.

## cl-pathact3 (2026-12-31): step 3

Branch `phase-cl-pathact3`, on `phase-cl-pathact2` (45ab67579).

**An ID given twice** (ruled by the task). `no_path` excuses it where it last went elsewhere (`master::progress::given_again`;
docs/rca/2026-12-31-an-id-given-again-counted-everywhere.md). `no_id_for` and `set_aside` are as they were.

**A server defect: a parted ID nothing went under** (docs/rca/2026-12-31-a-parted-id-nothing-went-under.md). Fixed
(`unshare_dcid`), for any number of holders that one of them keeps joined. No other route leaves a live ID.

### cl-pathact3: checks and what is left

Checked: `given_again`: `dev.sh`, seed 0, on the critic modules that could prove its negation, `uses_rest` and `shut_silent` (423 verified), and
`quick.sh shell/critic::clauses`, seed 0. The server fix (42aced07d): `quick.sh` `quic/{conn::cids, path, cid}` on seeds 0-4; `cargo test` of `quic`,
`quictls`, `shell`; `textgate`, `check-quotes`. Not run: whole crates, `ct-check`, the other gates; `proof-callers` is red as before.

**Three or more holders.** `quick.sh` `quic/{conn::cids, path}`, seeds 0-4; `cargo test` of `quic`, `quictls`, `shell`.

**Step 3 is not proved** (row cl-gonemoved-stranded). Left, in order: (a) the server still marks an unsent ID as sent where its holders are
joined only in a chain, so `conn_stranded` cannot yet give "every unsent ID is taken back"; (b) the ties
of the record to the acts for a Closed connection (`conn_tied` has `tokens_given` for Open alone); (c) the address of a path that cannot be
used is `given_up` or never `validated`, or `too_small`, by the acts; (d) a client that reuses an ID of ours.

## cl-pathact4: stranding is decided at the packet's end

A frame that retires the active path's last ID marks the connection (`PendPieces::stranding`); `on_frames_b` settles it after the
last frame (`settle_stranding`): another path with a live ID, else `strand_here`, silently. RCA:
docs/rca/2027-01-01-stranded-before-the-packets-last-frame.md. Witness: `tests/stranded.rs`. So a Closed, stranded connection has
every frame of its last packet applied, and `conn_stranded` speaks of all its NEW_CONNECTION_ID frames. master is unchanged.

Checks (part 1): quic whole on seed 0 (8642 verified, 0 errors, every function under 8,000,000) and on seeds 1-4 (0 errors; the
overruns found there in `part_from`, `rewrite_active`, `take_frames_b`, `pump_rec_pop` split or hidden and their modules rechecked
on seeds 0-4); quictls whole (2577, 0 errors); cargo test. Over 8M as on b2c24465d, with the same numbers, in files not changed
here: `Paths::on_response` (9.29M seed 3), `conn_counted::lemma_path_open` (8.08M seed 3), `quictls::api::sat_qs_rx_kp` (9.40M),
`QuicServerG::receive_kept` (8.84M), `pipe::lemma_pipe_grown` (8.11M). `strand_active` is 7.99M on seed 3. The acceptance baseline
has `on_frames_b` without its `split-of on_frames` (that fn is gone) and `take_frames_b` split from it. Gates failing as on the
base: check-quotes, proof-callers, carryovers (chals_by.rs), requirements history (shallow clone), doclint, mutants offsets.

Step 3 (b), quic's half: a close keeps the record. `packet_stops` now says of a packet that left the connection `Closed` that every
frame of it ran and the record of the client's IDs is as they left it, unless one was in error or was the client's CONNECTION_CLOSE
(`ran_or_ended`). `rfc_conn::lemma_closed_record`: of a datagram that closed an open connection for good, `record_whole` of it
(`ids_given`, `none_evicted`, number 0) unless `stopped_short` of its last packet in the log.

Shell's no-ID lemmas (`no_id::lemma_no_id` and what it calls, `cid_table::lemma_given_known`) now take `record_whole` of the
connection, not an Open one; `noid_run` gets it from `rfc_conn::lemma_open_record`. They no longer rest on the phase.

Still open for a stranded close, in shell: nothing calls `lemma_closed_record` yet. It needs: the record kept over the units after the
close (a connection that is not open logs no packet; that `peer_cids` stands is not said yet); a reason from the acts for not
`stopped_short`; and of `ids_kept`, that each path's record has the ID it has now, which quic's `ids_logged` says only of a connection
that may still send. `lemma_road_timed` still assumes `unretired`.

The last one, settled in the server (docs/rca/2027-01-01-a-close-gave-an-id-nothing-went-under.md): a close for want of an ID moves
none. The active path keeps the retired one (`wf_dcids` lets a closed connection's), and the current one stays with the path it went
out under; if no other path holds it, the active one takes it and the connection stays open (`settle_without`). So of a stranded close
every path's ID is in its record (`conn_stranded`, `api_spec::p10a::all_recorded`), which is `no_id::ids_kept`'s conjunct as it stands,
and no invariant about paths that once sent the current ID is needed.

Unusable paths, by reading (nothing proved). `paths_agree` has "the path is Validated iff the acts validate its address", so a
validated address whose path cannot be used is one whose path is `mtu_failed`: `mtu_acts::lemma_too_small`. It takes four facts that no
lemma has of a run: the statement waits no longer for the challenge than the server did; the connection's clock is not after the acts';
no packet opened answers the challenge given up; and no answer of 1200 bytes and no Handshake packet came from there
(`!carried_full`). No run is known on which one of them is false (see "item 5" above).

**What dropping `unretired` from `lemma_road_timed` takes, by reading (not proved).** For a life ended by such a retirement, the one arm
of `gone_ok` that fits is `no_path`, and it asks more than `no_id_for`: for each validated address `x` that is neither `given_up` nor
`too_small`, every ID that `cid_for` allows must not count (`counts_for`) or be `given_again`. So it needs: (1) every unretired ID the
client gave was sent, last to an address other than `x` and sharing no ID of ours with it: of an ID held by a path that nothing went
under at the close, this is not shown; (2) the client's side (`never_rebound`), which `lemma_road_timed` does not have and must not be
given, so the shared-ID cases of item (d) have to be proved or shown false by a run; (3) `too_small`'s four facts.

**`lemma_too_small`'s four facts (cl-pathact4).** (2) is now `chal_wait::chal_told`, which also says that a challenge the history has as
sent in 1200 bytes went in an act of that size; (3) is proved (`mtu_acts::lemma_now_by`: an open connection's clock is not after its acts').
Left: (4) and (5). Both ask the converse of `validated_in` => `validated`: an answer that the acts count, to a challenge sent in 1200 bytes,
left the path's `mtu_ok` set. Per step `quic` has it (`api_spec::conn_fed::takes_fed`); no invariant of a run carries it. `chal_told` itself
is proved of runs only under `chal_run::sends_settled` (row mm-rec-paths), so `too_small` of a run is no better than that premise. By
reading, not proved: the shorter form is one run invariant, `mtu_failed` => `too_small`, set where the challenge expires
(`chal_live::lemma_live_failed` gives `path_failed`, and with `validated` that is `too_small`), in place of the facts at the last view.

## cl-pathact5: the merge of phase-cl-recpaths17

`phase-cl-recpaths17` (c08255b97) is merged over the accepted phase-cl-pathact4 (439b988e5). Its `settled_joined::lemma_joined_run` proves
`chal_run::sends_settled` of runs, which "Item (3)" took to be unproved.

What the join needed: `quic` had to keep `path::stays_home` through pathact4's holder-only ID paths (`conn::cids`, `conn::rx`); in `shell`,
`late_room::lemma_room_at_read` and `critic::cut_short::lemma_failed_is_given_up` needed a step each, and ten lemmas went over the cap in the
joined context. Cures: `spinoff_prover` or `hide(server_ok_run)` taken out; `hide(unit_ok)` in `UnitsG::timer_unit`;
`later_room::lemma_unfit_either` and `gone_probed_room::lemma_probed_room` by case; `gone_held::lemma_held_back` calls `lemma_unfit` from a
lemma whose `requires` leave `held_close_at` out; `gone_probed_room::lemma_probed_earlier`, `gone_told::lemma_addrs_step` and
`gone_kept::lemma_unit_ended` gave steps to lemmas of their own. No statement changed.

The first `Ready: db2fad7c5` was wrong: its seed runs were judged by exit code, and three of those lemmas were over 8M on some seed.
`quick.sh CRATE/MOD` exits 0 with a function over the cap (the gate is the whole-crate run's); read the counts in
`target/quick/CRATE.MOD.json`.

Checked: seed 0, every `shell` module (in batches), `quic` `conn::{cids, rx}` and whole `quictls`; seeds 0-4, the `shell` modules the cures
changed, largest 7.87M; `cargo test -p quic -p quictls -p shell`; `textgate`, `proof-callers`, `carryovers`. Red and left to the merge: `rfc-quantity`
(digests of `quictls::api_spec::qs_ensures::{allowed_qs_superseded_err, allowed_qs_key_changes_err}` moved).

### The `mtu_ok` step in `quic` (facts 4 and 5 of `lemma_too_small`, its lower half)

**Of one step.** `path::Paths::response_data`, `conn::resp_landed` and `api_spec::conn_fed::takes_fed` now say: a PATH_RESPONSE whose data went
in 1200 bytes on a path, and on no other, leaves that path's `mtu_ok` set, whether the challenge was still kept or an answer had come before
(`path_run::lemma_wide_taken`: a wide send is still kept while `mtu_ok` is not set). A path that no frame speaks of keeps what was sent and
its `mtu_ok` (`conn::size_kept` in `path_idle` and `path_took`; `path_heard::sizes_kept` of a timer, in `v_timed_out`).

**The Handshake half.** `wf_epoch` now has: a Handshake packet processed, the handshake's path has `mtu_ok` as well as `Validated`, and
`conn_inv` exports it (`api_spec::road::hs_wide`). No server change: where the recording site finds the Initial space gone and the path
`Validated`, `settled` already says a Handshake packet was taken.

**What is left of facts 4 and 5**, in `shell`: `met_paths::met_told` says `val_run(t).mtu_ok ==> carried_full(h, a, x)`; the converse
(`carried_full` ⇒ `mtu_ok` of the path to `x`) is to be carried the same way, through `met_steps`, `met_table`, `met_units`, `met_timer` and
`met_born`. A counted answer meets `takes_fed`'s clause; a Handshake packet opened from `x` meets `hs_wide` (the gate takes one from the
handshake's path alone). By reading, not proved: the acts' `counted_elsewhere` covers quic's `sent_elsewhere`, since a table has no `Dropped`.

**Over the cap before this step, and cured here:** `settled_due::lemma_failed_gives` (12M on two seeds), `rx_frames::on_new_cid_frame`
(8.26M), `h3s_glue::accept_conn` (8.24M, seed 4). The merge's checks had not run those modules on every seed.

