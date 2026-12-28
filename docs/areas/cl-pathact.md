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
   time before the answer. Whether the wait itself can go is open (row late-answer-waits, with mm-past-full).
5. Checked at c181ef7e9: `quic`, `quictls` and `shell` ran whole on seed 0; the modules that failed there or changed after were fixed
   and pass on seeds 0-4. `cargo test` (quic, quictls, shell), ct-check and the gates pass, but `carryovers` (a `docs/roadmap.md` row)
   and `ratchet-walk` (shallow clone). Five `shell` proofs ran out of the limit after the merge; no statement changed. A `hide` cost
   more than it saved in two of them (`home_streams::lemma_all_sent`: 0.1M bare, over 11M with two).

## mm-path-act item 4: the challenge's deadline

Ruling (integrator): the server is brought to the statement. A challenge's deadline is fixed as it goes, three `chal_pto` then.
**For the integrator**: `theorem_expired_rfc9000_8_2_4` now asks three PTOs as they were at the send (`AmpEv::Asked` records that PTO),
not as at the expiry; `paths_asked` lost the PTO argument. Left: row mm-path-backoff, and `to == was` without the `given_up` exception
(it needs the server's active path tied to `master::current_path` over a run).
