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
- Cheapest step: `to != x` and "right after a packet", for a unit whose last opened packet moves a connection (`pathed::follows`).
