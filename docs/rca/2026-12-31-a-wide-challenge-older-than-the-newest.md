# A kept challenge older than the newest sends said the path carries 1200 bytes

- **Defect** (in the server): an answer took the path's MTU as confirmed from any kept challenge with its data that had gone
  in 1200 bytes (`path::answered_path`, `past_wide(p.past, data)`). A kept one can be older than the newest `MAX_PAST` + 1
  sends, for one answered by the challenge out is not kept. With its data drawn again for a short challenge the answer was
  taken (`recent`), and the path was `mtu_ok`: a probe later given up there does not mark it (RFC 9000 §14.2), where
  `master::counted_at` with `full` has no send of 1200 bytes and `carried_full` is false.
- **Run** (`crates/quic/tests/path.rs`, `an_old_kept_challenge_of_1200_bytes_says_nothing_of_a_short_one_with_its_data`). It
  needs two draws of 8 bytes to meet: no statement takes a premise about draws.
- **Found**: by proof design, stating "an `mtu_ok` path carries 1200 bytes by the acts" for the paths' invariant.
- **Fix**: only the newest sends say it (`past_wide(p.sent, data)` in `answered_path`, `val_step`, `answer_at`), the window
  the statement has. A padded challenge out is among them, so nothing else changes.
- **Escape**: docs/rca/2026-12-31-the-1200-bytes-a-drawn-twice-challenge-carried.md added the kept ones to the lookup and
  did not ask whether each kept one is still among those an answer may count for.
- **Class**: a fact read off a store whose window is not the statement's. Closed for the reads of a challenge's data: what an
  answer takes (`takes`), whether it counts (`recent`) and what it says of the size (`sent`) now have the newest sends.
