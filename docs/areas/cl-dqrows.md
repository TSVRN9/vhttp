# cl-dqrows: the duvetquic audit's open rows

Branch `phase-cl-dqrows`. State at 2026-12-28 05:45 UTC.

## Done

- Closed: `dq-size-close`, `dq-frames-processed`, `dq-lost-in-poll`, `dq-second-probe`.
- `dq-ack-path`, the reset half: `theorem_reset_traced_rfc9000_9_4` (api_spec/path_reset.rs).
- `dq-ack-path`, the loss pass's path: `theorem_ack_threshold_path_rfc9002_6_1_2` (api_spec/ack_path.rs).

Checked: `scripts/quick.sh quic` on seed 0 in the branches that made these; the two halves of `dq-ack-path` were proved on
separate trees and merged, and the whole crate last passed in the second one, which holds both.

## Left

- `dq-ack-path`: after a NEW_CONNECTION_ID frame any path is accepted (the row says what closes it).
- `dq-evict-as-lost`: unfinished, `docs/wip/cl-dqrows-evict.patch` (on cde53b661, `git apply --3way`). The quic half
  is committed inside it and verified; shell's model is half proved.
- Not run anywhere: seeds 1-4 of most changed modules, `cargo test`, `shell`, `quictls`, `ct-check`.

## Next step

Apply the patch, run `scripts/quick.sh shell`, fix what fails, then quic again (the branch moved under it), close the row.
Then run `shell` and `quictls` on the branch: `conn_step_on_datagram` gained clauses.
