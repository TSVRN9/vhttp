# The 1200 bytes a challenge carried were forgotten when its data was drawn again

- **Defect** (in the server): an answer to the challenge now out took that one's size alone (`path::answered_path`,
  `answer_at`), not that of a kept challenge with the same data. With the data drawn twice, the first in 1200 bytes and the
  second short, the answer left the path's MTU unconfirmed, though the path had carried 1200 bytes: a probe later given up
  would set it aside (RFC 9000 §14.2), where `master::carried_full` says it carries them.
- **Run** (`crates/quic/tests/path.rs`, `an_answer_counts_the_1200_bytes_of_a_kept_challenge_with_the_same_data`). It needs
  two draws of 8 bytes to meet, or a caller that passes the same ones: no statement takes a premise about draws.
- **Found**: by reading, stating "an answer to a challenge sent in 1200 bytes confirms the path" for the timer's road step.
- **Fix**: either going in 1200 bytes confirms it (`answered_path`, `path_run::val_step`, `answer_at`).
- **Escape**: the two places a challenge's data is looked for were read as exclusive (the one out, else the kept ones).
- **Class**: a lookup by data that stops at the first holder of it, where data need not be unique. Closed for the MTU: the
  only other read of the kept challenges' size (`past_wide`) is the answer's, which now asks both.
