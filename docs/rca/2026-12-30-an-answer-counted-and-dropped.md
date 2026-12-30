# An answer the statement counts was dropped

- **Defect** (row `mm-past-full`): a path kept the data of eight given-up or replaced challenges (`path::MAX_PAST`).
  `master::answer_counts` counts the newest challenge sent and the eight before it. With a challenge out the server held those
  nine; with none out (all expired, or the newest started and not yet sent) it held eight, and dropped the answer to the ninth.
- **Run** (`crates/quic/tests/path_given_up.rs`, `late_answer_to_the_first_full_challenge(9)`): nine challenges of 1200 bytes
  without an answer in time, then the answer to the first. The server took nothing and stayed on the old path, where the
  statement has the path as carrying 1200 bytes and in use. The test expected the drop, and its comment said the statement did
  too.
- **Escape**: the quic lemma (`chals_by::lemma_taken_newest`) proves only that what a path takes counts, not that what counts is
  taken. The other direction is `shell::paths_valid::answers_kept`, an open premise of `rtts_step::dg_left`.
- **Class**: a bound proved in one direction only, between a table of fixed size and the history it stands for.
- **Fix**: room for nine kept (`path::PAST_CAP`); when a challenge goes out, the oldest past `MAX_PAST` is forgotten
  (`Past::trim`). So a path takes exactly the answers to its newest `MAX_PAST + 1` sent challenges that it has not had yet.
  `lemma_taken_newest`'s statement is unchanged.
- **Catch**: the test above, now 9 taken and 10 not.
- **Left open**: the run invariant that what counts is taken (`dg_left`'s first part). This fix removes the run on which it
  was false; it does not prove it.
