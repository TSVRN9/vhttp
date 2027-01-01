# An answer was taken after nine later challenges went out

- **Defect** (in the server): a path keeps the data of the challenges it gave up (`path::Past`), and forgot the oldest by how
  many it kept: `past_trim` drops one only when more than `MAX_PAST` are there. A challenge that is answered is not kept, so
  one that had no answer stayed while any number of later ones went out and were answered. Its answer was then taken: the path
  noted as the last validated, the 1200 bytes confirmed if it went in them. `master::answer_counts` counts the newest
  challenge sent to the address and the `MAX_PAST` before it (RFC 9000 §8.2.4, the owner's ruling of 2026-12-29), so
  `master::current_path` could differ from where the server then fell back.
- **Run** (`crates/quic/tests/path.rs`, `an_answer_older_than_the_newest_sends_is_not_taken`): one challenge on path 1 without
  an answer, nine later ones each answered, then the answer to the first. The server took it.
- **Found**: by reading, before the proof of `dg_left`'s failed arms (docs/areas/cl-recpaths.md, "Answered in the history,
  counted by the acts").
- **Fix**: an answer is taken only of the path that sent its data among its newest `MAX_PAST + 1` (`path::sole_taker` asks
  `recent`; `on_response` no longer looks for a taker among paths that did not). The path's history says it of each answer
  (`path_run::answers_new`, in `path_ran`), so no operation can take another.
- **Escape**: `past_trim` was read as "the newest eight before this one", which it is only while none is answered. The fix of
  2026-12-30-an-answer-counted-and-dropped tested nine later challenges all unanswered, and the lemma that what a path takes
  counts (`chals_by::lemma_taken_newest`) is of a path never validated, where none was ever answered.
- **Class**: a bound on a table's size standing for a bound in age, proved only of the histories where the two agree. Closed
  for PATH_RESPONSE data: the bound is now said of the history, of every answer.
