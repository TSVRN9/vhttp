# Fns the byte gate read only a clause of, as an ensures had `if .. else` (2026-12-25, cl-m1)

- **Defect**: `tools/ask_sites.py` takes for a fn's body the first brace group that no clause goes on after. `else` was not among
  the words that go on, so in `x == if a { b } else { c }` the group `{ b }` was the body and the real one went unread. Six
  steps with no report were hidden, each in a fn whose clause speaks of the bytes: the closes in `Connection::close_on_error`,
  `on_gated_one_b` and `complete_checked_b` (two), and a `pop` in `poll::vec_into_cap` and in `drop_events` of the shell. The gate
  also named three steps that are only spec text (`record_packet`, `packet_recorded_b`, `after_frames_b`).
- **Escape**: the fix of 2026-12-25-ask-sites-const.md listed the words a clause goes on with and left this one out. A wrong body
  shows only when its text happens to name a call, as those three did.
- **Class**: C1 (a statement beyond its evidence): a checker that passes over what it cannot read.
- **Catch**: `else` goes on with a clause; no fn body is followed by it.
- **Evidence**: the six are read, and none asks for a byte: the closes have an empty reason phrase, which they now report as 0, and
  the two `pop`s are a list's, not `Reassembly::pop`; the first is now written `Vec::pop`, the second is left to the shell's branch.
  No bound was wrong. Demo "ask-sites: a buffer in a fn whose ensures has an if and else" fails on the old script.
