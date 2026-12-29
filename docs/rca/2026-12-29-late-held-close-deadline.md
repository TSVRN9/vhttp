# A close that went late left no time to be heard (cl-goneshut)

- **Defect**: `Lifecycle::enter_closing` set the closing deadline three PTOs after the decision to close and `on_close_sent` left it. A server
  asked to stop (or closing for what it need not close for) while the limit of RFC 9000 §8.1 held its CONNECTION_CLOSE sent it when a datagram of
  the client's made room, and dropped the state at the old deadline: measured, 100 ms after the send. RFC 9000 §10.2 allows the drop (the closing
  state began at the decision) and asks "at least" three PTOs, but `master::gone_ok` counts a close that did not have to happen from when it was
  said, and was false of that history: the theorem could not be proved of the server.
- **Escape**: `lifecycle::shut_went` stated the deadline fixed from the start, so every proof agreed with the code, and the shell never needed the
  drop after such a close (`gone_excused` covered it).
- **Class**: the code's event and the statement's event differ (decision to close against close sent); unproved clauses hide the difference.
- **Fix**: the first send of a close of choice restarts the period (`Lifecycle::on_close_sent`, `by_choice`, `restart_at`): never earlier than
  before. `shut_went` says exactly that: the same deadline but at that one send, then `restart_at(d, s, r)`. A required close keeps its deadline
  (`due_at` asks to wake by it).
- **Catch**: `quic/tests/closing_packet.rs` `a_late_held_close_of_choice_restarts_the_period` (before the fix it got 3073000 for 6045000), and
  `a_late_held_required_close_keeps_its_end`.
- **Sweep**: "of choice" is told by the code (H3_NO_ERROR, H3_GENERAL_PROTOCOL_ERROR, FINAL_SIZE_ERROR, INVALID_TOKEN, KEY_UPDATE_ERROR,
  AEAD_LIMIT_REACHED) or, where a required close carries the same code, by a mark set where the reason is found (`Lifecycle::mark_may`): an ACK
  of a number never sent and a RETIRE_CONNECTION_ID of the ID its packet went to (`on_frames_b`), a STOP_SENDING or MAX_STREAM_DATA for one of
  the streams we open (`on_stream_frame_b`), our control stream stopped with none of it sent (`Connection::close`, H3_CLOSED_CRITICAL_STREAM,
  `Streams::part_reset_unsent_b`). The last was first told by "no 1-RTT packet went", which missed the stop that follows 1-RTT packets none of
  which carried the stream (a client's stream window of 0 on unidirectional streams), and then, for one commit, by the code alone, which gave
  a required close a later deadline than `due_at` asks for. It asks the stream's `sent_end` now. Tests in `quic/tests/h3_server_g.rs`:
  `a_late_close_for_a_stop_of_an_unsent_control_stream_restarts_the_period`, and `a_late_required_close_of_a_critical_stream_keeps_its_end`
  (on the code-alone mark it got 3172040 for 3072040).
  FLOW_CONTROL_ERROR, which `master::may_pass` also lets wait on a stream past or against its final size, is not marked: a part judges the
  final size first (`streams::rx_outcome`), so the server says FINAL_SIZE_ERROR there, which is of choice by its code.
