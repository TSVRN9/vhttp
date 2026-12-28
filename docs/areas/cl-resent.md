# cl-resent: rows mm-resent-acked and mm-reset-through (`act_ok::frame_left`, the master theorem's premise `acts_allowed`)

RFC 9000 §3.3: a sender MUST NOT send a STREAM, RESET_STREAM or STREAM_DATA_BLOCKED frame for a stream in a terminal state. `frame_ok` says it with
`all_through` (acknowledged), with no `Counted`. Ruling: the statement stays as it is. A frame polled between the arrival of an acknowledgment and the
time loss recovery takes it in is the server's fault, to be fixed in the server, not excused.

## Done
- quic keeps account of what was in flight at a reset (`after_reset.rs`): a reset part ends in `ResetRecvd` when all came through and owes no
  RESET_STREAM (docs/rca/2026-12-28-reset-after-all-acknowledged.md).
- A reason read in a request resets only to give up the answer (`aborted.rs`).
- Of every life, whatever address its client is on, no datagram says again what recovery had taken the acknowledgment of (`linked_all.rs`):
  `lemma_linked_upto` (every open connection's acts are linked to its recovery history, one-address or not), `lemma_hushed_upto` (and so is hushed
  every `Sent` act, of a connection that closed mid-transmit too).

- `frame_left` and `packet_left` are gone. A transmit unit says that loss recovery's queue of its connection is empty (`theorem::unit_turn`:
  `queue_counted`); `linked` says that each 1-RTT packet taken from the queue is counted (`home_lasting::counts`), so each acknowledged one is
  (`lemma_acked_counted`); frames of streams are in 1-RTT packets alone (`linked_all::lemma_streams_late`, from recovery's records and `all_low`).
  Then `all_through` of a STREAM frame's stream gives `told_first` (`cut_let::lemma_stream_let`), and `counted_on` of a RESET_STREAM's holds.
  Both rows are closed (docs/rca/2026-12-28-acknowledged-and-not-yet-counted.md).
