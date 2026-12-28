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

## Left
`frame_left` still asks `!all_through` of STREAM and `counted_on` of RESET_STREAM. Both follow once no poll happens while an acknowledgment waits in
recovery's queue. Session cl-lostq adds `has_records` / `count_record`; asked whether its drain empties the queue before every poll.
