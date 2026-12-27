# A small piece was owed for each few bytes of credit, and a packet past the last record (MM-101, MM-102, cl-redteam, 2026-12-26)

- **Defect**: `able` (what a server that sleeps may not leave undone) had stream bytes owed as soon as the client's credit and the window let them go. A lawful server, ours, keeps new bytes back while fewer than 256 may go and four pieces as short
  are not acknowledged, or while the acknowledged bytes lie in 64 pieces apart: else a client that grants a byte at a time has it remember a piece a byte. And `may_go` had no room for what the server remembers of packets in flight: a client that
  acknowledges nothing, with a wide window, would have it remember any number of small packets.
- **Escape**: both were known since cl-owes (rows mm-stream-held, mm-held-records) and `asleep_ok` is not proved of the lives, so no proof failed.
- **Class**: C6. A duty with no RFC sentence behind "at once", and none of the limits that a server needs against a hostile client.
- **Fix**: `dripping`, an exception for `Duty::Stream` read off the acts, no wider than the rule in quic's `SendStream::dat_piece_spec` and `new_ok_spec`; `sent_unsettled(..) < MAX_RECORDS` in `may_go`. `due_at` keeps the old condition (`may_fly`): a full table
  does not stop the probe timer. Bytes that were lost, 256 new ones or more, and a stream's end alone are owed as before.
- **Catch**: `critic/held_bytes.rs` has both cases accepted, and refuses a server that keeps bytes back though the client acknowledged all that went, or though fewer than four small pieces wait.
- **Evidence**: `critic::held`, `critic::held_bytes`.
- **Narrowed at the landing**: the first form of `may_go` excused a PATH_RESPONSE and a HANDSHAKE_DONE too, which an RFC has sent at once; `able` asks `may_fly` of both, and `lemma_echo_waits_for_table_rejects` refuses the excuse.
- **Joined with cl-owes3's fix of the same** (docs/rca/2026-12-25-room-of-another-path.md): `kept_back` in place of `dripping`: the four short pieces must lie behind a byte on its way, so that an acknowledgement or a loss ends the wait.
  `tracked` below `N_DATA` in place of `sent_unsettled` below `MAX_RECORDS`: with 1024 the statement still refused our server from 992 in flight on, where it stops new data and keeps 32 places for probes; `critic::held_bytes::lemma_table_with_room_rejects`
  refuses one that stops at 991. The cases and breaches of the first form are in `critic/held.rs` and `critic/held_bytes.rs`.
- **Left**: our server keeps a PATH_RESPONSE, or a HANDSHAKE_DONE that was lost, back while the table is full (row echo-held-records), and `asleep_ok` over the lives (row owes-lift).
