# What lets the server wait was read off one path and three limits (MM-101, MM-102, MM-176, MM-149, MM-177, cl-owes3, 2026-12-25)

Found by cl-owes (MM-101, MM-102) and by cl-owes3, which read each gate that quic has before a datagram against `master::able`.

- **Defect**, by clause, with the history it judged wrong:
  1. `Duty::Stream` (MM-101) wanted each byte the client's credit lets go at once. Ours keeps new bytes back while four pieces shorter than 256 bytes are unacknowledged, or while 64 runs of bytes were acknowledged out of
     order. No RFC has a byte leave at once.
  2. `may_go` (MM-102) knew the window, the burst limit, the amplification limit and the connection IDs. It did not know a full record of the packets in flight (992, and places for probes above that), nor a path too small for
     1200 bytes, where RFC 9000 §14.2 forbids every packet but a close and a path probe. The probe of a timeout and the acknowledgement were owed there too.
  3. `Duty::Echo` and `Duty::Challenge` (MM-176) asked for the window of the path the connection is on, though the datagram goes to another. Too strict where that other path's window is full, which RFC 9002 §7 says holds it
     back; and too lax where it has room and the first is full: a server that never answered the challenge was let through.
  4. The probe timeout in `due_at` (MM-149) was set aside on an unvalidated path if `may_go` failed, so also for a full window. A probe needs no window; RFC 9002 §6.2.2.1 sets the timer aside for the amplification limit
     alone. Too lax: a server could sleep past its probe timeout and leave a handshake to die.
  5. `room_on` (MM-177) counted a burst without the datagrams of a probe, which the connection counts against RFC 9002 §7.7's limit. After a probe timeout it was owed bytes that its limit held back. MM-140 had put the same
     right in `window_met`; the two readers of the limit are now of one function, `burst_most`.
- **Escape**: `asleep_ok` is an open clause, so no proof of ours met it. Its critics each gave `may_go` as a premise and asked nothing of a history where one of the limits is met.
- **Class**: C6. The shape: one predicate for "it may send" served duties that go to different places and under different limits.
- **Fix**: `room_on` is of a path; `may_fly` is `room_on` of the current path with an ID and not `too_small`, and `may_go` that with `tracked` for the record (which excuses no PATH_RESPONSE and no HANDSHAKE_DONE); `may_reach` is `room_on` of the path the datagram goes to; `Duty::Probe`, `ack_room`
  and the timer have the limits that hold for them. `kept_back` excuses new bytes of a stream behind the short pieces (`short_run`) or the runs (`gap_run`), and both need a byte of the stream on its way.
- **Catch**: `critic/held.rs`. The histories refused before are accepted (`lemma_short_pieces_owed_rejects`, `lemma_gaps_owed_rejects`, `lemma_full_records_owed_rejects`, `lemma_too_small_owed_rejects`, `lemma_other_window_rejects`).
  The excuses end where they should: with nothing in flight (`lemma_none_in_flight_rejects`, `lemma_empty_record_excuse_rejects`), with 256 bytes to send (`lemma_long_piece_kept_rejects`), with fewer than four short pieces
  (`lemma_few_pieces_rejects`), and for a close on a path too small (`lemma_too_small_close_kept_rejects`). The two lax ones are refused (`lemma_echo_behind_window_rejects`, `lemma_pto_behind_window_rejects`).
- **Not proved**: that our own lives keep `asleep_ok` (row owes-lift). Until then the four are read against quic's gates, not derived from them.
