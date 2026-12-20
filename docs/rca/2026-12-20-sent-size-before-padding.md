# Sent-packet size recorded before padding (bind-sent-size, 2026-12-20)

- **Defect**: `Connection::build_space_packet_b` records each packet in the recovery store as it is built
  (`commit_space_packet_b` -> `commit_record_b` -> `rs_record_b`, size `packet_len(p) == out_packet_len(p@)`), and
  `poll_transmit_b` pads the datagram afterwards (`pad_built`, crates/quic/src/conn/tx_build.rs), growing one recorded
  packet's `padding`. A datagram carrying an ack-eliciting Initial is thus recorded short by up to its padding: the
  padding is outside `bytes_in_flight`, so a padded datagram can pass the congestion window by its padding (RFC 9002 §7:
  MUST NOT send if bytes_in_flight would exceed cwnd), and acknowledged or lost bytes are under-counted. Not fixed yet:
  carryover bind-sent-size stays open.
- **Escape**: the row (from 3d2) described the pre-scaffold `Recovery`/`SentPackets`; the RecSpaces cut-over (QC-6b)
  replaced those bodies, and `rec_step_sent` takes the size its caller passes. No invariant ties a record's `size` to
  the packet the log holds under the same packet number, so the record and the logged datagram can disagree.
- **Class**: C-new "ghost record diverges from the logged wire object": two views of one packet (the recovery record and
  `out_log`) with no `wf` tie between them.
- **Catch** (deliverable of the fix, preference 1): a `wf` clause tying every in-flight record of space `k` with packet
  number `pn` to the packet of `out_log` with that number: `size == out_packet_len(packet)`. With it, recording before
  padding fails `commit_datagram`'s `wf`.
- **Evidence**: found by reading the call order in the P6-FILL review (tx_build.rs `pad_built` after
  `build_space_packet_b`, datagram.rs `pad_result` updating packet `i`); the catch's proof failure is the evidence once
  the clause lands.
