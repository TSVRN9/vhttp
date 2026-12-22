# Sent-packet size recorded before padding (bind-sent-size, 2026-12-20)

- **Defect**: `Connection::build_space_packet_b` records each packet in the recovery store as it is built
  (`commit_space_packet_b` -> `commit_record_b` -> `rs_record_b`, size `packet_len(p) == out_packet_len(p@)`), and
  `poll_transmit_b` pads the datagram afterwards (`pad_built`, crates/quic/src/conn/tx_build.rs), growing one recorded
  packet's `padding`. A datagram carrying an ack-eliciting Initial is thus recorded short by up to its padding: the
  padding is outside `bytes_in_flight`, so a padded datagram can pass the congestion window by its padding (RFC 9002 §7:
  MUST NOT send if bytes_in_flight would exceed cwnd), and acknowledged or lost bytes are under-counted. Fixed
  2026-12-21 (P6-SENT, below).
- **Escape**: the row (from 3d2) described the pre-scaffold `Recovery`/`SentPackets`; the RecSpaces cut-over (QC-6b)
  replaced those bodies, and `rec_step_sent` takes the size its caller passes. No invariant ties a record's `size` to
  the packet the log holds under the same packet number, so the record and the logged datagram can disagree.
- **Class**: C-new "ghost record diverges from the logged wire object": two views of one packet (the recovery record and
  `out_log`) with no `wf` tie between them.
- **Catch** (deliverable of the fix, preference 1): a `wf` clause tying every in-flight record of space `k` with packet
  number `pn` to the packet of `out_log` with that number: `size == out_packet_len(packet)`. With it, recording before
  padding fails `commit_datagram`'s `wf`.
- **Fix** (ruling COORD-CT121; quiche and ngtcp2 also record a packet only once it is final): the build chain takes
  packet numbers and frames but records nothing (`Connection::unrec`: each packet's pieces stay pending, with a record
  slot kept for it, `room_after`); `data_datagram_b` pads, then `record_built_b` records every ack-eliciting packet at its
  final length, right before `commit_datagram`. `data_datagram_b` ensures `flight_counted`: no packet in flight without
  its record, `bytes_in_flight` up by exactly the datagram's bytes in flight, and the datagram within the window and
  burst room unless it probes.
- **Evidence**: with the catch in `wf_pn` and recording still before padding, `data_datagram_b` did not verify
  (phase-p6-fill6, ad409d90); it verifies with the record pass. `padded_initial_counts_its_padding` counts 1200 bytes
  charged for a 1200-byte datagram.
