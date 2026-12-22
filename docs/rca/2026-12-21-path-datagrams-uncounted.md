# Path datagrams outside recovery and congestion control (bind-path-amp, 2026-12-21)

- **Defect**: `Connection::send_path_datagram` sent PATH_CHALLENGE and PATH_RESPONSE datagrams without a record and
  without asking for the window's room, one padded 1200-byte datagram per owed response. On a validated path a 62-byte
  datagram of four challenges drew 4800 bytes (77:1), at any rate the peer chose. RFC 9002 §7 (MUST NOT send if
  bytes_in_flight would exceed the congestion window) has one exemption, PTO probes; RFC 9000 Table 3 marks neither frame
  as out of flight, and RFC 9000 §8.2.2 names congestion control as what may delay a PATH_RESPONSE.
- **Escape**: 3d2 ruled path datagrams outside congestion control (E2) and wrote it down as a comment. No `ensures` of the
  path send mentioned the window, so nothing contradicted the comment.
- **Class**: "ghost record diverges from the logged wire object" (2026-12-20-sent-size-before-padding.md), its other half:
  a logged packet in flight with no record at all.
- **Catch**: `build_path_datagram` ensures `path_counted`, as `data_datagram_b` ensures `flight_counted`; between them and
  CONNECTION_CLOSE (not in flight) they are every sender. `path_counted`: the packet has its record, with its length on the
  wire; its path's `bytes_in_flight` and the burst count grew by exactly its bytes; it fit that path's window and the
  burst limit, padding included. The ratio is a conjunct of `Connection::wf` (`p6::resp_ok`) and of `conn_inv`
  (`resp_ratio_ok`): on every path, no more PATH_RESPONSE datagrams than datagrams received, over the connection's life.
- **Fix**: `choose_path` picks a path only if its owed frames fit the §8.1 budget, the path's window and the burst limit;
  `take_path_frames` takes every owed response at once, so they share one datagram; `send_path_packet` records it
  (`path_datagram` set: its loss is no congestion signal, RFC 9000 §9.4) before `commit_datagram`. 62 bytes now draw 1200
  (19:1) while the window has room, and nothing once it is spent.
- **Evidence**: `path_responses_share_a_counted_datagram` counts the datagrams, frames and bytes charged until the window
  closes.
