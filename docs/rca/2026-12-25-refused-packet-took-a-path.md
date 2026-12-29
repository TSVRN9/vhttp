# A packet refused with the close took up a path (RFC 9000 §9, 2026-12-25)

- **Defect**: `Connection::close_on_error` admitted the path of the datagram before it closed the connection: a slot in the path table and
  in loss recovery for an address of which no packet was processed. Nothing was sent there (the close goes on the active path), but the
  table then held an address no packet of the log came from. With the table full (`MAX_PATHS`) it was worse: the path could not be admitted, and
  the connection stayed open though the packet's error MUST close it (RFC 9001 §6.2 and the frame errors of RFC 9000 §11).
- **Escape**: the specification of the call said what closed when there was room, and named the full table as an exception (`path_shut`); it
  said nothing of a path being new. No statement asked by which packet a path is new.
- **Class**: C9's neighbour: an exception carried in an ensures because the code had one, not because the RFC has.
- **Fix**: `close_on_error` closes and takes up no path.
- **Catch**: `path_held` (quic `api_spec/path_by.rs`), in `conn_took_logged` and `conn_fed`: a path is new to the connection only if a packet
  of the datagram was processed. Proof, no exception.
- **Evidence**: with the admission put back, `close_on_error` fails `path_held(.., false)`: it was so while this was being proved, and the
  clause had to except a connection that closed.
- **The class, looked for**: `on_counted_one` alone admits paths besides, for a packet that passed the gate and is processed.
