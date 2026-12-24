# A datagram no packet of which opens takes a connection's address slot for good (open)

- **Defect**: `UnitsG::deliver` (crates/shell/src/units_g/dgram.rs) sets `g.addrs[p] = Some(from)` after every `receive`, whether or not a
  packet of the datagram opened, and nothing clears a slot. A connection has `MAX_PATHS` = 4. So three datagrams of a few bytes with the
  connection's ID (it is in the clear in every short header) from three made-up addresses fill the table, and when the client's address
  changes, `path_for` finds no slot and every datagram of it is dropped (RFC 9000 §9 has the server follow it). No key is needed; the rows
  aud-s6 and sc-cf-path-evict speak only of copies of authentic packets.
- **Found**: by reading, against `received_ok` (`takes_from` counts the addresses packets *opened* from), so `received_ok` is false of the
  server in that history. Not run as a test.
- **Escape**: `path_of` and `paths_full` say what the code does and not what a slot is for; no clause ties a slot to a path of quic's.
- **Fix, to do** (row cl-slot-unopened): keep the slot only if quic has the path after `receive`. quic adds one only for a packet that
  opened (`ensure_path`). It needs an exec question in quictls' API and `path_of` with "or nothing recorded". The class is closed by an
  invariant: every slot taken is a path of quic's (`qs_paths(q) == addrs.dom()`; today only `subset_of`).
