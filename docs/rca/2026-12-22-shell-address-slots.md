# Datagrams that no key opens took the slots of a connection's addresses (2026-12-22, cl-membound2)

- **Defect**: the shell gives each datagram a path by its source address (`path_for`) and wrote the address into the
  slot's table (`UnitsG::deliver`) whether or not the connection took the path. quic adds a path only for a packet that
  passes its gate, but the shell's table has the same four places: three datagrams with a connection's ID, from three
  addresses, filled it for the connection's life, and the client's next address (a NAT rebinding, RFC 9000 §9.3) was
  dropped. Whoever has seen one packet can send them; no key is needed.
- **Escape**: `path_of` and `paths_full` stated the behaviour as it was: a drop when every place holds *an address*, not
  when the connection holds every path. The same defect was fixed in quic (eef89e1) and in the first shell's draft (3e
  preflight C1); the verified shell brought it back, and the row for the class (cat-C10) named the shell's table but was
  never taken.
- **Class**: C10 (unauthenticated resource exhaustion).
- **Catch**: a proof over the run. `path_taken` and `paths_full` (crates/shell/src/theorem.rs) are stated on the paths the
  connection holds (`qs_paths`): a datagram is dropped for want of a path only when the connection itself holds all four
  at other addresses, a held path keeps its address, and an address with a path keeps it. `QuicServerApi::paths_held`
  answers it in at most four units, so no cost envelope moved. What is left of the class for paths is in cat-C10 (that
  quic takes a path only for a packet that opened is code, not an ensures) and sc-cf-path-evict (authentic packets
  replayed first from four addresses).
- **Evidence**: `spoofed_garbage_takes_no_address_slot` (crates/shell/tests/respond_g.rs) failed "after 3 spoofed
  datagrams" and passes after 40.
