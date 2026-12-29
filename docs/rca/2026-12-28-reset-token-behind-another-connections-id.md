# A Stateless Reset behind another connection's ID is not compared (row cl-reset-corners (4), 2026-12-28)

Known from reading `rfc_route` (docs/areas/cl-recv.md); now reproduced by a test. **Not fixed.**

- **Defect**: `quic::route::rfc_route` takes the Destination Connection ID before the reset token. A datagram whose first bytes name connection b and whose last 16 are a token of connection j, from an
  address of j's, goes to b, which compares its own tokens alone. j goes on. RFC 9000 §10.3.1 compares with "all stateless reset tokens associated with the remote address", and lets the check be
  skipped only where a packet of the datagram was processed. An honest client gets here only if 8 bytes it drew are a live ID of ours.
- **Class**: C1 (a lookup that stops at the first key, where the RFC asks a second of the datagram the first key could not use).
- **Escape**: `rfc_route` is what `dispatch_ok` says of the server, so the unit proofs hold of it. `master::received_ok` does ask `reset_seen` of j; `assembly::resets_answered` is assumed for the
  datagrams of `resets_left::reset_corner`, and this is one.
- **Evidence**: `crates/shell/tests/respond_g.rs` `a_reset_behind_another_connections_id_is_heard` (`#[ignore]`) fails with "the reset did not end its connection".
- **What the fix needs** (R2c allows it): the route may give j the datagram only where `master::ends_in_ended_token` then holds, for b's packets are not read. That asks `is_reset_to` at
  `ev_peer(h[at])`: the ID of the token was sent to the very address the datagram came from. The server does not know that of a connection with two paths: `theorem::shell_route` asks `holds_addr`, any path
  of j's (row reset-token-addr, the same missing link from a datagram of `out_log` to its address). Routing on `holds_addr` alone would leave b's packets unread where nothing excuses it. So, in order:
  1. row reset-token-addr's per-ID match (or route first only where every path of j's has one address);
  2. `shell_route`: `Existing(b)` with `reset_of` another j that is open and takes the token at `from` becomes `Reset(j)`; a datagram with no such token goes as before;
  3. the proofs that get `Existing(b)` from the Destination Connection ID, and the statements over lives that say b opened the datagram (`heard_out`, `taken`), take `ends_in_ended_token` as the way out.
