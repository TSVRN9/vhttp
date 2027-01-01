# A reset token that two clients gave was lost with the first of them (2026-12-30)

- **Defect**: the route table holds one connection for a reset token (`CidUpdate::AddToken` refuses a second), and the shell looked at the token's other owners (`token_owner`) only where
  the table's connection did not take it (`shell_route`). So once the first connection retired the ID, or ended, the table had no entry: a datagram ending in the second client's token
  went to nobody (a Stateless Reset of ours) and the second connection stayed open. RFC 9000 §10.3.1: the comparison is with "all stateless reset tokens associated with the remote address
  on which the datagram was received". Two clients at two addresses may give one token, lawfully (`two_clients_with_one_token_are_each_reset_at_their_own_address`).
- **Mended**: `shell_route` asks the owners' set for every datagram that names no connection ID of ours and that the table's connection does not take, also where the table has none
  for its end (`units_g::dgram`, `by_owner`).
- **Escape**: the table's one entry per token was read as "who has this token", and the owners' set was added only as a second look behind a hit.
- **Class**: C6. A cache with one entry per key used as the set of the key's holders.
- **Catch**: `own_reset` and `reset_out` say the reset of every life but one given to another connection too (`given_to_another`), which a lookup through the table alone cannot meet.
- **Statement**: `master::received_ok` through `reset_seen`; it was not proved of these datagrams (`resets_left::reset_corner`, `given_elsewhere`).
- **Evidence**: `crates/shell/tests/respond_g.rs`, `a_token_retired_by_one_client_still_resets_the_other` failed before the change (the reset was answered).
- **Others**: quinn keys its reset tokens by (remote address, token) and ngtcp2 keeps each connection's own, so neither loses one by the other's end.
