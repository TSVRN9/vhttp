# The connection told behind another's ID was looked up in the route table (2026-12-30)

- **Defect**: `told_token::token_owner` (who is told of a datagram whose first bytes name another connection) was the route table's one entry for the token, and `units_g::dgram` read it the same
  way (`route.reset_owner`). Where two clients had given one token and the table's one had retired it or ended, nobody was told (RFC 9000 §10.3.1: "all stateless reset tokens associated
  with the remote address on which the datagram was received").
- **Mended**: both sides ask the first connection that takes the token at that address (`theorem::token_owner`; `units_g::dgram::token_owner`), as `shell_route` does.
- **Escape**: two branches were written apart. One mended this class for the datagram that names no connection ID of ours (`2026-12-30-token-of-the-other-lost.md`); the other added a second
  reader of the table's entry, under the same name `token_owner`, in another module. The merge was clean, and the statement of the second branch read its own copy, so it proved what the
  server did.
- **Class**: C6. A spec that reads the server's cache is met by the server that trusts the cache.
- **Catch**: there is one `token_owner` in the specs now, and the join (`own_reset::all_behind_heard`) says of every datagram behind another's ID that the token's connection hears it unless
  the token was given to another life too (`given_to_another`), which a lookup through the table alone cannot meet.
- **Statement**: `master::received_ok` through `reset_seen`; these datagrams are still under the premise `assembly::resets_answered` where `own_reset::told_left` holds.
- **Evidence**: `crates/shell/tests/respond_g.rs`, `a_token_retired_by_one_client_still_resets_the_other_behind_its_id`.
