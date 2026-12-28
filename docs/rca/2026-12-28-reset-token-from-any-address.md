# A Stateless Reset token is matched from any address (row reset-token-addr, 2026-12-28)

Found by two audits reading the code; reproduced by a test.

- **Defect**: RFC 9000 §10.3.1 compares a datagram's last 16 bytes with the tokens "associated with the remote address on which the datagram was received". Ours compared them with every token of an ID in
  use: the route table is keyed by the token alone, and the connection scans all its IDs. A token is chosen by the client, so one client picks which datagrams of other addresses the server hands to its
  connection instead of answering them or opening a connection for them.
- **Fixed in part** (the shell, per connection): a datagram that the table gives to a connection by its token, from an address that is none of that connection's paths', is now dropped from it and
  answered as one that names nobody (`theorem::shell_route`, `UnitsG::by_token`). That every address a life sent to is a path's (`amps::sent_held`) keeps `reset_heard` proved.
- **Fixed since** (the shell): an Initial, or a packet of an unsupported version, from another address that ends in such a token was neither taken up nor answered with Version Negotiation
  (`shell_route` made it `Drop`). It now goes on to those two rules (`quic::route::rfc_past_token`, `past_token`); `respond_g`
  `a_reset_token_of_another_address_takes_no_initial_and_no_unknown_version` failed with "no Version Negotiation" and passes. The proofs that asked `route_spec` whether a unit opens a connection now ask
  `shell_route`. Of the two units that are no datagram's but take one (`answers::lemma_lift_answered`), a starved one can now sit at a token route: it took an Initial, which is owed no answer.
- **Not fixed** (row reset-token-addr):
  - the table is still keyed by the token alone: of two connections given one token, one is found (`given_elsewhere`);
  - the check is by connection, not by connection ID: a token counts at every path of its connection, not only where its ID was sent;
  - `Connection::on_reset_candidate`, on a datagram that names the connection and does not open, still scans every used ID's token, whatever the address;
- **Escape**: the master statement has the same gap. `reset_ok` and `held_to` bind the address with `exists|to: Addr|`: they ask that the ID was sent to *some* address, not to the one the datagram came
  from. So the proof of the server's `Reset` acts held of the wrong behaviour. `quic::rfc_resets` states `reset_told` of the send log without an address too.
- **Class**: C6 (an `ensures` that restates the code), and a free witness (docs/rca/2026-12-23-free-witness-closes.md): the address was a bound variable where the history names it.
- **Catch**: none yet. The one that closes the class is `reset_ok` and `held_to` saying `ev_peer(h[at])`; it can be proved only once the server matches by address, and goes in with that fix.
- **Statement**: no clause of `master` refuses the history; row reset-token-addr says so.
- **Evidence**: `crates/shell/tests/respond_g.rs` `a_reset_token_counts_at_its_own_address_only` failed with "the other address's datagram was swallowed" (0 answers, 1 expected); it passes and is no
  longer ignored. It does not reach the four cases above.
- **Tests of what is not fixed** (`crates/shell/tests/respond_g.rs`, `#[ignore]`, both fail when run): `a_reset_token_counts_only_where_its_id_was_sent` (the first ID's token, from the second path,
  drains the connection) and `two_clients_with_one_token_are_each_reset_at_their_own_address` (the first client's reset is answered: the table gives the token to the other).
- **For the fix** (read off the code, not proved): the addresses need no record of the shell's own. A datagram of the connection's `out_log` names its path, and `theorem::path_of` never changes or
  drops a path's address, so a mark per peer ID of the paths it went out on (`cid::PeerEntry`'s last field, a `bool` now) says the addresses; `on_reset_candidate` then needs the datagram's path,
  from `pipeline::receive` and from the shell's token route.
