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
- **Fixed since** (step 2: the match, by path): `PeerCids::matches_reset` and `on_reset_candidate` take the datagram's path (`cid::reset_match_on`, the path's slot of `PeerEntry`'s mark), and so
  does `on_reset_candidate`'s step on a datagram that names the connection (`pipeline::receive`). The clauses that say a matching token drains are said of that path
  (`api_spec::conn_step::conn_reset_at`, `quictls::api::qs_reset_at`, `theorem::reset_on_path`); the two "any match drains" ensures of `conn_step_on_reset_candidate` are not true of the server any
  more and are replaced by the same two over `v_reset_matches_on`, plus "no match, no change of phase" and "an open connection that stops being open drains". That a datagram sent to an address marked
  that path's slot is proved (`path_link::lemma_slot_paths`, `rfc_resets::lemma_told_matches_on`, `reset_out::held_at`).
- **The slot outlives its address**: a mark names the path's slot (`p % 16`), so an address that took an evicted path's slot would have had the old one's tokens. No shipped code evicts a path; the
  eviction's spec (`api_spec::evict`) now clears the slot's mark (`PeerCids::unmark_slot`; `quic` test `unmarked_slot_forgets_its_tokens`).
- **Not fixed** (row reset-token-addr):
  - the table is still keyed by the token alone: of two connections given one token, one is found (`given_elsewhere`);
  - the table still takes a token datagram from any path of its connection. The connection drains only if the token is looked for on that path, but the datagram is then left unanswered, where one of
    nobody's would get a Stateless Reset (`respond_g` `a_token_from_another_path_is_answered_as_nobodys`, ignored);
  - a datagram that names another connection's ID does not reach the token's owner (docs/rca/2026-12-28-reset-token-behind-another-connections-id.md);
- **Escape**: the master statement has the same gap. `reset_ok` and `held_to` bind the address with `exists|to: Addr|`: they ask that the ID was sent to *some* address, not to the one the datagram came
  from. So the proof of the server's `Reset` acts held of the wrong behaviour. `quic::rfc_resets` states `reset_told` of the send log without an address too.
- **Class**: C6 (an `ensures` that restates the code), and a free witness (docs/rca/2026-12-23-free-witness-closes.md): the address was a bound variable where the history names it.
- **Catch**: none yet. The one that closes the class is `reset_ok` and `held_to` saying `ev_peer(h[at])`; it can be proved only once the server matches by address, and goes in with that fix.
- **Statement**: no clause of `master` refuses the history; row reset-token-addr says so.
- **Evidence**: `crates/shell/tests/respond_g.rs` `a_reset_token_counts_at_its_own_address_only` failed with "the other address's datagram was swallowed" (0 answers, 1 expected); it passes and is no
  longer ignored. It does not reach the four cases above.
- **Evidence of step 2**: `respond_g` `a_reset_token_counts_only_where_its_id_was_sent` failed with "the connection was drained" before the change and passes.
- **Tests of what is not fixed** (`crates/shell/tests/respond_g.rs`, `#[ignore]`): `a_token_from_another_path_is_answered_as_nobodys`, `two_clients_with_one_token_are_each_reset_at_their_own_address`
  (the first client's reset is answered: the table gives the token to the other) and `a_reset_behind_another_connections_id_is_heard`.
- **For the fix**, left: the table by (address, token), or the shell asking the connection whether the token counts on the datagram's path before it takes the token route; then `reset_ok` and `held_to`
  at `ev_peer` (from a drain: `quictls::resets::lemma_reset_heard_on` gives `rfc_resets::reset_told_on` of the path, so a logged datagram on it under the ID; `path_link::paths_told` gives its address).
  The receive path's drain (`lemma_receive_drained`) still says `v_reset_matches` of some path, and would need saying of its own.
