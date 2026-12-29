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
- **Fixed since** (the shell, per connection and path): a token route is taken only where the connection says the token counts on a path with the datagram's address
  (`theorem::takes_token`, `ConnApi::takes_reset`, `UnitsG::taking_path`). Where the connection the table names does not take it, the first connection that does gets it
  (`theorem::token_owner`, `UnitsG::token_owner`); with none, the datagram goes on as one without a token, so it is answered. `holds_addr` no longer decides the route.
  abc21d8aa found that owner by asking every slot; the index below replaces the scan.
- **Not fixed** (row reset-token-addr):
  - the route table is still keyed by the token alone, and the owners' index is asked only where the table says `Reset`. The entry is the first owner's; when that owner goes, the token leaves the table although a second connection was given it
    too (its add failed), and that one's reset is then answered as nobody's. Takes a client that breaks §10.3.2's MUST NOT across two connections;
  - a datagram that names another connection's ID does not reach the token's owner (docs/rca/2026-12-28-reset-token-behind-another-connections-id.md);
  - `master::reset_ok` and `held_to` still say `exists|to|` (below).
- **Escape**: the master statement has the same gap. `reset_ok` and `held_to` bind the address with `exists|to: Addr|`: they ask that the ID was sent to *some* address, not to the one the datagram came
  from. So the proof of the server's `Reset` acts held of the wrong behaviour. `quic::rfc_resets` states `reset_told` of the send log without an address too.
- **Class**: C6 (an `ensures` that restates the code), and a free witness (docs/rca/2026-12-23-free-witness-closes.md): the address was a bound variable where the history names it.
- **Catch**: none yet. The one that closes the class is `reset_ok` and `held_to` saying `ev_peer(h[at])`; it can be proved only once the server matches by address, and goes in with that fix.
- **Statement**: no clause of `master` refuses the history; row reset-token-addr says so.
- **Evidence**: `crates/shell/tests/respond_g.rs` `a_reset_token_counts_at_its_own_address_only` failed with "the other address's datagram was swallowed" (0 answers, 1 expected); it passes and is no
  longer ignored. It does not reach the four cases above.
- **Evidence of step 2**: `respond_g` `a_reset_token_counts_only_where_its_id_was_sent` failed with "the connection was drained" before the change and passes.
- **Evidence of the per-connection match**: `respond_g` `a_token_from_another_path_is_answered_as_nobodys` and `two_clients_with_one_token_are_each_reset_at_their_own_address`
  were ignored and failing, and pass.
- **Test of what is not fixed**: `respond_g` `a_reset_behind_another_connections_id_is_heard` (`#[ignore]`). No test of the table entry that goes with its first owner.
- **For the fix**, left: the table keeping every owner (or re-adding the token when one goes); then `reset_ok` and `held_to` at `ev_peer` (from a drain:
  `quictls::resets::lemma_reset_heard_on` gives `rfc_resets::reset_told_on` of the path, so a logged datagram on it under the ID; `path_link::paths_told` gives its address).
  The receive path's drain (`lemma_receive_drained`) still says `v_reset_matches` of some path, and would need saying of its own.

## The second owner's scan is rejected and taken out (2026-12-29)

- **Defect**: `UnitsG::taker_slot` (abc21d8aa, since removed) asked every one of `MAX_CONNS` slots, for a datagram a client sends at will (a token of the table's, from an address its owner does not take it from).
  Rule 7 allows O(d + log n) per call, and a capacity is not log n. `units_g::costs::TAKER_SCAN` proved the bound of the scan, so no gate refused it.
- **Class**: a scan of all connections per datagram (rows bind-siphash, sc-cf-server-scan).
- **Fix asked**: an index keyed by (remote address, token) with the connection last, so every owner stays and the first one at the address is one O(log n) lookup. Until it is in, the second owner's case is open: `taker_slot`, `TAKER_SCAN`, `taker_of` and `first_taker` are gone.
- **What it takes** (read of the code, no code changed):
  - `takes_token` of a slot changes only with its peer IDs' tokens and path marks (`v_reset_matches_on` reads `peer_cids.entries()` alone) and its path addresses. A mark is gained in
    `Connection::mark_went` (a transmit, followed by `poll_slot`); an ID goes in a receive (followed by the tail's `tail_poll`); an address is set in `dgram.rs` (two places); the slot goes in
    `remove_conn`. A sync of the slot's entries at those points (at most `PEER_CID_CAP * MAX_PATHS` = 128 pairs, a constant number of O(log n) operations) needs no new `CidUpdate`.
  - `CidUpdate::AddToken` carries no path, and a later send on a second path registers nothing: the existing updates cannot feed the index.
  - Missing: a quic query for the tokens with their path marks (through h3s and quictls); a proved ordered set of (address, token, connection) with "first under (address, token)"
    (`byteq::avl` tries as in `quic::route::trie`, the address being 39 bytes, so its words need a keyed hash plus the stored key for exactness, or more levels); and the invariant
    "index == what the slots take" in `UnitsG::inv`, re-established by every unit that changes a slot.
  - The token-only table stays for `route_spec`'s `Reset`. Its entry still goes with its first owner: closing that needs `shell_route` to ask the index for every datagram past the ID rule
    whose tail the index holds, not only where `route_spec` says `Reset`.

## A tree of tries does not fit the memory clause (2026-12-29)

- **Built** (`docs/wip/reset-index.patch`, verified on seeds 0-4, not merged: nothing ships calls it, so `proof-callers`, `exec-callers` and the textgate pins refuse it):
  `token_marks` (quic, h3s, quictls: a connection's tokens with their path marks) and `quic::route::owners` (an exact set of nine-word keys on `byteq::avl`, capped, put, delete and the
  least last word under the other eight).
- **Obstacle**: the index holds up to `MAX_CONNS * MAX_PATHS * PEER_CID_CAP` = 13,056 entries of (address, token, connection): a mark is one path of one ID, and nothing proves fewer per
  connection. `cost::lemma_mem_sum` puts the tables under `mem_tables()` = 0xab0000, and `mem_shipped` says the whole server is at most 1,416,241,152 bytes. About 1,070,000 bytes of `mem_tables()`
  are spare (the 1 MiB for the timer index and the two rings holds under 3,000), which is 82 bytes an entry. The set on `owners` takes up to nine 64-byte nodes an entry (7.5 MB) and the record of
  what each slot put there 1.0 MB.
- **Ruling**: the memory clause is not raised. The index is to be a balanced tree in preallocated arrays, its nodes at fixed places (connection, path, ID), about 64 bytes each
  (0.84 MB), which fits `mem_shipped` as it stands. For want of it (8.6 MB is what the tries take) the second owner's case is open until it lands.

## The index, in preallocated arrays (2026-12-29, fixed)

- `quic::route::owners` is one AVL tree of nine-word keys (address, token, slot) in two buffers made at boot: 13,056 keys, 992,384 bytes, inside the 1 MiB that
  `lemma_mem_sum` already allows past the tables, so `mem_shipped` is unchanged.
- `units_g::owners::held_ok`, in `UnitsG::inv`: the set holds exactly the keys each slot's connection takes, and counts them (so it never passes its cap). `take_slot` takes
  the slot's keys out and `set_slot` puts them in (at most 8 entries on 16 paths each), so no unit has a sync of its own and the invariant has no hole.
- `UnitsG::token_owner` is one `first_under` and the found slot's path; `by_token` asks it where the table's connection does not take the token.
- The spec of the lookup is `theorem::token_owner(s, d, from)`, the signature of errors5's `told_token::token_owner`.
