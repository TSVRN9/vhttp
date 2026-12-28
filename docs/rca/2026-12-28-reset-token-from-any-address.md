# A Stateless Reset token is matched from any address (row reset-token-addr, 2026-12-28)

Found by two audits reading the code; reproduced by a test.

- **Defect**: RFC 9000 §10.3.1 compares a datagram's last 16 bytes with the tokens "associated with the remote address on which the datagram was received". Ours compares them with every token of an ID in
  use: the route table is keyed by the token alone, and the connection scans all its IDs. A token is chosen by the client, so one client picks which datagrams of other addresses the server hands to its
  connection instead of answering them or opening a connection for them. **Not fixed yet.**
- **Escape**: the master statement has the same gap. `reset_ok` and `held_to` bind the address with `exists|to: Addr|`: they ask that the ID was sent to *some* address, not to the one the datagram came
  from. So the proof of the server's `Reset` acts held of the wrong behaviour. `quic::rfc_resets` states `reset_told` of the send log without an address too.
- **Class**: C6 (an `ensures` that restates the code), and a free witness (docs/rca/2026-12-23-free-witness-closes.md): the address was a bound variable where the history names it.
- **Catch**: none yet. The one that closes the class is `reset_ok` and `held_to` saying `ev_peer(h[at])`; it can be proved only once the server matches by address, and goes in with that fix.
- **Statement**: no clause of `master` refuses the history; row reset-token-addr says so.
- **Evidence**: `crates/shell/tests/respond_g.rs` `a_reset_token_counts_at_its_own_address_only` fails with "the other address's datagram was swallowed" (0 answers, 1 expected). It is `#[ignore]`d
  with the row's id until the fix.
