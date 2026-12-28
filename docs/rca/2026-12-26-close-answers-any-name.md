# The statement refused a close that answers a datagram to an ID not told yet (C12)

- **Defect**: `master::heard_since` let a close go again only after a datagram whose Destination Connection ID the client may use (`names`). RFC 9000
  §10.2.1 lets it answer any packet "that it attributes to the connection", and our server attributes one by any ID it drew for the connection, also
  one whose NEW_CONNECTION_ID has not gone out. A client that hits such an ID by chance broke the clause for a lawful server.
- **Escape**: `amp_ok` had the same fault and was corrected to `came_for` (docs/rca/2026-12-24-amp-count-refused.md); the search for its class did not reach this clause, which no lemma derived for a life.
- **Class**: C12: a clause that refuses a lawful server.
- **Fix**: `heard_since` reads `came_for`, as `amp_ok` does.
- **Catch**: a proof. `heard_again.rs` has `closes_kept` of every life, in `accounts_woven`: quic says of each call that a closing connection comes to owe
  a close only by bytes on a path it has (`conn_owed_kept` in `conn_fed`), and of each poll that it sends a close only if owed, and pays it (`close_polled`).
- **Evidence**: `critic::drops::lemma_closes_unlimited_rejects` and `lemma_close_again_rejects`: a close said again with no datagram since is refused.
- **Hardening found with it**: `Lifecycle::on_recv_closing` made a close owed for a datagram of length 0 too, which is how a datagram kept is read
  again. No run reached it (`refeed_stash` runs on an open connection), and the code no longer allows it.
