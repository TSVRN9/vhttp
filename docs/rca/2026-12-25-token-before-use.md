# A Stateless Reset for a connection ID the server never sent with ended the connection (mm-client-reset, cl-r9, 2026-12-25)

Found by reading `reset_ok` against the code (docs/areas/cl-recov2.md, D5), since the server's own lives had no `Reset` act to try it on.

- **Defect**: RFC 9000 §10.3.1 forbids to look for the reset token of a connection ID that the endpoint has not used, or that is retired. quic counted an ID of the client's as used once a path held it. An ID given to a path
  to which nothing went yet has its token looked for: a datagram that ends in it closed the connection. The client alone knows the token, so only the client could do it, to itself. The same early count put the token into
  the route table, so a datagram for no connection that ended in it got neither its Stateless Reset nor its connection.
- **Escape**
  1. The quic field was named for what the RFC says ("used") and defined as what the code had ("a path holds it"). The `ensures` repeated the code's notion, so it held.
  2. The master theorem's `reset_ok` had the RFC's notion, and was true of the server's own lives for want of any `Reset` act: `exact` wrote none, and no clause asked where it was. A clause over the acts of a kind that is
     never written says nothing.
- **Class**: C6 (an `ensures` that restates the code), and a clause that is true for want of its subject.
- **Fix**
  - quic: an entry of the client's IDs is marked when a datagram goes out under it (`cid.rs` `mark_sent`, the last call of a send); `on_reset_candidate` and the route table's tokens take marked entries only.
  - shell: a mark changes what the table must hold, so `transmit` ends with one poll of the CID updates (`slot_poll.rs`); without it, a reset that comes right after the first datagram under an ID would have found no connection.
- **Catch**
  - `quic::rfc_resets::used_sent`, in `conn_inv`: a marked ID was the Destination Connection ID of a datagram in the send log. The mark can no longer mean anything else.
  - `quic::rfc_resets::reset_told`: a token looked for came in a NEW_CONNECTION_ID frame received, for an ID sent with, that neither side retired: all of it over the logs.
  - `quictls::resets`: an open connection drains for the peer's close or for such a token, and for nothing else.
  - shell `client_reset.rs`, a conjunct of `accounts_proved`: the server's own lives have the `Reset` acts, and `this_turns` and `reset_ok` hold of each. That there is one wherever a connection drains with no close is in `exact::said_acts`,
    which makes the lives.
- **Evidence**: `quic::rfc_resets`: `lemma_unused_rejects`, `lemma_retired_rejects`; `quictls::resets::lemma_untold_rejects`, `shell::critic::client_reset`: `lemma_no_reset_rejects`, `lemma_unused_id_rejects` (a life ended by the token of an ID nothing was sent to: the old code's),
  `lemma_two_reset_rejects`.
- **Left**: rows `cl-reset-corners` (what gets no act) and `e4-end-wide` (two reasons for an end say too little; `e4-token-table` is closed).
