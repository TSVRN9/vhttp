# The amplification clause counted less than the connection may (cl-recov2, 2026-12-24)

- **Defect**: fixed; in the statement, not in the server. `master::bytes_from`, the count behind clause B6, took a datagram for the connection's only if its Destination Connection ID was one the client might use when the
  clock was last read (`names`). Left out were a datagram to an ID the client had retired, one to an ID given in this turn or never told, and one to the client's first ID after the Handshake packet that ended the connection.
  The connection counts all of them, and RFC 9000 §8.1 asks for that: all payload bytes in datagrams uniquely attributed to a single connection. So the clause refused a lawful server that sent up to three times as much.
- **Escape**: the clause stood in `accounts` only, and no lemma had it of the server's own lives. Its critic lemmas refuse bad histories; none accepts a good one with such a datagram.
- **Class**: C12 SEMANTICS UNFAITHFUL/UNEXERCISED: one count served two clauses that must err on opposite sides, the limit and the excuse for silence.
- **Fix**: `master/limits.rs`: the limit counts `bytes_for`, every datagram that began the connection or that names an ID drawn for it, or the client's first ID until the connection goes on from a Handshake packet
  (`attributed`). An excuse for silence (`shut_in`, `roomy`) goes on reading `bytes_from`: a count too large there would say that the server can send when it cannot.
- **Catch**: `amp_kept` is a conjunct of `accounts_proved`, ensured of the server's own lives: a count that the connection does not keep no longer verifies. `critic/amp.rs` refuses a datagram past three times the count, and one to
  an address that sent this connection nothing, whatever it sent to others.
- **Evidence**: the old clause failed to prove at exactly these datagrams; the new one verifies (`attributed.rs`, `amps.rs`). No run of the server was made to show it.
