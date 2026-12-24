# Clauses on closes that left a witness free (C6)

Found in the review of phase-cl-closejoin, before it landed.

- **Defect**: three statements of `closes_ok` said less than their comments.
  1. `accept_error_ok(d, path, q)` was `exists|k, c0, c1| error_stops(..)` with `k`, `c0` and `c1` tied to nothing. With no keys no packet opens
     and there is no error, so it held of every datagram and connection.
  2. `packet_runs` fixed only `rxq_of` (what frames are judged by) of the state after a packet. What the next packet of the datagram is
     *taken* by (the gate) was free, so a coalesced packet with a violation could be dropped without a reason and without an entry in the log.
  3. `only_close_sent` spoke of connections that had ended before the transmit unit. A close made inside the unit (AEAD limits) was
     stated for the next unit only.
- **Escape**: each clause follows from a stronger one beside it (`accepted_ok`, `conn_step_on_datagram`'s other clauses, `lemma_close_dgram`), so the
  proofs passed and nothing failed for want of it. No check asks whether an existential's witness is bound.
- **Class**: C6, a statement satisfied by more than it says.
- **Catch**: the statements. 1 is bound through `accept_mid_kp` and `accept_mid`, with the parameters the server gave (`accepted_error_ended`); 2 has
  `gate_follows`; 3 has `sends_close` over every state of the unit's chain. The class itself has no mechanical catch: a review reads each
  `exists` of a new conjunct of `server_ok_run` for a witness that no step names.
- **Evidence**: 1 no longer holds without the accepting step; 2 and 3 are ensures of `ConnApi::on_datagram` and of `Server::turn`.
