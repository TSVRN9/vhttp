# A closed connection gave up the client's first ID (cl-quicens2, 2026-12-24)

- **Defect**: `Connection::discard_b` asked for the route of the client's first connection ID to be removed whenever the Initial keys went, and a close drops them too. A connection that closed during the handshake, with
  its slot not yet freed, was no longer found by the ID its client still used. The next Initial of that client then opened a second connection with the same first ID, or got a Retry, while the first was there. RFC 9000 §5.2
  matches a packet to the connection its ID belongs to; §10.2.1 lets a closing endpoint answer with its close, which such a client did not get.
- **Escape**: the invariant `routed_inv` followed the code: it held the ID routed while the keys lived, and said nothing after. No ensures spoke of the first ID, so no caller could miss it, and `master::ids_apart`, which forbids it, was an open conjunct.
- **Class**: C6, a state that no statement covers.
- **Fix**: the ID goes when the first Handshake packet is processed (`record_packet`), as RFC 9001 §4.9.1 has it, and otherwise with the slot. `reset_inv` and `lemma_reset_routed` say that it is routed until then.
- **Catch**: `ids_apart` and `retry_first` are conjuncts of `accounts_proved`, ensures of `boot`, `turn`, `part` and `stop`: two living connections with one ID in use no longer verify, whatever ended their keys.
- **Evidence**: `critic/caused.rs`: `lemma_first_shared_rejects`, `lemma_retry_to_first_rejects`. Not shown: a run of the old code that does it; it was found by the proof that failed.
