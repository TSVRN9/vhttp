# The statement asked for an ID that RFC 9000 §9.5 does not let the server use (cl-pathact, 2026-12-31)

- **Defect**: in the statement, not in the server. `master::progress::set_aside`, the ground on which an address has no connection ID left for
  it (`no_id_for`), counted every ID that `cid_for` allows there, over any chain of addresses joined by a shared ID of ours (`same_id`).
- **Run** (`crates/quic/tests/shared_id_two_hops.rs`): D shares an ID of ours with C alone, C has none of the client's IDs, and C shares
  another with A and B, which have both. The server sends nothing to D; the statement said that IDs were left for it.
- **Escape**: `same_id` was made for what may be sent, where a chain is right (an ID kept at one step is the current one at the next), and
  was read again for what must be sent.
- **Class**: C6, a permission used as a duty.
- **Fix** (ruled on by the coordinator; it loosens the statement): an ID counts against an address only if it is unused, went there, is empty,
  was given twice, or went to an address joined to it directly (`counts_for`). RFC 9000 §9.5: "Similarly, an endpoint MUST NOT reuse a
  connection ID when sending to more than one destination address", but for packets from the new address "with the same Destination
  Connection ID field value".
- **Catch**: `critic::lawful::lemma_moves_past_unjoined_rejects` accepts the case; `lemma_stays_behind_joined_rejects` and
  `lemma_stays_behind_unused_rejects` refuse a server that claims to have none with a directly joined holder, or with one unused.
- **Second reader** (cl-gonemoved, same day): `no_path`, the ground for dropping a state, asked the same `cid_for` alone, so a server with only
  such IDs left was asked to keep a connection it has no ID to send with. Fixed in the same word (ruled by the coordinator; it loosens the
  statement). Catch: `critic::clauses::lemma_gone_unjoined_rejects` accepts it, `lemma_gone_behind_id_rejects` refuses the near case. Class
  also: a new word for "no ID" is grepped in every reader of `cid_for`.
