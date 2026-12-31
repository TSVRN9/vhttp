# The statement asked for an ID that had moved on (cl-pathact2, 2026-12-31)

- **Defect**: in the statement, not in the server. `master::progress::counts_for` counted an ID against `x` if it had *ever* gone to an
  address joined to `x` directly. The server parts two paths that share an ID when the client takes another of ours on one
  (`Connection::part_paths`), and the ID goes on with the other; from there it may be shared again. Once it has gone past the neighbours
  of `x`, the server has none for `x`, and the statement said that one was left.
- **Run** (`crates/quic/tests/split_then_no_id.rs`): the client's one ID goes from A to B to C, each parted from the one before; D comes
  with the ID of ours that A used. The server sends nothing to D. `path_ok` refused its `Act::Path`.
- **Escape**: the ruling on item (D) asked "is it joined directly", and was checked on a run with no split. "Went there" was read of the
  whole life, while what the server may do goes by where the ID is now.
- **Class**: C6, a permission used as a duty (with docs/rca/2026-12-31-an-id-asked-for-over-a-chain.md).
- **Fix** (ruled on by the coordinator; it loosens the statement, in `counts_for` alone): of an ID that was sent, the address it went to
  *last* is `x` or one joined to `x` directly. RFC 9000 §9.5: "Similarly, an endpoint MUST NOT reuse a connection ID when sending to more
  than one destination address", but it "MAY continue to use the current connection ID" for packets from a new address with the same
  Destination Connection ID. An ID that has moved on is not the current one of the address that had it. What may be sent is unchanged.
- **Catch**: `critic::lawful::lemma_moves_past_went_on_rejects` accepts the case; `lemma_stays_behind_joined_rejects` refuses a server that
  claims to have none though the ID's last address is joined to `x`, and `lemma_stays_behind_unused_rejects` one with an unused ID.
