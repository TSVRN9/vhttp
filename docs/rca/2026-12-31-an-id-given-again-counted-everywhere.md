# The statement kept a connection for an ID given twice (cl-pathact3, 2026-12-31)

- **Defect**: in the statement, not in the server. `master::progress::no_path` asked, of every ID that may go to a validated address,
  `counts_for`, and an ID given under two numbers counts for every address (`twice_given`). The server does not notice a second number
  given after the first was retired, takes the ID for a path, and then may not send it to another address (RFC 9000 §9.5). When the
  other IDs are retired it drops the connection, which the statement refused.
- **Run** (`crates/quic/tests/stranded.rs` `an_id_given_again_under_a_second_number_is_no_path_elsewhere`, run for the server's side;
  the statement's side by `critic::clauses::lemma_gone_given_again_rejects`).
- **Escape**: the `twice_given` arm of `counts_for` was written to let a server use such an ID anywhere, and `no_path` read the same
  predicate as a duty.
- **Class**: C6, a permission used as a duty.
- **Fix** (the task's ruling; it loosens the statement, in `no_path` alone): `given_again`, an ID given twice whose last datagram went
  to an address that is neither `x` nor joined to it, does not count. RFC 9000 §19.15 lets the repeat be a connection error.
- **Catch**: `critic::clauses::lemma_gone_given_again_rejects` accepts the drop; `lemma_gone_given_twice_here_rejects` still refuses it
  where the ID went nowhere, or to `x` last.
