# The statement kept a connection for the ID of a path that carries nothing (cl-pathact2, 2026-12-31)

- **Defect**: in the statement, not in the server. `master::progress::no_path` excused a validated address only if it was `given_up` or
  no ID counted for it. An address found to carry no 1200 bytes (`too_small`) that the client used again is not `given_up`, and the ID
  that went there last counts for it, so the state could not be dropped, though nothing but a probe may go there.
- **Run** (`crates/quic/tests/stranded.rs` `an_id_held_by_a_path_that_failed_its_mtu_check_is_no_path`, run for the server's side; the
  statement's side by reading): path 1 fails its check in 1200 bytes, the client is there again and goes back, then path 0's ID is
  retired. The server drops the connection without a word.
- **Escape**: `too_small` went into what may be sent (`room_on`, `probe` duties) and `unusable`, not into the one other place that asks
  whether an address can be sent to.
- **Class**: C6, a permission used as a duty.
- **Fix** (ruled on by the coordinator; it loosens the statement, in `no_path` alone): `no_path` also excuses a `too_small` address.
  RFC 9000 §14.2: the endpoint "MUST immediately cease sending QUIC packets, except for those in PMTU probes or those containing
  CONNECTION_CLOSE frames, on the affected path"; §9.5: the ID that went there is not to be used to another.
- **Catch**: `critic::clauses::lemma_gone_small_path_rejects` accepts the drop; `lemma_gone_behind_id_rejects` still refuses it where the
  address is neither given up nor too small.
