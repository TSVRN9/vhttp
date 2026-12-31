# The statement does not let a failed validation revert past a path with no ID (fixed)

**Gap.** RFC 9000 §9.3.2 has a server revert to the last validated address when validating a new one fails, and §9.5 forbids sending there with
no connection ID. `quic`'s `home_of` then goes back to an older validated path that has one (`Paths::last_homed`,
docs/rca/2026-12-28-validated-path-robbed.md). `master::current_path` takes a failed path to `last_valid`, which asks nothing of IDs, and the
only act that says the connection went elsewhere, `Act::Path`, is allowed only right after an opened packet (`path_ok`: `a.last() is Opened`).
So in such a run the server's later non-probing datagrams go to an address that is not `current_path`, which `sent_allowed` refuses:
`acts_allowed` cannot be proved of it.

**Run.** `crates/quic/tests/validated_keeps_id.rs`, `an_older_validated_path_with_an_id_is_gone_back_to`: paths 0 (the handshake's) and 1 are
validated, 1 last, and 1 has no ID; the client is heard from a third address; that validation times out; the server goes on on path 0.
`last_valid` is path 1's address (`validated_by` at the PATH_RESPONSE; the packet that brought it is a probe, so no `heard_at` there).
Found by reading, proving the road step of a timer. No proof that the clause rejects it, and no run of the shell, was made.

**How it was missed.** The fix of 2026-12-28 changed `quic`'s clauses (`timed_out`, `rx_followed`) to let the server go past a path with no ID;
`master.rs` was not read for the same case.

**Class.** C6 the other way round: a clause of the statement narrower than what the server rightly does.

**Fix** (the coordinator's ruling: the server is right, the statement narrower than it). `path_ok` has a second arm,
`master::reverts_past`: once a validation has failed, an `Act::Path` may go to the newest validated address that there is an ID for, when the
last validated one has none (RFC 9000 §9.5, §9.3.2). `current_path` and `last_valid` are unchanged. `woven::strayed` puts that act in the
unit of the timer that moved the server so. Closing instead would fail `gone_ok`: an older validated address with an ID is a path.

**Caught by** `critic::lawful`: `lemma_reverts_past_an_id_rejects`, `lemma_reverts_to_unvalidated_rejects`,
`lemma_reverts_to_older_rejects`, `lemma_reverts_to_failed_rejects`. Still to prove: that the act the writer puts there is allowed (the road
step of a failing timer, `road_view`); until then only the reading above says so.
