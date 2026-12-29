# A client that moved with an ID it had used before was not followed (C6)

**Defect.** RFC 9000 §9.3, §9.5: the server follows the client to a new address if it has a connection ID to send there with, and may reuse one where the client used one
ID of ours from both addresses. `assign_dcid` asked that of the active path alone: else an unused ID, else none. A client that used our ID `b` at address y, then moved to w
with our ID `a` (the server's last spare going to w or already at y), and then came from a new address x with `b`, got no DCID at x. y's was there to share. Nothing was
sent to x, the connection stayed at w, which the client had left, until the client gave another ID or timed out. Reproduced by `crates/quic/tests/shared_id.rs`
(`the_id_of_the_other_path_goes_to_the_new_address`), which fails on the commit before the fix.

**Fix.** `assign_dcid`: after the active path's ID and an unused one, the DCID of any path on which the client last used the ID of ours that it used on this one
(`Connection::rebound_holder`). §9.5's pair rule (`pair_ok`) and the chain of `cid_reuse_ok` hold as they are.

**How the theorem missed it.** `path_followed` excuses a server that "could not go there" (`!reaches`: the path has no DCID, or is too small): the server's own state, not
what the peer did (compare 2026-12-27-moved-client-without-a-cid.md, the same excuse for another reason). `master::path_ok` does ask for the ground (`no_id_for`, over
`cid_for`), and refuses this run, but no run was proved to meet it (row mm-path-act), so it caught nothing.

**Class.** C6: an excuse wider than its reason.

**Catch.** `assign_dcid` and `after_one_rtt` ensure `conn_paths::none_to_share` of a path left without a DCID: no other path that has one saw the same ID of ours from
the client. `lemma_none_to_share_rejects` refutes it of the table above.

**Left.** The class is not closed. The server keeps the last ID of ours seen on each path; `cid_for` reads all of them ever. Row mm-path-act says which runs that leaves.
