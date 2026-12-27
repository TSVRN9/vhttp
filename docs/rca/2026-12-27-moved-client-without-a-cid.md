# A client with no connection ID of its own could not move (C6)

**Defect.** RFC 9000 §9 and §9.3: the server validates a new address and sends there. A client whose Source Connection ID is zero-length (browsers choose that) which changes its
address and, at once, the server's connection ID it sends to, got a path with no destination ID: `assign_dcid` shared the active one only when the peer had used one CID of ours on
both paths, `fresh_dcid` found none (a zero-length peer may send no NEW_CONNECTION_ID), and `migrate` did nothing. No PATH_CHALLENGE, every datagram to the old address,
for ever. Fix: an empty DCID goes to each path the client is heard on (`assign_dcid`); §9.5's pair rule (`pair_ok`, `wf_dcids`, `wf_hist`'s `cid_joined`, `cid_grant_ok`) and its
statement `cid_reuse_ok` are of IDs with octets.

**How the theorem missed it.** `path_followed` excused a server that "could not go there" (`!reaches`: no DCID, or the path too small), and `shell::roads::shut` the same. The first
half of that excuse was meant for a peer that had given no spare ID; nothing said such a peer exists only when its IDs have octets. `cid_reuse_ok` in turn forbade the empty DCID at a
second address, so a server that obeyed the RFC could not have been proved.

**Class.** C6: an excuse wider than its reason (compare 2026-12-27-exception-wider-than-its-reason.md): a clause excused by the server's own state, not by what the peer did.

**Catch.** `path_followed` takes whether the peer's IDs are zero-length and then excuses only a too-small path (`lemma_path_followed_rejects`); `shell::roads::shut` likewise, and
`critic::roads::lemma_left_behind_rejects` refuses a run that stays away from such a client; `assign_dcid` and `after_one_rtt` ensure the DCID. `PeerCids::wf` says that a zero-length
peer's IDs are all empty. Test: `moved_client_without_a_cid` (crates/shell/tests/respond_g.rs) fails on the commit before the fix.

**Statement.** `conn_step_on_datagram` (through `conn_took_logged`'s `gate_moves`, `conn::lemma_last_followed`), `rx_followed` on the server's calls, and `roads::roads_told`.

**Other excuses of the class.** Each use of `reaches` was read: `path_followed`, `paths_stand` (now keeps the DCID too) and `roads::shut`. `p10a::no_fallback` excuses a close for a path
with no DCID, which a zero-length peer's validated path never lacks (it was heard there).
