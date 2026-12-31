# A connection ID the client's own reuse allowed was declined, and the connection closed (C5)

**Defect.** RFC 9000 §10 lets an endpoint discard a connection only when it has no path it may send on. §9.5 bars sending one connection ID to two addresses, but where the
client used one of ours on both, it "MAY continue to use the current connection ID with the new remote address". When the client retired the active path's ID with no unused one
left, and the only ID left was held by a path joined to the active one that way, `rewrite_active` (crates/quic/src/conn/cids.rs) closed silently if that path was not validated.
`assign_bare` took such an ID for a path that had none; `rewrite_active`'s way for the active path did not.

**Fix.** `leave_active` tries `rebound_holder` before `give_up`, and takes the holder's ID unless it is retired (`take_rebound`, which `assign_bare` also uses).

**Escape.** The ways to an ID were written per caller. `assign_bare` has three (unused, taken back, joined), `rewrite_active` had its own shorter list, and `stranded`, which
states when the close is allowed, was written from that list. No statement compared it with `master::cid_for`, and the theorem's arm for this end excuses a moved client.

**Class.** C5: a close whose condition was read from the code, not from the RFC.

**Catch.**
- `crates/quic/tests/stranded.rs` `takes_the_id_of_a_path_the_client_linked`: `Closed` on the code before the fix.
- The class is closed only by `master::no_path` at every stranded state of a moved client, which is not proved: row cl-gonemoved-stranded. A test is the catch until then.

**Statement.** `master::gone_ok` through `no_path`; over a moved client it is still excused (row cl-gonemoved-stranded).
