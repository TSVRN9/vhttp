# The connection closed though the client's reuse let another validated address have an ID (C5)

**Defect.** RFC 9000 §10 lets an endpoint discard a connection only when it has no validated path it can send on. When the client retired the active path's ID with no unused one
left, `rewrite_active` (crates/quic/src/conn/cids.rs) moved to another validated path only if that path already held a good ID (`other_home`). A validated path whose ID had been
retired with the active one's, but on which the client had used an ID of ours that it also used on a path still holding one, could be given that ID (§9.5 MAY), and was not.
`rebound_holder` also returned one linked holder whether its ID was retired or not, so a second linked holder with a good ID was missed.

**Fix.** `give_up` calls `join_home` before it closes: the active path, else another validated one, takes the ID of a linked path whose ID is not retired, and the connection
goes on there. `rewrite_active`'s ensures now say the path moved to was validated and is one it may send on afterwards (it may have had no ID before).

**Escape.** The same as docs/rca/2026-12-31-linked-id-not-taken.md: the ways to an ID were written per caller, and `stranded` (no other path is home already) was taken for "no path
can be".

**Class.** C5: a close whose condition was read from the code, not from the RFC.

**Catch.** `crates/quic/tests/stranded.rs` `gives_the_linked_id_to_another_validated_path` (`Closed` before the fix). The class is closed by `master::no_path` at every stranded
state of a moved client (row cl-gonemoved-stranded).

**Statement.** `master::gone_ok` through `no_path`.
