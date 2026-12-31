# An ID that nothing was sent under counted as used once two paths shared it

**Defect.** RFC 9000 §10 lets an endpoint discard a connection only when it has no validated path it can send on, and §9.5 forbids
sending one ID to two addresses, not holding it for two. Two paths that are not active can hold one ID under which nothing went
(probing-only datagrams on both under one ID of ours; the second takes the first's ID by the peer's reuse). `share_dcid`,
`take_rebound` and `use_current` (crates/quic/src/conn/cids.rs) cleared `lone` on every holder, so the ID could not be taken back,
and when the client retired the active path's ID the connection closed without a word with that ID unsent.

**Fix.** A share sends nothing, so the sharer of a `lone` path's ID is `lone` too (`join_dcid`). A path that leaves a live ID clears
`lone` on those still holding it, for it may have sent under it (`leave_lone`). `hist_open` says that a live ID of a `lone` path is
still with every path that was ever given it, so where every holder is `lone` nothing went under it anywhere, and the take-back
forgets it from all of them (`take_held_back`).

**Escape.** `lone` was defined as "fresh and unshared", a condition that was easy to prove, though its use (the take-back) needs
"nothing was sent under it". The stand-in was not written beside the field with the histories that it loses.

**Class.** C5: a close whose condition was read from the code, not from the RFC.

**Catch.** `crates/quic/tests/stranded.rs` `takes_back_an_id_that_two_paths_share_unused` (`Closed` before the fix).

**Class closure.** Not closed by proof yet: `lone` still under-approximates "unsent" (a path that leaves an ID clears it on the others
even if it sent nothing). The class is closed by `master::no_path` at every stranded state of a moved client, row cl-gonemoved-stranded.

**Statement.** `master::gone_ok` through `no_path`.
