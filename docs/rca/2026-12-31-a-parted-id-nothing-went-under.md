# A path parted from a shared ID marked it as sent under (cl-pathact3, 2026-12-31)

- **Defect**: the server closed a connection silently though it held an ID of the client's that no datagram had gone under.
  Two paths that only probed, under one ID of ours, held one ID of the client's. One then probed under another ID of ours, so
  `part_paths` took the client's ID from one of them (`drop_dcid`), and `leave_lone` marked the other as if something had gone under
  it. The take-back (`lone_holder`) then passed it over, and when the client retired the active path's ID the server saw nothing to
  send with (RFC 9000 §10: state is dropped only without a path to send on; §9.5 forbids reuse of an ID *sent* to another address).
- **Run**: `crates/quic/tests/stranded.rs` `takes_back_an_id_that_a_parted_path_left_unused` (`Closed` before the fix).
- **Escape**: `leave_lone` cleared `lone` on the holders for "`q` may have sent under it", also where `q` was `lone` and so had not.
- **Class**: C5, a close whose condition was read from the code, not from the RFC (as
  docs/rca/2026-12-31-a-shared-unsent-id-counted-as-used.md, which named this under-approximation and left it).
- **Fix**: where the leaving path and every other holder are `lone`, and one holder was heard with what each other one was
  (`Paths::lone_center`), the leaving path forgets the ID as if it never had it (`unshare_dcid`) and the others stay `lone`.
  `hist_open` gives that no other path was ever given it, and the one holder keeps the rest joined by the client's reuse (`cid_joined`).
  The first fix took two holders only; `takes_back_an_id_that_two_parted_paths_left_unused` closed with three.
- **Class closure.** A path leaves a live ID by `drop_dcid` alone: with a temporary `requires` that the leaving path has no ID or a
  retired one, on `use_current`, `join_dcid`, `ready_join`, `share_dcid` and `take_rebound`, every call verified (`use_current`
  then at rlimit 40, so the clause is not kept). Not closed: holders joined only in a chain, with no one heard with what all the
  others were, are still marked. No run of that is known. Row cl-gonemoved-stranded.
