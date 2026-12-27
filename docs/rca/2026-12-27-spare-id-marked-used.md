# An unused connection ID was marked used though no path took it (cl-paths, 2026-12-27)

- **Defect**: when the client's Retire Prior To retired the ID that `PeerCids::current` names, `fix_current` made the lowest active ID the current one and marked it used. Where the active path sent with another ID, still active, no path took the marked one, and `use_next` never
  gives a marked ID: it was lost until the client retired it. It takes IDs that arrive out of order (2, then 1, then a frame that retires 0). A client that then changed address could find the server without an ID for the new path, though it had given one: the server stayed
  behind, which RFC 9000 §9.5 excuses only in "an endpoint that exhausts available connection IDs".
- **Escape**: the contract said exactly that (`rpt_applied`: the current one is the lowest), and nothing tied "used" to a path. `hist_open` said that an ID a path was given is marked used; the converse was nobody's.
- **Class**: C8, an invariant with one direction missing.
- **Fix**: `cur_fixed`: the lowest of the used IDs left becomes the current one, and an unused one is marked only when none is. Then the active path's own ID is gone too, and `rewrite_active` gives it the marked one.
- **Catch**: a proof. `conn/hist.rs used_held`, in `wf_hist`: every active ID marked used was given to a path. `cid_hist::ids_home` in `conn_inv` says it of the view, for each ID that the client issued once: it is some path's now. A mark that no path takes no longer verifies.
- **Evidence**: tests/cid.rs `rpt_spends_no_unused_one`, which fails on the code before the fix.
