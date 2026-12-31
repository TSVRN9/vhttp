# A client's ID was counted used and never given to any path (fixed)

**Defect.** When the ID the server counts as current was retired, `PeerCids::fix_current` made the lowest one left current and
marked it used. Where the lowest one was an ID no path held (the client's NEW_CONNECTION_ID frames arrived out of order, and a
second path had taken a higher number), and the paths on retired IDs took other ones, the mark stayed and no path had it. Only the
active path and the path to revert to are given the current ID, so a new address got nothing: the server sent nothing there,
though the client had given an ID that was never on the wire (RFC 9000 §5.1.1, §9.5).

**Run.** `crates/quic/tests/current_id_wasted.rs`: the client gives 2, then 1 from a second path that holds 2, then 3 with Retire
Prior To 1, then moves to a third address. Before the fix the server sent no packet there.

**How it was missed.** The mark "used" was taken to say that a path has the ID. Found while proving that (row mm-path-act, step B):
it is false of `fix_current`.

**Fix.** `assign_bare` gives the current ID, if no unused one is left and no path holds it under another of the server's IDs, to the
path that has none (`current_dcid`), as `home_first` does for the path to revert to. No clause of the statement and no premise
changed.

**Class.** C6 (the statements excused any path without an ID where all were used, whoever held them).
