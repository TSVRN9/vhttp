# `Connection::stream_write_b` does not charge its own room lookup and flush

Defect: `stream_write_b` (scaffold FD-7 lane conn, L-QC) called `Streams::send_room(id)` before `Streams::write_b`,
and `Streams::flush(id)` after a whole write. Neither callee takes the Budget or returns a cost. Both read the stream
map: before QS-1 by a linear scan of the entries, after QS-1 by a lookup and two swaps (`find`, `em_swap`). So the
twin's bound `2·d + 2·write_cap + 1` left out O(n), later O(log n), work on an application-API entry point. Found in
L-QC2 while adapting the twin to F-QS1's raised `write_b` cost.

Escape: the P1 rule in cost-charge (a budgeted fn calls no unbudgeted cost fn) matches only callees that return a
`Ghost<nat>`. `send_room` and `flush` return none, so the gate saw no cost call. Verus checked the twin's bound only
against its own ticks, and an upper-bound ensures still verifies when work goes unticked. This is the same escape as
docs/rca/2026-12-03-write-room-scan-uncharged.md, one level up. Class: carryover `sc-budget-unticked` (a budgeted fn
reaching a budget-less callee).

Fix (L-QC2): `stream_write_b` calls `send_room_b` and a new `Streams::flush_b` (`find_b` and two `em_swap_b`, at
most `c_find() + 2·c_swap()`). Its bound gains `c_wmap() = 4·c_find() + 4·c_swap() + c_ins()`, which is the map work
of the room lookup, `write_b` and the flush.

Catch: cost-charge's budgeted-fn rule is widened. A budgeted fn may not call any fn `NAME` that has a budgeted
`NAME_b` twin in a checked file, whether or not `NAME` returns a cost. Name collisions with another type's fn that has
no twin (`SendStream::flush` in `crypto_write_body_b`) are keyed in `TWIN_OTHER`. An entry that matches no call fails,
and so does one whose target is missing or has a `_b` twin of its own. Run against the unfixed `stream_write_b`, the
rule reports both calls. It is a sanity check, as the P1 rule is. The class in general stays with
`sc-budget-unticked` (ctmir's `cost_rel_mir`), and a budget-less callee with no twin is still not seen.

Class: C15 (cost not in a contract), sub-class `sc-budget-unticked`.

Evidence: here is `scripts/cost-charge.sh .` run on the tree with the two calls put back
(`s.send_room(id)`, `s.flush(id)` in `stream_write_b`):

    crates/quic/src/conn/app.rs:247: Connection::stream_write_b takes the Budget but calls send_room, which has a budgeted twin: call send_room_b (its work goes unticked)
    crates/quic/src/conn/app.rs:272: Connection::stream_write_b takes the Budget but calls flush, which has a budgeted twin: call flush_b (its work goes unticked)
