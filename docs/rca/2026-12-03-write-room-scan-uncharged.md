# `Streams::write_b` does not charge `send_room`'s scan

Defect: `write` and `write_b` first call `send_room(id)`, which sums every entry's send reservation (Σ `reserved()`) by
walking the map: before scaffold QS-1 an index loop over the `Vec`, since QS-1 a walk by `em_first`/`em_next` (one
descent per entry). `send_room` takes no budget and returns no cost, so `write_b`'s bound (`2·d + 2·write_cap + 1`, now
plus the map's `c_find() + c_ins()`) leaves out O(n · log n) of work on an application-API entry point. Found by F-QS1
while it charged the map's lookups.

Escape: the scan sits in a fn with no cost carrier, and a budgeted fn that reaches an unticked loop still verifies when
its cost ensures are upper bounds; cost-charge reads only fns that return a `Ghost<nat>` or take the Budget. This is the
class of carryover `sc-budget-unticked` (a budgeted fn reaching an unticked loop or a budget-less callee), whose closing
obligation is ctmir's `cost_rel_mir`.

Class and catch: `sc-budget-unticked` (open, owner ctmir's `cost_rel_mir`, which sees the unticked loop reached from
`write_b`). Charging the scan as it stands would state an O(n) per-call cost, which rule 7 forbids; the fix is to keep
Σ reservations as an exec running sum in `Streams` (as `tx_held()` is in ghost), so `send_room` is O(1) plus one lookup.
That changes every entry mutation's proof of `wf_send_buf`, so it is not part of QS-1: F-QS1-report.md proposes it to the
coordinator as a follow-up.
