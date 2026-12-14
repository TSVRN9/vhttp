# `Streams::write_b` does not charge `send_room`'s scan

Defect: `write` and `write_b` first call `send_room(id)`, which summed every entry's send reservation (Σ `reserved()`)
by walking all entries: before scaffold QS-1 an index loop over the `Vec`, during QS-1 a walk by `em_first`/`em_next`.
`send_room` took no budget and returned no cost, so `write_b`'s bound (`2·d + 2·write_cap + 1`) left out O(n) (then
O(n · log n)) of work on an application-API entry point. Found by F-QS1 while charging the map's lookups.

Escape: the scan sat in a fn with no cost carrier, and a budgeted fn that reaches an unticked loop still verifies when its
cost ensures are upper bounds; cost-charge reads only fns that return a `Ghost<nat>` or take the Budget. Class: carryover
`sc-budget-unticked` (a budgeted fn reaching an unticked loop or a budget-less callee).

Fix (F-QS1 follow-up, coordinator 2026-12-03): the map keeps Σ reservations in exec (`EntryMap::held`), updated by every
swap, insert and removal (each knows the entry it takes out and the one it puts in, `ent_res`, O(1)); `EntryMap::wf`
proves `held == sum(entries, 9)` (= `Streams::tx_held`), so `send_room` is O(1) plus one lookup and read
(`send_room_b`, `c_find() + c_swap()`), and `write_b` charges it. The map's `wf` also carries each sending part's `wf`
and capacity (`ent_ok`), which `ent_res` and the overflow bound (`lemma_sum9`, `lemma_res_max`) need.

Catch: the sum is now a proof obligation, not a scan: a mutation that changed a reservation without updating `held`
fails `EntryMap::wf`, and no loop remains in `send_room` for the class to hide in. The class in general stays with
`sc-budget-unticked` (ctmir's `cost_rel_mir`).
