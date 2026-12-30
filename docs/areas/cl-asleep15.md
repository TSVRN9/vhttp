# cl-asleep15: `lives_asleep_rest`, after cl-asleep12

Branch `phase-cl-asleep15`, from `phase-srv-int` (d511cb6ca) with `phase-cl-asleep12` (074611067) merged.

## Done

**No `Wake` of a Closed connection is asked.** No server change and no statement change. A Closed connection's teardown is work
(`units::work_due`), so `units_inv` has its slot on the backlog ring at every view, and `moves::keeps` takes `Wake` of a Closed
queued slot. `uses_rest::lemma_closed_queued` says it, `lemma_in_hand` uses it beside `lemma_owed_in_hand`.

A trap met on the way: a lemma that `ensures forall|x| keeps(v, c, Duty::Wake(x))` sent its caller over the cap, because the
goal `keeps(v, c, d)` never matches the trigger. Say it of `d` with `d is Wake` required.

## Checked

`shell/uses_rest` and `shell/assembly` on seeds 0-4, `shell/critic::premises` on seed 0 (`scripts/quick.sh`); `cargo test -p shell`;
`textgate`, `proof-callers`, `conflict-markers`, `stub-gate`, `clean-tree`. `comment-gate` fails on `uses_held.rs` and `carryovers`
on the roadmap's cl-rulings row, neither touched here. No crate was run whole.
