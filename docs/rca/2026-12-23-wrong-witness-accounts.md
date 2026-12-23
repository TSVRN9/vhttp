# Four wrong accounts met the statement (cl-exact, 2026-12-23)

- **Defect**: `accounted` (crates/shell/src/outs.rs) said that some list of lives accounts for the history, and described that list by facts. Four reviews in one day
  each found a list that is not what happened and meets every fact: datagrams sent with no packets in them, received packets left out, clock reads repeated
  out of order, and a recovery history tied to no connection. The server was right each time; the statement did not say so.
- **Escape**: each fact was of the form "every entry is right", which an empty or shortened list meets, or "there is such a history", which one made up meets. The proof builds the right list, so
  it went through whatever the statement left out. Each find was closed by one more fact, and nothing asked whether the facts together leave one list.
- **Class**: C6, an `ensures` that says less than it seems to; the shape is a witness described and not defined.
- **Fix**: the lives are the value of a spec fn of the run (`lives_are`, shell/exact.rs), and so are their recovery histories (`recovered`, shell/recovered.rs). `lemma_one_account`: a run has one list of
  lives. The earlier facts stay beside it.
- **Catch**: `critic/exact.rs`: from `accounted_by` of one list, any other is refused, with a lemma for each way to alter one (dropped, doubled, moved, changed, invented) and each ghost.
  Because an equality with a short list would be the same hole again, a second group reads the step fn: each kind of unit that acts must leave its act at its place (`out`, `ids` and `chals` are not read back). A new kind of act needs a line in both.
- **Evidence**: the four accounts are instances: `lemma_act_changed_rejects` (empty packets), `lemma_heard_missing_rejects` (left out), `lemma_act_moved_rejects` and `lemma_act_invented_rejects` (clock
  reads), `lemma_own_history_rejects` (the history).
- **Left**: `cl-exact`, `mm-rec-acts` (docs/carryovers.tsv).
