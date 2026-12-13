# A placeholder spec body made an interface guarantee vacuous, kept off main only by merge order (found 2026-12-09, CONN-IMPL)

- **Defect**:
  - `impl ConnApi for Connection` (crates/quic/src/conn/api_impl.rs) landed on phase-sc-connimpl (79b5fa93) with
    `closed spec fn mem_len(&self) -> nat { 0 }` while CONN-MEM wrote the real `Connection::mem_len`.
  - `ConnApi::wf` carries `self.mem_len() <= conn_mem_cap()` (rule 7's memory bound). With `mem_len` 0 that clause, and
    everything a caller derives from it, is true of every connection. The impl verifies and the guarantee says nothing.
  - Rule 8: an unfilled body is a stub, and verify.sh fails main while any stub exists. No gate saw this one. The only
    thing keeping it off main was the coordinator merging phase-sc-connmem before phase-sc-connimpl reached main.
- **Escape**:
  - Verus proves what a body ensures. A spec fn's body is the definition, so `0` is a valid definition, and every clause
    built on it holds trivially. Nothing in the proof distinguishes a placeholder from a real measure.
  - Rule 8 was stated for stubs, and nothing gave "stub" a shape a gate could find. The intent lived in a code comment
    and in the merge order.
  - Class C31 (a placeholder spec body that makes an interface guarantee vacuous, guarded only by process).
- **Class**: C31.
- **Catch** (two parts):
  - Verus side (the guarantee): the non-vacuity witnesses (`sat_ConnApi`, `sat_ConnApi_open`, sc_conn_view's
    `sat_cover`) show every relation has a model, but they cannot see that a measure is too small. The structural
    `mem_len` (CONN-MEM CMEM-R1: an exhaustive struct pattern over every field, so a new field fails to compile until it
    is measured) replaces the placeholder and is the real fix for this instance.
  - Gate side (the process gap): scripts/stub-gate.sh. Every deliberate placeholder body carries
    `// SC-STUB: <carryover id>` on the line before its fn, citing an open row of docs/carryovers.tsv. The gate fails on
    any marker when run by verify.sh (`--strict`) or when HEAD is main or main's tip. In quick.sh and cheapgates it
    lists the markers as a warning, since phase branches may carry them. A malformed marker fails in every mode: a line
    naming SC-STUB in any other form, an id that is not an open row, or no fn on the next line. gate-demos covers each
    case.
  - Limit, stated plainly: the gate sees marked placeholders only. An unmarked placeholder body is invisible to it; it is
    a text check, and it carries no guarantee (TRUSTED.md's script rows). Against an unmarked one the defence is the
    Verus side above, plus review. A structural catch (a spec fn whose body is a literal constant on a measure the
    interface bounds) would be a heuristic and is not attempted here.
- **Fix**: `mem_len` carries `// SC-STUB: sc-mem-parts-fields` until the `Merge phase-sc-connmem` commit replaces it
  with CONN-MEM's `Connection::mem_len`. verify.sh, quick.sh, cheapgates and gate-demos run the gate.
