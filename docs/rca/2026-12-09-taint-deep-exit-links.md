# The deep tables' first rules lost a callee's exit links and skipped cut facts (2026-12-09, CT-PROVE9)

- **Defect**: two holes in the secret-reach check's deep rules (crates/ctmir/src/taint_deep.rs). Both were in the spec
  and in the plain-Rust prototype, and both were fixed before any exec port or merge. No shipped verdict rested on them.
  - **A, exit links (CTP9-R11).**
    - The first `dret1`, like the symbolic `dsub1` before it, kept a callee's exit link only when the link named a
      parameter's location. It dropped every other link.
    - So in `fn f(p: &mut S) -> &mut u64 { let q = &mut *p; &mut q.f }` the result's `A` link names `(*q).f`, `q` being
      the callee's own local. The link died at the call. A secret the caller then wrote through the returned pointer
      never reached the caller's `S`, and a branch on that field passed the deep test.
    - A link to a parameter's location also assumed the parameter still held the pointer the caller had handed it.
  - **B, cut facts (CTP9-R12).**
    - A node may keep a fact at a prefix of its path (`dheld`): the fact covers the subtree, including the memory below
      `Deref`s. The read rules honoured that.
    - The rules that select memory below a pointer matched exact `Deref` prefixes instead:
      - `dback`'s `A`/`C`/`X` moves;
      - `copy_nonoverlapping`'s source;
      - `realloc`'s old block;
      - a callee's write-back.
    - So a fact cut to `[]` above a pointer was skipped. An instance whose context holds its pointer parameter's facts
      only at `[]` copied that memory into a clean local.
- **Escape**: `d_closed` and `dflow_ok` are statements of the rules, so a rule that drops a fact closes trivially, and
  Verus has nothing to object to. The semantic proof that would catch it (that closed tables and clean flows give equal
  leakage traces, carryover sc-ct-taint-sem) does not exist yet.
  - The prototype's convergence and retire counts looked plausible with the holes in.
  - The advisor found both by reading the rules against the MIR semantics, before the exec port.
- **Class**: C12 TRUSTED SEMANTICS / TRANSLATOR UNFAITHFUL. A taint rule omitted a route the semantics takes: a
  pointer's alias through a callee's frame, and memory covered by a fact at a prefix.
- **Catch**:
  - The deep tables were removed from the tree after the measurement (CT-PROVE9: they retired none of the 28 excludes;
    last at 6b5a52d3). The demos below stay: the shipped (shallow) test fails each of them, and any later field- or
    path-sensitive rule must too.
  - While wired, the overall verdict allowed a fn when either the shallow or the deep test passed. So a deep-rule hole of this class
    shows up as a pipeline that accepts a leak the shallow test rejects.
  - Gate demos in scripts/gate-demos.sh, over fixture fns of tools/ct-fixtures/taint, pin each route at the pipeline:
    - "taint: a secret written through the pointer a callee returns via its own local, then branched on" (`exit_link`,
      hole A);
    - "taint: a branch on a copy of memory an excluded fn's result points at" (`cut_copy` with `ext_ref` excluded,
      hole B). Here the copy runs in an instance whose context holds the pointer's facts only at `[]`.
  - Each demo fails, with `fail unlisted`, under the fixed rules. Under the holed rules the deep test would allow the fn
    and the run would pass.
  - The positive demo `deep_field` (a branch on a public field read behind a reference beside a secret field) showed
    the deep test was live; it went with the deep tables (the shallow test fails it).
  - The class closes only with the semantic proof (carryover sc-ct-taint-sem, open). Until then each deep rule is a
    reviewed claim in TRUSTED's CT check scope row, as the shallow rules are.
- **Evidence**: the demos above (scripts/gate-demos.sh). The holed rules never existed in exec, so the "passes before"
  half is the rule text in the commits before 66559db5 (spec) and the prototype builds before `front-dbg4`.
