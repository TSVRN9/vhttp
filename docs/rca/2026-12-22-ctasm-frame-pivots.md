# The asm stage spent nearly all its time on frame equalities

- **Defect**: the asm stage took 1350 s of CPU against its limit of 2000 s, and two roots ran out of inference fuel. No
  verdict was wrong. Measured on `tls::schedule::finished_key` (107 s): 38.0 of its 38.3 million row operations were
  pivots on frame equalities `Post(v) = Pre(v)`, about 29 an edge, each reading all of some 250 rows to find the few that
  name `v`. Three more costs were on top:
  - `ginfer1` ran the whole fixpoint twice, once at the deepest stack and once at the depth the first run needs, though
    the depth bounds accesses and shapes no state;
  - row sums allocated vectors that then grew several times, and `pair_bound` built a sum only to ask whether it is zero;
  - `wit` read rows without paying fuel for them, so fuel did not measure its work.
- **Fix** (`infer_gfm.rs`, `infer_g.rs`): consecutive pivots on frame equalities run together (`rename`), each visiting
  only the rows that name its variable. The first fixpoint's witnesses are made at the needed depth at once, and the second
  run happens only when that fails. Vectors get their size at the start, `sub_zero` answers without the sum, and `wit` pays.
  `ct-check.sh` also gives the front end's allocator a deep thread cache.
- **The first version of `rename` lost two roots** (`prime_listed`, `pkcs8_fill_into`). It substituted all frame
  equalities in one pass, which is the same system but in another order: which equality eliminates a variable, the order of
  the rows and of a row's terms, and which of two parallel rows stays all changed. The caps (`FCAP`, `SLOPES`) keep the
  first facts, so facts were lost. `rename` now leaves exactly the rows, in the order, that pivoting one by one does.
- **Escape**: the stage's time was compared only with its limit, never split by phase. Inference is unverified on purpose
  (the judge checks its certificates), so no proof speaks of its cost, or of the facts it finds.
- **Class**: C10 (cost found by a limit, not by a measurement).
- **Catch**: `CT_STAT=1` prints entries, facts and fuel for each phase of a root (`gdbg::stat`). The stage's own limit in
  `ct-check.sh` is the gate, and a root that passed and now rejects fails ct-check. A proof cannot be the catch, since
  inference has no specification to meet.
- **Evidence**: with the final `rename` the two lost roots pass with the same number of facts as before the change
  (`prime_listed` 6208 facts and 1794 congruences, `pkcs8_fill_into` 22968 and 5967). `finished_key` takes 15 s.
