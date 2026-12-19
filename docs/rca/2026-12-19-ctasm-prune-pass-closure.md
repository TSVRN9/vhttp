# infer_gprune let an entry fact pass through beside a live fact on its variable (2026-12-19, CT-ASM NUM-C)

- **Defect**: `infer_gprune::prune` (INF-5) decides in one round which entry facts pass to `Post` unprojected: a fact
  passes when no live variable is among its terms. The facts that do not pass then make their variables live, but
  the facts already marked to pass were not looked at again. A passing fact could so share a variable with a fact
  that went into the projection, and Fourier-Motzkin never combined the two. On the merged phase-sc-ctasm tree
  (2192bea5), pkcs8_fill_into's tail loop stopped at 5f836 and pkcs8's 4-byte loop was never reached. Completeness
  only: infer is untrusted search, and `check_cert` checks every certificate against the whole premise list.
- **Fix**: the pass test and the liveness closure run in a loop until no variable becomes live (at most one round per
  premise; `live` only grows). pkcs8_fill_into: gdom 5f836 -> 5f810.
- **Escape**: the doc comment states the invariant ("an entry fact over variables no other premise names"), but nothing
  checked it, and the only effect of a breach is a weaker projection. No fixture had two entry facts chained through
  one variable with one end live.
- **Class**: precision class of NUM-W (an untrusted search step weaker than the step it must agree with), as
  2026-12-18-ctasm-gdom-requeue: a closure computed in one pass over a set that the pass itself grows.
- **Catch**: `tests/infer.rs::prune_pass_closed`: entry facts `r8 <= s` and `s <= rdx` with `r8` live; neither may
  pass. A proof obligation is not the catch here: infer's precision is not part of the guarantee (rule 10 allows a
  test for an untrusted search step; the checker side is proved).
- **Evidence**: the test fails on the one-round `prune` (`a fact sharing a variable with a non-passing fact passed`)
  and passes on the fix.
