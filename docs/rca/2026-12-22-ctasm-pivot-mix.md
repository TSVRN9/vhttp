# RCA 2026-12-22: an equality of two variables was solved by a longer one (check_nodes, lucas_one)

## Defect

`check_nodes` stopped at an element read in `lucas_one` (`fc[k]`, `k < n`), which needs `L5 = 16·n` for the slice. The
fact held at the function's entry. One bounds check later the entry held `L5 + L4 = 16·n + 16·m` instead, and neither half
follows from that sum. `infer_gfm::take_eq` chose the first equality with a coefficient ±1 on the variable it eliminates. For
the old `L4` that was the sum of two links, not `L4' = L4`; substituting it wrote its other three variables into every row
that named `L4`.

A second loss had the same shape: `less_bases` was missing, so a slice's bound was written with the slot its base was spilled
to, and went when the frame did.

## Escape

A reject is sound, so no proof covers it. The stop was a missing range in another function than the one that lost it, as
in the other ctasm RCAs of this week, and three rounds of ranking facts had looked at which rows are kept, not at how they
are written.

## Class

A relation is lost by being rewritten over variables that do not last, though nothing about it changed.

## Fix

A two-term equality is taken as pivot before a longer one. A base pointer at one offset is written as the offset. Inference only.

## Catch

`check_nodes` itself in the asm stage: it was on the pending list, and a listed root's line can only go. No smaller witness was
found: a fixture with one call holds the links apart.
