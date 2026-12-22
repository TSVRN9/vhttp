# RCA 2026-12-22: the certificate sent an edge to the wrong sibling entry (t_modpow, "uncovered successor")

## Defect

The fixpoint ended, and the certificate was refused with "uncovered successor". An entry's path may hold several states (points
kept apart). When no sibling covered a successor whole, `infer_g::target` took the first one that covered it in the window
order; the facts of that sibling that the edge could not prove were then dropped from it, and its own successors lost them.
Another sibling covered all but one.

## Escape

A small fixture has one entry a path. The regression roots have several, but there the first tried was the right one.

## Class

A choice among alternatives made by order where a measure was at hand.

## Fix

`target` takes the entry with the most covered facts.

## Catch

The judge (a wrong choice is a reject), on the roots with sibling entries.
