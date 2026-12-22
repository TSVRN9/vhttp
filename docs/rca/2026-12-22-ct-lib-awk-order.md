# RCA 2026-12-22: ct-check's fixture verdicts had a leading comma under mawk

## Defect

`verdicts` in scripts/ct-lib.sh joined a root's reject kinds with `k[$1] = ($1 in k) ? k[$1] "," $2 : $2`. POSIX does not say
whether the assignment's left side is evaluated, and so created, before the right side. mawk creates it first, so
`$1 in k` is always true and every reject line reads `reject <root> ,<kinds>`. ct-check then failed at its first diff on a
machine whose awk is mawk (Debian, Ubuntu), with every verdict right.

## Escape

ct-check had only run where awk evaluates the right side first.

## Class

A gate script that leans on unspecified awk evaluation order.

## Fix

The test is an `if` before the assignment. No other script under scripts/ or tools/ assigns `a[i]` from a test of `i in a`.

## Catch

ct-check's diff against tools/ct-fixtures/expected.txt: it rejects the wrong line, on any awk. It failed closed here.
