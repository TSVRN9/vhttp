# The plan for SQL

What `db/query` still needs before an ordinary application can use it, in the order of the work. Each piece is equal to `sem`, has its cost in
`cost.rs`, is in `semantics.md`, and is in the random comparison with SQLite (`tests/sqlite_diff.py`) before the next one starts.

| # | piece | state |
|---|---|---|
| 1 | subqueries as values, in IN and in EXISTS | done |
| 2 | correlated subqueries: a subquery that does not bind alone waits, and the query around it runs it once per row, into a hidden column | next |
| 3 | `INSERT .. SELECT`; `ON CONFLICT DO NOTHING` and `DO UPDATE` | |
| 4 | `UNION`, `UNION ALL` | |
| 5 | `SUM(DISTINCT)`, exact `AVG` | |
| 6 | `RIGHT` and `FULL JOIN` | |
| 7 | `ALTER TABLE .. RENAME`, `DROP COLUMN` | |
| 8 | `CHECK`, foreign keys: the schema's format gets a version for them | |
| 9 | the planner: IN by an index, the order of joins, a range on the primary key; the choice changes no answer (`blind.rs`) and no cost bound | |
| 10 | prepared statements: bound once and run with many parameters | |
| 11 | errors that name the table, the column and the place in the text | |
| 12 | `EXPLAIN` | |

Waits for `phase-db-cursor`: a read counts the deleted entries it passes over, and the stretches of keys that a scan searches are bounded for a
whole statement. Neither is stated today.

The files of other sessions (`store.rs`, `map.rs`, `db/kvdb`, `db/cli`) are left alone; what a piece needs there is written here.

- `db/cli/src/shell.rs` lists every `SqlErr`, so a new error (8, 11) needs a line in it.
