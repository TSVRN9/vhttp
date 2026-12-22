# The plan for SQL

What `db/query` still needs before an ordinary application can use it, in the order of the work. Each piece is equal to `sem`, has its cost in
`cost.rs`, is in `semantics.md`, and is in the random comparison with SQLite (`tests/sqlite_diff.py`) before the next one starts.

| # | piece | state |
|---|---|---|
| 1 | subqueries as values, in IN and in EXISTS | done |
| 2 | correlated subqueries: a subquery that does not bind alone waits, and the query around it runs it once per row, into a hidden column | done but for IN, ON, GROUP BY rows, UPDATE, DELETE |
| 3 | `INSERT .. SELECT`; `ON CONFLICT DO NOTHING` and `DO UPDATE` | done |
| 4 | `UNION`, `UNION ALL` | done, but for correlated subqueries inside its SELECTs |
| 5 | `SUM(DISTINCT)`, `AVG` | done |
| 6 | `RIGHT` and `FULL JOIN` | done |
| 7 | `ALTER TABLE .. RENAME`, `DROP COLUMN` | done |
| 8 | `CHECK`, foreign keys: the schema's format gets a version for them | CHECK in progress |
| 9 | the planner: IN by an index, the order of joins, a range on the primary key; the choice changes no answer (`blind.rs`) and no cost bound | |
| 10 | prepared statements: bound once and run with many parameters | |
| 11 | errors that name the table, the column and the place in the text | |
| 12 | `EXPLAIN` | |
| 13 | `JOIN .. USING`, `INTERSECT`, `EXCEPT`, IN on two columns | |

CHECK, where it stands: grammar, `sem` (`check_new`, `make_check`, `less_checks`), the schema's row (`layout::checks_row`, after the indexes, so
that a row without CHECKs reads as before) and the code (`checks.rs`) are written and prove, but for `upsert_bound`, `put_proposed` (`upsert.rs`)
and `exec_insert_select` (`exec.rs`), which prove at 8.1M to 8.8M, over the ceiling of 8M. The cause is not a lemma: a query about these
functions costs 5.5M before it does anything, because so many types are in reach. Then: tests in `sql.rs` and `sqlite_diff.py`, `semantics.md`,
the whole crate, 5 seeds. Foreign keys come after it.

Waits for `phase-db-cursor`: a read counts the deleted entries it passes over, and the stretches of keys that a scan searches are bounded for a
whole statement. Neither is stated today.

File ownership is a courtesy (the owner, 2026-12-22): a piece edits `store.rs`, `map.rs`, `db/kvdb` or `db/cli` where it needs to, and its commit says so.
A new error (8, 11) needs a line in `db/cli/src/shell.rs`, which lists every `SqlErr`.
