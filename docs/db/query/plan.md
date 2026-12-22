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

To repair first: 4bbdce7c (`ALTER .. RENAME`, `DROP COLUMN`) fails the gate in `dbkv` on every seed that ran. `db/kvdb/src/rel.rs::lemma_schema_row`
needs the bound of `idx_wf` that this commit widened (`cols.len() <= MAX_COLS`, before: the table's columns), so `idx_small` has to widen too;
and `session/many.rs::theorem_safe` goes over the rlimit. With CHECK, `lemma_schema_row` must also say that `checks_row` tells two lists of
CHECKs apart. The gate of cbe8a18e was cut off, and the RIGHT and FULL JOIN of 31372d58 has passed `db-query` on seed 0 only, so none of these
is offered: the last tree known to pass everything is 9152fdf0. After a change to `sem.rs` or `layout.rs`, verify `dbkv` as well as `db-query`.

From `phase-db-engine`, for the next merge: it splits `sub.rs::lemma_each_rows`, which was at 8.19M on seed 3; `upsert::up_loop` is close to the
ceiling there as well (split here). To decide and write down: an ON sees only the tables joined so far, so `b` in `x JOIN y ON b = x.v, z` is not
ambiguous if `z` has a `b` too, where SQLite says it is (`db-stress --lies`, seed 73009, step 1219).

Waits for `phase-db-cursor`: a read counts the deleted entries it passes over, and the stretches of keys that a scan searches are bounded for a
whole statement. Neither is stated today.

File ownership is a courtesy (the owner, 2026-12-22): a piece edits `store.rs`, `map.rs`, `db/kvdb` or `db/cli` where it needs to, and its commit says so.
A new error (8, 11) needs a line in `db/cli/src/shell.rs`, which lists every `SqlErr`.
