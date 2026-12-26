# The plan for SQL

What `db/query` still needs before an ordinary application can use it, in the order of the work. Each piece is equal to `sem`, has its cost in
`cost.rs`, is in `semantics.md`, and is in the random comparison with SQLite (`tests/sqlite_diff.py`) before the next one starts.

| # | piece | state |
|---|---|---|
| 1 | subqueries as values, in IN and in EXISTS | done |
| 2 | correlated subqueries: a subquery that does not bind alone waits, and the query around it runs it once per row, into a hidden column | done but for IN, ON, GROUP BY rows |
| 3 | `INSERT .. SELECT`; `ON CONFLICT DO NOTHING` and `DO UPDATE` | done |
| 4 | `UNION`, `UNION ALL` | done, but for correlated subqueries inside its SELECTs |
| 5 | `SUM(DISTINCT)`, `AVG` | done |
| 6 | `RIGHT` and `FULL JOIN` | done |
| 7 | `ALTER TABLE .. RENAME`, `DROP COLUMN` | done |
| 8 | `CHECK`, foreign keys: a new form of the schema's row, not a new version | done |
| 9 | the planner: IN and OR by the primary key and by indexes (`ways.rs`); the order of joins (`order.rs`) | done |
| 10 | `IF [NOT] EXISTS` | done |
| 11 | `RETURNING` | done |
| 12 | `\|\|`, `SUBSTR`, `REPLACE`, `TRIM`, `NULLIF`, `CAST` | done |
| 13 | correlated subqueries in UPDATE and DELETE: their rows come from a SELECT of the new and the old values (`each.rs`) | done; IN and ON are left |
| 14 | errors that name the table, the column and the place in the text | |
| 15 | `ON DELETE CASCADE` and `SET NULL` | CASCADE done; `SET NULL` is parsed and refused. Plan for it: after `cut_down`, the columns of each such foreign key without its parent become NULL, all of a row at once; a row that breaks NOT NULL, CHECK or its key then is `ForeignKey` |
| 16 | `EXPLAIN` | |
| 17 | `INTERSECT`, `EXCEPT`, `JOIN .. USING`, IN on two columns | |
| 18 | prepared statements | parsing is 0.5 to 1.7 us of the 4.5 to 21 us that a small statement takes without a file under it (2026-12-23), so this saves a tenth, for a new call in five layers. `$1` is there without it |

An UPDATE writes in place what it can (`inplace.rs`). Left: one that changes a UNIQUE column, or the key, still rewrites the entries of all indexes.

The rlimit: a `hide(f)` is not free. Each one is a disjunct in the axiom that says which functions are transparent, and the solver decides it
for every function in reach: 13 of them cost 9.8M in a function with an empty body, 0.01M without. So hide only what the proof drowns in, never by
habit; `#[verifier::opaque]` at the definition costs its users nothing.

After a change to `sem.rs` or `layout.rs`, verify `dbkv` as well as `db-query`: `cargo build` sees nothing of it.

From `phase-db-engine`, for the next merge: it splits `sub.rs::lemma_each_rows`, which was at 8.19M on seed 3; `upsert::up_loop` is close to the
ceiling there as well (split here). To decide and write down: an ON sees only the tables joined so far, so `b` in `x JOIN y ON b = x.v, z` is not
ambiguous if `z` has a `b` too, where SQLite says it is (`db-stress --lies`, seed 73009, step 1219).

Waits for `phase-db-cursor`: a read counts the deleted entries it passes over, and the stretches of keys that a scan searches are bounded for a
whole statement. Neither is stated today.

File ownership is a courtesy (the owner, 2026-12-22): a piece edits `store.rs`, `map.rs`, `db/kvdb` or `db/cli` where it needs to, and its commit says so.
A new error (8, 14) needs a line in `db/cli/src/shell.rs`, which lists every `SqlErr`.
