# Review of phase-db-exec: db/query and SQL on the database

At `1fe0d146` (indexes included); `8a5280bc` changes proofs only. Runs are release builds on devices in memory. Worst first; the owner is `phase-db-exec` unless said.

**Verdict.** `sem` is a deterministic function of the statement, the parameters and the database, and `execute` returns exactly what it says, or
an error of the map that did happen (`broken`: a failure cannot be made up). `blind::lemma_indexes_do_not_show` says the right thing: indexes
change no answer, error or order. No wrong answer was found. What is weak is around it: one
statement is quadratic, and limits that every user will meet are written nowhere.

The session has ended: every open finding here now belongs to `phase-db-lead`.

## The rule that one FALSE or NULL conjunct settles a row

Sound, and no answer differs from SQLite's.

- Proved in a scratch copy of `sem.rs`: if `holds(e, row)` is `Ok(true)`, `eval(e, row)` is TRUE; if both give an answer, it is the same. So the rule can only
  turn an error into "the row is out", and never keeps a row that a stricter reading drops. That lemma belongs in `sem.rs`; nothing there says it.
- Run: 8,400 random conditions of 1 to 4 conjuncts on 12 databases, half of them with indexes, with divisions, NULLs and joins (`ON` too), against SQLite in two ways. Each
  conjunct computed by SQLite with a division that raises, put together by the rule: 0 differences, in 1,893 of them an error was hidden. The statement as it stands,
  in SQLite: 0 differences where ours has an answer. In 3,496 ours is an error, as SQLite's `x / 0` is NULL.

`tests/sqlite_diff.py` has no division, so it does not reach the rule. It should have this case.

### X8. Low: the rule depends on how the condition is written, and is not PostgreSQL's

Table `t(a, b)` with `(1, NULL), (2, 0)`:

| condition | result |
|---|---|
| `b > 0 AND 1 / 0 = 1` | no rows |
| `(b > 0 AND 1 / 0 = 1) OR FALSE` | `DivisionByZero` |
| `NOT (NOT (b > 0 AND 1 / 0 = 1))` | `DivisionByZero` |

`semantics.md` says so ("a NULL inside `OR` or `NOT` still meets the error"). But it gives "PostgreSQL's list of quals" as the source. From knowledge of PostgreSQL, not run: it stops at the first conjunct that
is not true in an order the planner picks, so it may raise the error where we never do. Ours is a rule of our own, more lenient and fixed. Do: say that.
Or make `NULL AND error` NULL in `logic_op`, so that the rule is the same everywhere and `holds` is no special case; `x AND y` is not true then whatever `y` is.

### X1. Closed: the branch did not build without Verus

At `a2df2882`, `cargo build -p dbkv` failed with E0425: `Rest` in `kvdb/src/sql.rs` used types imported under `#[cfg(verus_only)]`. Fixed in
`9b0821ea`. It is S7 again. `db/verify.sh` should build with plain cargo first, so that the gate finds it.

### X2. Closed by `sql-session` on the lead (`session.md`): SQL had no path to `theorem`

- A transaction SQL ran on cannot be committed by a verified caller: K2 in `kvdb.md`. `SqlMap::base` gives the frame of the map, and nothing
  says what `*final(db)` is once the map is gone. `Rest` also has no `past`: only what the devices recover to is kept, not the devices' states.
- `execute` requires `ready(m, db)` with a ghost `db`. `Session::empty` gives that for an empty map only. Run: create a table, commit, close, open. No
  verified caller can run a second statement: it would need "this map `stores` some `db`", which no exported lemma derives from the
  history of the first life.

Do: the map owns the database and gives it back; an invariant "the committed state `stores` a database", kept by each commit of a
session and carried through `crash_consistent`. Owners: `phase-db-exec` (`sql.rs`), `phase-db-lead` (`sql-session`).

### X3. High: `DROP TABLE` is quadratic

`drop_rows` asks for the first row from the head of the table, deletes it, and begins again at the head. `TxnDb::seek` steps over each row this
transaction deleted before, one descent of the tree for each (`txn/src/seek.rs`, `seek_over`). So `n` rows cost about `n^2 / 2` descents.

| rows | 200 | 400 | 800 | 1200 | 2000 (small rows) |
|---|---|---|---|---|---|
| `DROP TABLE` | 0.6 s | 2.9 s | 7.9 s | 16 s | 34 s |
| `DELETE FROM` | | | 0.02 s | | |

It ends, as proved, and no statement says when. Do: go on from the deleted key, as the scans do (`from = k; from.push(0)`).
The cause below it is K12 in `kvdb.md`.

### X4. Medium: limits of the map are met at COMMIT, and `semantics.md` does not name them

`semantics.md`: "Limits: 1000 columns, 64 tables". The map takes keys of 511 bytes and entries of about 1 KB. Runs:

| statement | says | COMMIT says |
|---|---|---|
| `CREATE TABLE` with 58 columns `c0 INT ..` | `Done` | `Ok` |
| the same with 59 | `Done` | `TooBig` |
| `INSERT` of a row with a 12-byte key and 990 bytes of text | `Count 1` | `TooBig` |
| `INSERT` with a key of 505 bytes | `Count 1` | `TooBig` |
| `CREATE INDEX` on a column that holds 200 bytes, keys of 400 | `Done` | `TooBig` |

Everything else in the transaction is lost with it, and the error does not say which statement was wrong. A key is stored in the row as
well, so it counts twice. `semantics.md` does say for indexes that a long entry is "a failure of the map"; it does not say that the
statement succeeds first. Do: name the limits, and refuse at the statement: `SqlMap::put` returning `TooBig` is enough. The real cure is
`large-values`, done on `phase-db-open` (`fd6b43cb`): after the merge only the limit on keys, and on the size of a
transaction, is left. Owners: `phase-db-exec`, `phase-db-lead` (K9).

### X5. Medium: a table can be too big to delete

A transaction is one record of the log. Log of 100 blocks, 800 rows of 900 bytes, inserted over many commits: `DELETE FROM t`, `UPDATE t SET ..` and
`DROP TABLE t` all return `Ok`, and COMMIT says `TooBig`, always. The rows can only be deleted a part at a time, which nothing tells the
user. Do: say it in `semantics.md`; `btree/interface.md` on `phase-db-open` has the advice (several commits, the catalog entry first), and for
that the semantics needs a state "being dropped". Owner: `phase-db-lead` (a log that grows, or a commit over several records).

### X6. Low: `ORDER BY 1` sorts by the constant 1

`SELECT id FROM u ORDER BY 1 DESC` gives `1 2 3`. In PostgreSQL, SQLite and the standard before SQL:1999 it means the first column: `3 2 1`. The semantics is
the authors' to choose, but this one is silent and not in the table of choices. Do: refuse an ORDER BY that names no column, or list it.

### X7. Low: costs

No cost is claimed, which `semantics.md` says for the use of bounds. Read in the code: one `seek`, so one descent, per row; results, sort keys, the
keys an index scan finds, all keys of a new or dropped index, and changed rows are held in memory. `LIMIT 1` by an index still reads the
whole range (8 ms where 286 of 2000 rows match). To be said in `interface.md`: `n` rows read cost `O(n log n)`.

## Mutants

One at a time, one seed. Every one fails a proof: DROP INDEX that leaves the entries; CREATE INDEX that writes none; index keys without the primary key; an
index scan that does not sort; one that stops at the wrong end; `5 < c` read as `c < 5`.

