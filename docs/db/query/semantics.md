# Query layer: semantics and design

`src/sem.rs` defines what a statement means, on top of `val.rs` (values), `ast.rs`, `grammar.rs` and `lex.rs` (texts). Those five
files are what a user of the layer has to believe; everything else is proved against them. The meaning is a function: one result,
one error, one row order.

## Values

`NULL < FALSE < TRUE < integers < texts`; integers are 64-bit; texts are byte strings compared byte by byte. This one total order is
used by ORDER BY, MIN/MAX, GROUP BY and primary keys. Comparison operators in expressions give NULL when a side is NULL.

## Statements

`CREATE TABLE`, `DROP TABLE`, `CREATE INDEX i ON t (cols)`, `DROP INDEX i ON t`, `INSERT .. VALUES`, `SELECT`, `UPDATE`, `DELETE`; `SELECT` has inner joins (comma or `JOIN .. ON`), `WHERE`,
`GROUP BY`, `HAVING`, `COUNT/SUM/MIN/MAX`, `ORDER BY`, `LIMIT .. OFFSET`; parameters are `$1`, `$2`, ... The grammar is a printer
(`y_*`: the tokens a tree stands for) with conditions (`wf_*`: precedence, nesting at most 200). `parse` finds the tree of a
text or shows there is none, and no text has two (`lemma_unambiguous`).

## Decisions

| decision | why |
|---|---|
| Static types, checked before any row is read | PostgreSQL's rule, not SQLite's: a type error does not depend on the data |
| Errors, not NULL or wrap-around, for overflow and division by zero | PostgreSQL's rule; nothing is lost silently |
| `FALSE AND error` is FALSE, `TRUE OR error` is TRUE, in either order | conjuncts can be reordered and used to narrow scans without changing a result; standard SQL leaves this open |
| The conjuncts of a condition count one by one: a row is out as soon as one is FALSE or NULL, even if another fails (`holds`) | PostgreSQL's list of quals; without it a scan by an index on `n` for `n > 0` could not skip the rows whose `n` is NULL. A NULL inside `OR` or `NOT`, or in a SELECT list, still meets the error |
| Index names are the table's own, so `DROP INDEX` names the table | MySQL and SQL Server; no second name space, and a table's schema holds all about it |
| Only `CREATE INDEX` and `DROP INDEX` look at the indexes | `blind::lemma_indexes_do_not_show`: on databases that differ in their indexes only, any other statement has the same result, errors and row order included |
| Rows come in primary-key order, ORDER BY is stable, groups come in key order, the error reported is fixed | the meaning is a function, so "exactly what the semantics says" is an equality |
| Every table has a primary key, which is NOT NULL | the row's key in the map; there are no hidden row ids |
| Uniqueness is checked at the end of an UPDATE | the SQL standard; `SET id = id + 1` works (it fails in SQLite, depending on row order) |
| Without ORDER BY, LIMIT stops the query early, so an error in a later row is not reported | what engines do; stated in the semantics, not left to the executor |
| SUM fails only if the total does not fit | independent of row order |
| A failed statement changes nothing, by undoing its own writes | needs no savepoint from the store |

## Layout

`layout::stores`: one entry per table, `(FALSE, name) -> schema`, and one per row, `(TRUE, name, primary key) -> row`. Keys and values
are `codec::enc_vals` of a row of values: injective and order-preserving, prefix-free value by value, so a table's rows are
contiguous and in key order. Tables are keyed by name, so there is no id to allocate; renaming a table would rewrite it. The value
holds the whole row, key columns included: simpler to decode, at the cost of storing the key twice.

An index has one entry per row, `(NULL, table, index, indexed columns, primary key) -> nothing`. So the first byte of a key tells index
entries (1) from schemas and rows (2). The primary key makes entries of equal columns differ and leads to the row. NULLs are indexed.
The definitions (name, column numbers) are in the table's schema entry. `stores` says that the entries are exactly those of the rows,
nothing missing and nothing left over; every statement is proved to keep that, and `lemma_stores_map` that a database is held by one
map only.

## Indexes

- **Upkeep** (`entries.rs`, `store::put_row`, `del_row`). A row goes in or out together with its entries. UPDATE takes the changed rows out
  and puts the new ones in, so it rewrites their entries in all indexes, also those whose columns did not change.
- **CREATE INDEX** (`index.rs`) reads the table, holds all new keys in memory, then writes them. DROP INDEX the same.
- **Scan** (`ixscan.rs`). It reads the entries in range, sorts their primary keys and fetches the rows in that order: PostgreSQL's
  bitmap scan. So rows come in primary-key order whatever they are found by, which the meaning fixes (for LIMIT, and for which error
  is first). The cost: LIMIT stops the fetching but not the reading of the range, and the keys of the range are held in memory.
  All columns of the condition being in the index does not save the fetch.
- **Choice** (`plan::choose_path`). For each table, given the rows of those before it: the index or primary key with the most leading
  columns fixed to one value, then one with a range on the next column; the primary key on a tie. There are no statistics and no join
  reordering. The choice is proved to be harmless, not to be good.
- An inner table of a join is found the same way for each outer row, so an index on the join column gives an index nested loop.
  SELECT, UPDATE and DELETE use the same scan.
- An entry is one key, so the map's limit on keys (511 bytes in `db/btree`) holds for the names, the indexed columns and the primary key
  together. A longer one is a failure of the map, not a SQL error.
- Not there: `UNIQUE` indexes, indexes on expressions, partial and covering ones.

## Execution

Nested loops in FROM order, one row per table in memory. For each table, the condition's conjuncts of the form `column op e`, `e` known
from the tables before, and `column IS [NOT] NULL`, bound the leading columns of the primary key or of an index on both sides (`plan.rs`),
so a point lookup, a range scan and an index nested-loop join on such a prefix each read only their range. A row outside the bounds adds
nothing, and none is read but the one that ends the range. Sorting, grouping, and the rows an UPDATE or DELETE changes are held in memory.

## Cost

`cost::cost(statement, params, db)` is a bound on the work, in the `ensures` of `exec::execute_on` (`paid`). It is not a formula of the
table's size: `reach::scan_cost` follows the plan, so it counts the rows inside the bounds that the plan gets (`plan::plan`), for the outer
rows there are, up to the LIMIT. Four numbers:

- **reads**: calls of `get` and `seek`; each gives one entry at most. **writes**: calls of `put` and `delete`.
- **cmps**: comparisons of two rows (or keys) by sorting and grouping.
- **peak**: rows and keys in memory at one time, beyond those of the statement itself and, for a SELECT, its result.

With `k` indexes on the table, `h` rows that the condition picks, `lg(n)` the logarithm rounded up:

| statement | reads | writes | cmps | peak |
|---|---|---|---|---|
| CREATE TABLE | 1 | 1 | | |
| DROP TABLE of `n` rows | `n + 2` | `n(1 + k) + 1` | | 1 |
| CREATE INDEX, DROP INDEX | `n + 2` | `n + 1` | | `n` |
| INSERT of `r` rows | `r + 1` | `2r(1 + k)` | | `r` |
| scan of a table by the primary key, `w` rows in range | `w + 1` | | | 1 |
| the same by an index | `2w + 1` | | `w lg(w)` | `w + 1` |
| SELECT | 1 for each table, and the scans | | the scans' and the sorts' | the scans' and `2h`; `3h` if it groups |
| UPDATE | `1 + scan + h` | `4h(1 + k)` | the scan's | the scan's and `2h` |
| DELETE | `1 + scan` | `h(1 + k)` | the scan's | the scan's and `2h` |

- **A join** is nested loops: the scan of an inner table is paid once for each row that the tables before it give. With an index or
  primary key on the join column that is the matching rows and 1 more; without one it is the whole inner table each time, so two tables cost
  `n + n m`. That product is in the bound, not hidden: `cost::lemma_query_most` gives it as the most any plan reads. There is no hash or
  merge join.
- **A sort** is a merge sort, at most `n lg(n)` comparisons (`sort::sort_cost`), of the `h` rows that are left. GROUP BY sorts them, then
  compares neighbours (`n` more), then ORDER BY sorts the groups. ORDER BY does not use the order of an index, and with a LIMIT it still sorts
  all.
- The factor 2 of INSERT and 4 of UPDATE are for a statement that fails late and undoes its writes.

How it is counted: `meter::Meter` wraps the map and counts the calls in ghost state that only it can change, so no loop can forget one;
`sort::Tally` does the same for comparisons. The rows in memory are declared (`hold`, `free`) where a vector of rows is made: that ledger is a
convention of this crate, not forced by the types. Not counted: bytes, the pages below a call, evaluating expressions, and binding names,
which is quadratic in the number of columns (at most 1000) and tables (at most 64) of a statement, never in rows.

## Not in it

`UNIQUE`, `DEFAULT`, `CHECK`, foreign keys, `ALTER`, subqueries, outer joins, `UNION`, `DISTINCT`, `IN`, `BETWEEN`, `LIKE`, `CASE`,
functions, `AVG`, floating point, dates. Limits: 1000 columns, 64 tables in a FROM clause.
