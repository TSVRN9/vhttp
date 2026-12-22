# Query layer: semantics and design

`src/sem.rs` defines what a statement means, on top of `val.rs` (values), `ast.rs`, `grammar.rs` and `lex.rs` (texts). Those five
files are what a user of the layer has to believe; everything else is proved against them. The meaning is a function: one result,
one error, one row order.

## Values

`NULL < FALSE < TRUE < integers < texts`; integers are 64-bit; texts are byte strings compared byte by byte. This one total order is
used by ORDER BY, MIN/MAX, GROUP BY and primary keys. Comparison operators in expressions give NULL when a side is NULL.

## Statements

`CREATE TABLE`, `DROP TABLE`, `INSERT .. VALUES`, `SELECT`, `UPDATE`, `DELETE`; `SELECT` has inner joins (comma or `JOIN .. ON`), `WHERE`,
`GROUP BY`, `HAVING`, `COUNT/SUM/MIN/MAX`, `ORDER BY`, `LIMIT .. OFFSET`; parameters are `$1`, `$2`, ... The grammar is a printer
(`y_*`: the tokens a tree stands for) with conditions (`wf_*`: precedence, nesting at most 200). `parse` finds the tree of a
text or shows there is none, and no text has two (`lemma_unambiguous`).

## Decisions

| decision | why |
|---|---|
| Static types, checked before any row is read | PostgreSQL's rule, not SQLite's: a type error does not depend on the data |
| Errors, not NULL or wrap-around, for overflow and division by zero | PostgreSQL's rule; nothing is lost silently |
| `FALSE AND error` is FALSE, `TRUE OR error` is TRUE, in either order | conjuncts can be reordered and used to narrow scans without changing a result; standard SQL leaves this open |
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

## Execution

Nested loops in FROM order, one row per table in memory. For each table, the condition's conjuncts of the form `column op e`, `e` known
from the tables before, bound the primary key on both sides (`plan.rs`), so a point lookup, a range scan and an index
nested-loop join on a key prefix each read only their range. That a row outside the bounds adds nothing is proved; that the bounds
are used, and so the running time, is not claimed. Sorting, grouping, and the rows an UPDATE or DELETE changes are held in memory.

## Not in it

Secondary indexes, `UNIQUE`, `DEFAULT`, `CHECK`, foreign keys, `ALTER`, subqueries, outer joins, `UNION`, `DISTINCT`, `IN`, `BETWEEN`, `LIKE`, `CASE`,
functions, `AVG`, floating point, dates. Limits: 1000 columns, 64 tables in a FROM clause.
